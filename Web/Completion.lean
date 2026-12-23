import Latex.Packages
import Web.Chooser
import Web.Environments
import Web.Slot
import Web.Vocabulary

/-! What can take the place of the word at the caret, and how it does. -/

namespace Web

open Collab (DocId Submission)

/-- What is offered at the caret. -/
structure Completion where
  slot : Slot
  /-- Where the caret is. When it goes elsewhere, nothing of this counts any more. -/
  caret : Nat
  /-- What fits the word, the best first. -/
  offers : Array Offer
  /-- Whether the person asked for it. Then it is also there inside of a word. -/
  asked : Bool := false
  /-- The one that the arrow keys went to. Until they have gone to one, the Enter key makes a new line. -/
  chosen : Option Nat := none
deriving Inhabited

namespace Completion

/-- The most that are listed. -/
def limit : Nat := 50

/-- The fewest letters that commands are looked for by if they do not start with them. -/
private def fewestLetters : Nat := 3

/-- The commands or environments that fit a word. If there is one of this name, others have to start with it. -/
private def onShelf (shelf : Shelf) (word : String) : Array Offer := Id.run do
  let query := (word.dropWhile (· == '\\')).copy.toLower
  let starting (offers : Array Offer) : Array Offer :=
    let (alike, others) := (offers.filter (Text.isAt ·.searched query 0)).partition (Text.isAt ·.name word 0)
    alike ++ others
  let found := starting shelf.familiar ++ starting shelf.others
  if query.length < fewestLetters || limit ≤ found.size || found.any (·.name == word) then return found
  let found := found ++ shelf.familiar.filter fun { searched, .. } =>
    !Text.isAt searched query 0 && Text.distance searched query < 2
  unless found.isEmpty do return found
  -- The start of the name, and one more piece of it.
  let letters := query.toList
  return shelf.familiar.filter fun { searched, .. } =>
    searched.startsWith (query.take 1) && (Chooser.pieces letters searched.toList).any (· ≤ 3)

/-- What fits the words that someone remembers of something, such as its name, its author, and its year. -/
private def remembered (offers : Array Offer) (word : String) : Array Offer :=
  if word.isEmpty then offers
  else
    let query := Latex.folded word
    let words := (query.splitOn " ").filter (!·.isEmpty)
    let distance (text word : String) : Nat :=
      let distance := Text.distance text word
      -- Few letters are inside of many words.
      if distance = 1 && word.utf8ByteSize ≤ fewestLetters then 2 else distance
    let rank (offer : Offer) : Nat :=
      if Text.isAt offer.name word 0 then 0
      else if Text.isAt offer.searched query 0 then 1
      else words.foldl (fun rank word => max rank (2 + distance offer.searched word)) 2
    (offers.foldl (init := Array.replicate 5 #[]) fun ranks offer => ranks.modify (rank offer) (·.push offer)).pop.flatten

private def described (all : Array (String × String)) : Array Offer := all.map fun (name, detail) => .named name detail

private def fitting (vocabulary : Vocabulary) (doc : DocId) (buffer : Buffer) (slot : Slot) : Array Offer :=
  let own (extension : String) : Array Offer := vocabulary.files doc [extension] extension
  match slot.subject with
  | .command => onShelf vocabulary.commands slot.word
  | .environment => onShelf vocabulary.environments slot.word
  | .ending => remembered ((Environments.innermost? buffer (slot.start - "\\end{".length)).map (.named ·)).toArray slot.word
  | .label => remembered (vocabulary.labels doc (buffer.lineAt slot.start)) slot.word
  | .publication => remembered vocabulary.publications slot.word
  | .file extensions dropped => remembered (vocabulary.files doc extensions dropped) slot.word
  | .package => remembered (own "sty" ++ described Latex.packages) slot.word
  | .documentClass => remembered (own "cls" ++ described Latex.classes) slot.word
  | .bibliographyStyle => remembered (own "bst" ++ described Latex.bibliographyStyles) slot.word

/-- Whether an offer would leave everything as it is. -/
private def isThere (slot : Slot) (next : Option Char) (offer : Offer) : Bool :=
  offer.name == slot.word && match slot.subject with
    | .command => slot.isNamed || offer.needed = 0 || next == some '{' || next == some '['
    | .environment => false
    | _ => true

/--
What to offer for the word at the caret, if it is one of those that can be completed. Unless the person `asked`, that is
not so inside of a word, and a command needs its first letter. There may be nothing that fits.
-/
def at? (vocabulary : Vocabulary) (doc : DocId) (editor : Editor) (asked : Bool := false) : Option Completion := do
  guard editor.hasOneCaret
  let (sheet, caret) := (editor.shown, editor.shownCaret)
  let slot ← Slot.at? sheet caret
  let next := sheet.buffer.char? caret
  guard (asked || !(slot.goesOn next || slot.word == "\\"))
  let offers := (fitting vocabulary doc sheet.buffer slot).filter (!isThere slot next ·)
  return { slot, caret, offers := offers.extract 0 limit, asked }

/-- Goes to the next one, or to the one before. Before the first, none is chosen. -/
def go (completion : Completion) (up : Bool) : Completion :=
  let last := completion.offers.size - 1
  { completion with chosen := match completion.chosen, up with
    | none, _ => some 0
    | some 0, true => none
    | some index, true => some (index - 1)
    | some index, false => some (min last (index + 1)) }

/-- Keeps the chosen one when what fits has changed. -/
def follow (completion old : Completion) : Completion :=
  { completion with chosen := do
      let offer ← old.offers[← old.chosen]?
      completion.offers.findIdx? (·.name == offer.name) }

end Completion

namespace Editor

/--
Puts a text in place of what is from `start` to `stop`. The caret goes to the first of `places`, which count from the
start of the text, and the Tab key goes on to the others. Those in `inside` come first, and a `}` follows each of them.
-/
def putIn (editor : Editor) (start stop : Nat) (text : String) (inside places : List Nat) : Editor × Submission :=
  let kept := InputWindow.common (editor.sheet.buffer.slice start stop).toList text.toList 0
  let change : Change := { start := start + kept, stop, text := (text.drop kept).copy }
  let places := (inside ++ places).map (start + ·)
  let (editor, op) := editor.edit #[change] .whole (joins := false) fun _ => .single (.caret (places.headD start))
  -- A name that has only got its `}` now stands right behind the `{`.
  let closers := inside.toArray.map fun position =>
    let opening := if (text.take position).endsWith "{" then start + position - 1 else start - 1
    { opening, position := start + position, text := "}" }
  ({ editor.noteClosers closers with stops := places.drop 1 }, op)

/-- How far behind a word its argument ends. `none` if the brace before it was never closed, and what follows is not
part of the argument. -/
private def endOfArgument? (buffer : Buffer) (stop : Nat) : Option Nat := do
  let inside :: _ :: _ := (buffer.slice stop (buffer.lineEnd (buffer.lineAt stop))).splitOn "}" | none
  guard ((inside.splitOn ",").all fun name => !name.trimAscii.any fun (c : Char) => " \\{$%".contains c)
  return inside.length

/-- Puts an offer in place of the word that is being typed, with braces for its arguments. A new environment also gets its
end. -/
def complete (editor : Editor) (slot : Slot) (offer : Offer) : Editor × Submission :=
  let { buffer, .. } := editor.sheet
  let stop := slot.stop editor.sheet editor.selections.main.head
  let next := buffer.char? stop
  let after := if next == some '}' then stop + 1 else stop
  let name := offer.name
  let braces (after : Option Char) : Nat := if after == some '{' || after == some '[' then 0 else offer.needed
  let pairs (count : Nat) : String := String.join (List.replicate count "{}")
  let insides (start count : Nat) : List Nat := (List.range count).map (start + 2 * · + 1)
  match slot.subject with
  | .command =>
    let count := if slot.isNamed then 0 else braces next
    let text := name ++ pairs count
    editor.putIn slot.start stop text (insides name.length count) [text.length]
  | .environment =>
    let count := braces (buffer.char? after)
    let head := name ++ "}" ++ pairs count
    let line := buffer.lineAt after
    let begins := slot.start - "\\begin{".length
    let isLast := (buffer.slice after (buffer.lineEnd line)).trimAscii.isEmpty
    let inside := insides (name.length + 1) count
    if isLast && !Environments.hasEnd buffer begins after then
      let (indent, _) := splitIndent (buffer.slice (buffer.lineStart line) slot.start)
      let body := head ++ "\n" ++ firstLine indent name
      editor.putIn slot.start after s!"{body}\n{indent}\\end\{{name}}" inside [body.length]
    else editor.putIn slot.start after head inside [head.length]
  | .ending => editor.putIn slot.start after (name ++ "}") [] [name.length + 1]
  | _ =>
    let (editor, op) := match endOfArgument? buffer stop with
      | some 0 => editor.putIn slot.start stop name [name.length] [name.length + 1]
      | some rest => editor.putIn slot.start stop name [] [name.length, name.length + rest + 1]
      | none => editor.putIn slot.start stop (name ++ "}") [name.length] [name.length + 1]
    ({ editor with taken := some { stop := editor.selections.main.head, isListed := slot.isListed } }, op)

end Editor

end Web
