import Collab.Index
import Latex.Letters
import Web.Highlight

/-!
Finds what readers read in a source, one line at a time: which words there are, in which language each of them is, and how
many. Commands, formulas, names of files, labels, code and everything else that is only there for TeX is left out.
-/

namespace Latex

open Web.Highlight (State isBlank isLetter languageOf readToken roleOf)
open Web.Text (byteAt scan between)

namespace Prose

/-- What readers see of a piece of a line. -/
inductive Piece where
  /-- What is there, as it is. -/
  | written
  /-- Letters that the source writes with a command, such as `é` for `\'e`. -/
  | letters (letters : String)
  /-- A word that is written somewhere else, such as an abbreviation from a glossary. -/
  | name
  /-- Nothing, so that what is before and after it belongs together. -/
  | nothing
  /-- Something that no word goes on after, such as a formula or a line break. -/
  | gap

/-- Commands that print their own name, more or less. -/
private def logos : List String := ["LaTeX", "TeX", "LaTeXe", "BibTeX", "XeTeX", "LuaTeX"]

/-- Commands whose argument can be a part of a word. -/
private def joins : List String := [
  "emph", "textbf", "textit", "textsl", "textsc", "textsf", "texttt", "textrm", "textmd", "textup", "textnormal", "text", "mbox",
  "textsuperscript", "textsubscript", "underline", "uline", "lowercase", "uppercase", "MakeLowercase", "MakeUppercase"]

/-- Commands that stand for an abbreviation or a term from a glossary. -/
private def names : List String := [
  "gls", "Gls", "glspl", "Glspl", "acrshort", "acrlong", "acrfull", "ac", "Ac", "acp", "acs", "acl", "acf"]

/-- Where reading goes on after a command that prints letters. Neither blanks nor an empty group after it are printed. -/
private def afterLetters (text : String) (index : Nat) : Nat :=
  let next := scan text (!isBlank ·) index
  if byteAt text next == 0x7B && byteAt text (next + 1) == 0x7D then next + 2 else next

/-- The letter that comes next with an accent on it, and where it ends. It can be in braces, and be an `\i` without a dot. -/
private def accented? (text : String) (accent : Char) (index : Nat) : Option (Piece × Nat) := do
  let start := scan text (!isBlank ·) index
  let isGroup := byteAt text start == 0x7B
  let start := if isGroup then start + 1 else start
  let isDotless := byteAt text start == 0x5C
  let start := if isDotless then start + 1 else start
  let letter := Char.ofNat (byteAt text start).toNat
  guard (letter.isAlpha && (!isDotless || (letter == 'i' || letter == 'j') && !isLetter (byteAt text (start + 1))))
  guard (!isGroup || byteAt text (start + 1) == 0x7D)
  let stop := if isGroup then start + 2 else if isDotless then afterLetters text (start + 1) else start + 1
  return (.letters ((withAccent? accent letter).getD letter).toString, stop)

/-- The letters that the command at `index` prints, and where reading goes on. -/
private def printed? (text : String) (index : Nat) : Option (Piece × Nat) :=
  let start := index + 1
  let stop := scan text (!isLetter ·) start
  let name := between text start (max stop (start + 1))
  if name.utf8ByteSize == 1 && isAccent name then accented? text name.front (start + 1)
  else if stop == start then none
  else match special? name with
    | some letters => some (.letters letters, afterLetters text stop)
    | none => if logos.contains name then some (.letters name, afterLetters text stop) else none

/-- What readers see of the token from `index` to `stop`. -/
private def pieceOf (text : String) (index stop : Nat) (state : State) (role : Role) (isArgument : Bool) : Piece :=
  let next := byteAt text (index + 1)
  match byteAt text index with
  | 0x5C =>
    let name := between text (index + 1) stop
    if role == .code then .letters (between text index stop)
    else if next == 0x2D || next == 0x2F || byteAt text stop == 0x7B && joins.contains name then .nothing
    else if names.contains name then .name
    else if "%&$#_".any fun (c : Char) => c.toNat == next.toNat then .written
    else .gap
  | 0x7D => match state with
    | .argument role 0 .. :: outer => if role == roleOf outer then .nothing else .gap
    | _ => .nothing
  -- One group after another is another argument, unless the group is there for an accent.
  | 0x7B => if index > 0 && byteAt text (index - 1) == 0x7D && next != 0x5C then .gap else .nothing
  | 0x5B => if isArgument then .gap else .written
  | 0x5D => if state matches .argument _ 0 { isOption := true, .. } :: _ then .gap else .written
  | 0x25 | 0x24 | 0x26 | 0x7E => .gap
  | _ => .written

variable {β : Type}

/-- Goes through a line from the byte offset `index` on. `take out role state piece start stop` adds a piece of it. -/
@[specialize] partial def read (take : β → Role → State → Piece → Nat → Nat → β) (text : String) (index : Nat) (state : State)
    (pending : Option Signature) (out : β) : β :=
  if index ≥ text.utf8ByteSize then out
  else
    let around := roleOf state
    match if around.isProse && byteAt text index == 0x5C then printed? text index else none with
    | some (piece, next) => read take text next state none (take out around state piece index next)
    | none =>
      let cursor := readToken (fun _ _ _ => ()) text index state pending ()
      let piece := pieceOf text index cursor.index state cursor.role pending.isSome
      let isAround := piece matches .name | .nothing || piece matches .written && cursor.role == .setting && pending.isNone
      let role := if isAround then around else cursor.role
      read take text cursor.index cursor.state cursor.pending (take out role state piece index cursor.index)

/-- What a character is to a text. -/
inductive Kind where
  | letter
  /-- Counts as a word, but not as one with a spelling. -/
  | digit
  /-- A letter that is a word by itself, as in Chinese and Japanese. -/
  | whole
  | hyphen
  | apostrophe
  /-- Invisible, such as a place where a word can be divided. -/
  | nothing
  /-- Keeps words apart. -/
  | blank
  | sign
deriving BEq, Repr

def kindOf (c : Char) : Kind :=
  let code := c.toNat
  let isWithin (first last : Nat) : Bool := first ≤ code && code ≤ last
  if code < 0x80 then
    if c.isAlpha then .letter
    else if c.isDigit then .digit
    else if c.isWhitespace then .blank
    else if c == '-' then .hyphen
    else if c == '\'' then .apostrophe
    else .sign
  -- Thai, Lao, Burmese and Khmer leave no blanks between words, so that nobody can look them up one by one.
  else if isWithin 0xE00 0xEFF || isWithin 0x1000 0x109F || isWithin 0x1780 0x17FF then .digit
  else if isWithin 0xC0 0x1FFF then if c == '×' || c == '÷' then .sign else .letter
  else if code < 0xC0 then
    if code == 0xA0 then .blank else if code == 0xAD then .nothing else if "ª²³µ¹º¼½¾".contains c then .digit else .sign
  else if code < 0x2C00 then
    if code ≤ 0x200A || code == 0x202F || code == 0x2013 || code == 0x2014 then .blank
    else if code ≤ 0x200D then .nothing
    else if code == 0x2010 || code == 0x2011 then .hyphen
    else if code == 0x2019 then .apostrophe
    else if isWithin 0x2070 0x209F || isWithin 0x2100 0x218F then .digit
    else .sign
  else if code == 0x3000 then .blank
  else if isWithin 0x3040 0x30FF || isWithin 0x3400 0x9FFF || isWithin 0x20000 0x3FFFF then .whole
  else if isWithin 0x3001 0x303F || isWithin 0xFF00 0xFF20 || isWithin 0x1F000 0x1FAFF then .sign
  else if isWithin 0x1D400 0x1D7FF then .digit
  else .letter

private def charAt (text : String) (index : Nat) : Char :=
  let byte := byteAt text index
  if byte < 0x80 then Char.ofNat byte.toNat else String.Pos.Raw.get text ⟨index⟩

end Prose

/-! ## How many words -/

end Latex

namespace Collab.WordCount

open Latex Latex.Prose
open Web.Highlight (State roleOf)
open Web.Text (byteAt)

/-- How long something is. Tables do not count, like for everyone who sets a limit, since most of them are numbers. -/
def total (count : WordCount) : Nat := count.text + count.abstract + count.headings + count.captions + count.footnotes

instance : Add WordCount where
  add a b := {
    text := a.text + b.text
    abstract := a.abstract + b.abstract
    headings := a.headings + b.headings
    captions := a.captions + b.captions
    footnotes := a.footnotes + b.footnotes
    tables := a.tables + b.tables }

instance : Sub WordCount where
  sub a b := {
    text := a.text - b.text
    abstract := a.abstract - b.abstract
    headings := a.headings - b.headings
    captions := a.captions - b.captions
    footnotes := a.footnotes - b.footnotes
    tables := a.tables - b.tables }

private def countOne (count : WordCount) : Role → WordCount
  | .abstract => { count with abstract := count.abstract + 1 }
  | .heading => { count with headings := count.headings + 1 }
  | .caption => { count with captions := count.captions + 1 }
  | .footnote => { count with footnotes := count.footnotes + 1 }
  | .cell => { count with tables := count.tables + 1 }
  | _ => { count with text := count.text + 1 }

/-- What code in a sentence is a part of. -/
private def aroundCode : State → Role
  | [] => .text
  | state@(_ :: outer) => if roleOf state == .code then aroundCode outer else roleOf state

/-- What a word counts as, or `none` for those in formulas, pictures and listings, and those that readers do not find there. -/
private def placeOf? (role : Role) (state : State) : Option Role :=
  let role := if role == .code then aroundCode state else role
  let isAside : Web.Highlight.Context → Bool
    | .math _ | .verbatim _ | .part .setting _ | .argument .math .. => true
    | _ => false
  if !role.isProse || role == .aside || state.any isAside then none else some role

/-- The short form of a heading or a caption, which stands in brackets before it, says nothing new. -/
private def isShortForm : State → Bool
  | .argument role _ { isOption := true, next := some { arguments := some next :: _, .. }, .. } :: _ => role == next
  | _ => false

private structure Counting where
  count : WordCount := {}
  /-- Whether the last word can go on. -/
  isInside : Bool := false

/-- Starts a word at the byte offset `index`, which only counts from `first` to `last`. -/
@[inline] private def Counting.start (counting : Counting) (role : Role) (first last index : Nat) : Counting :=
  if counting.isInside || index < first || last ≤ index then { counting with isInside := true }
  else { count := countOne counting.count role, isInside := true }

private partial def Counting.read (counting : Counting) (text : String) (role : Role) (first last index stop : Nat) : Counting :=
  if index ≥ stop then counting
  else
    let c := charAt text index
    let next := index + c.utf8Size
    let counting : Counting := match kindOf c with
      | .letter | .digit => counting.start role first last index
      | .whole => { ({ counting with isInside := false } : Counting).start role first last index with isInside := false }
      | .blank => { counting with isInside := false }
      | .hyphen => if byteAt text next == 0x2D then { counting with isInside := false } else counting
      | .apostrophe | .nothing | .sign => counting
    counting.read text role first last next stop

/-- Counts the words of a line, in which `state` is open, that start between two byte offsets. -/
def ofLine (text : String) (state : State) (first : Nat := 0) (last : Nat := text.utf8ByteSize) : WordCount :=
  (Prose.read take text 0 state none ({} : Counting)).count
where
  take (counting : Counting) (role : Role) (state : State) (piece : Piece) (start stop : Nat) : Counting :=
    match if isShortForm state then none else placeOf? role state with
    | none => { counting with isInside := false }
    | some place => match piece with
      | .written => counting.read text place first last start stop
      | .letters _ | .name => counting.start place first last start
      | .nothing => counting
      | .gap => { counting with isInside := false }

end Collab.WordCount

namespace Latex

open Web.Highlight (State isBlank isLetter languageOf)
open Web.Text (byteAt scan between)

/-! ## Which words -/

/-- A word that has a spelling. -/
structure Word where
  /-- Where it is in its line, as byte offsets. -/
  start : Nat
  stop : Nat
  /-- As readers see it, with the hyphens and apostrophes inside of it. -/
  text : String
  dictionary : String
deriving BEq, Repr, Inhabited

namespace Word

open Prose

/-- Whether something without hyphens can be looked up in a dictionary. Single letters, names such as `PyTorch`, short forms such
as `GPUs` and everything with a digit cannot. -/
private def hasSpelling (word : String) : Bool :=
  let (length, capitals, small, isName) := word.foldl (init := (0, 0, 0, false)) fun (length, capitals, small, isName) c =>
    if kindOf c != .letter then (length, capitals, if c.isDigit then small else 0, isName || kindOf c == .digit)
    else if c.isUpper then (length + 1, capitals + 1, small, isName || small > 0)
    else (length + 1, capitals, small + 1, isName)
  length > 1 && !isName && (capitals < 2 || small > 1 || small == 1 && !word.endsWith "s")

/-- The parts between the hyphens of a word that was read from `start` on, each with what it starts at. -/
private def split (word : String) (start : Nat) : List (Nat × String) :=
  ((word.splitOn "-").foldl (init := (([] : List (Nat × String)), start)) fun (parts, start) part =>
    (if part.isEmpty then parts else (start, part) :: parts, start + part.utf8ByteSize + 1)).1.reverse

/-- The parts of a word that is made of several, with hyphens in between. There are none if it is not written as it is read. -/
def parts (word : Word) : List Word :=
  if !word.text.contains '-' || word.stop - word.start != word.text.utf8ByteSize then []
  else (split word.text word.start).map fun (start, text) => { word with start, stop := start + text.utf8ByteSize, text }

/-- What has been read of a line. -/
private structure Reading where
  words : Array Word := #[]
  /-- How many words there are before the last blank. -/
  settled : Nat := 0
  /-- Whether what came after that is an address, or the name of a file. -/
  isAddress : Bool := false
  /-- The word that is being read, where it is, and the dictionary for it. -/
  letters : String := ""
  start : Nat := 0
  stop : Nat := 0
  dictionary : String := usualDictionary
  /-- Whether it goes on after a formula, as in `$n$-dimensional`. -/
  isAttached : Bool := false
  /-- Whether there is a formula or a parenthesis before what comes next, with nothing but a hyphen in between. -/
  attaches : Bool := false

/-- Ends the word that is being read. Parts of it that have no spelling, such as the first one of `GPU-based`, are left out, and so
are short ones that belong to such a part or to a formula, as in `n-th` or `$k$-ary`. -/
private def Reading.finish (reading : Reading) (text : String) : Reading :=
  if reading.letters.isEmpty then reading
  else
    let { start, stop, letters, dictionary, .. } := reading
    -- German has `Forschungs-` for a part of a compound that comes later, but no word `Forschungs`.
    let hangs := letters.endsWith "-" && [0, 0x20, 0x29, 0x2C].contains (byteAt text stop)
    let word := if hangs then letters else (letters.dropEndWhile fun c => c == '-' || c == '\'').copy
    let stop := stop - (letters.utf8ByteSize - word.utf8ByteSize)
    let isBeforeFormula := byteAt text (if byteAt text stop == 0x2D then stop + 1 else stop) == 0x24
    let parts := split word start
    let (parts, _) := parts.foldl (init := ((#[] : Array (Nat × String × Bool)), reading.isAttached)) fun (done, isAttached) (start, part) =>
      let belongs := isAttached || isBeforeFormula && done.size + 1 == parts.length
      (done.push (start, part, hasSpelling part && !(belongs && part.utf8ByteSize ≤ 4)), !hasSpelling part)
    let words := if parts.all (·.2.2) then reading.words.push { start, stop, text := word, dictionary }
      else if stop - start != word.utf8ByteSize then reading.words
      else
        let close (words : Array Word) : Option (Nat × String) → Array Word
          | some (start, text) => words.push { start, stop := start + text.utf8ByteSize, text, dictionary }
          | none => words
        let nothing : Array Word × Option (Nat × String) := (reading.words, none)
        let (words, last) := parts.foldl (init := nothing) fun (words, before) (start, part, isWord) =>
          if !isWord then (close words before, none)
          else match before with
            | some (first, before) => (words, some (first, s!"{before}-{part}"))
            | none => (words, some (start, part))
        close words last
    { reading with letters := "", words, attaches := false }

/-- Goes on after a blank. -/
private def Reading.settle (reading : Reading) : Reading :=
  let words := if reading.isAddress then reading.words.extract 0 reading.settled else reading.words
  { reading with words, settled := words.size, isAddress := false, attaches := false }

private def Reading.add (reading : Reading) (letters dictionary : String) (start stop : Nat) : Reading :=
  if reading.letters.isEmpty then { reading with letters, start, stop, dictionary, isAttached := reading.attaches }
  else { reading with letters := reading.letters ++ letters, stop }

/-- What a `"` stands for in German together with the character after it. -/
private def german? : Char → Option String
  | 'a' => some "ä" | 'o' => some "ö" | 'u' => some "ü" | 'A' => some "Ä" | 'O' => some "Ö" | 'U' => some "Ü"
  | 's' | 'z' => some "ß" | '-' | '|' | '"' => some "" | '=' => some "-"
  | _ => none

private def isAlphabetic (byte : UInt8) : Bool := (0x61 ≤ byte && byte ≤ 0x7A) || (0x41 ≤ byte && byte ≤ 0x5A)

/-- Whether the dot at `index` is inside of a name, as in `main.tex`, and not at the end of a sentence or of a short form. -/
private def isInName (reading : Reading) (text : String) (index : Nat) : Bool :=
  let isSmall (byte : UInt8) : Bool := 0x61 ≤ byte && byte ≤ 0x7A
  reading.letters.utf8ByteSize > 1 && isSmall (byteAt text (index + 1)) &&
    (kindOf (charAt text (index + 2)) matches .letter | .digit)

private partial def Reading.read (reading : Reading) (text dictionary : String) (index stop : Nat) : Reading :=
  if index ≥ stop then reading
  else if isAlphabetic (byteAt text index) then
    let next := min stop (scan text (!isAlphabetic ·) index)
    (reading.add (between text index next) dictionary index next).read text dictionary next stop
  else
    let c := charAt text index
    let next := index + c.utf8Size
    let isAfterLetter := reading.letters.back?.any (kindOf · matches .letter | .digit)
    match kindOf c with
    | .letter | .digit => (reading.add c.toString dictionary index next).read text dictionary next stop
    | .nothing => reading.read text dictionary next stop
    | .hyphen | .apostrophe =>
      let reading := if isAfterLetter then reading.add (if kindOf c == .hyphen then "-" else "'") dictionary index next
        else reading.finish text
      reading.read text dictionary next stop
    | .blank => (reading.finish text).settle.read text dictionary next stop
    | .whole => (reading.finish text).read text dictionary next stop
    | .sign =>
      match if c == '"' && dictionary.startsWith "de" then german? (charAt text next) else none with
      | some letters => (reading.add letters dictionary index (next + 1)).read text dictionary (next + 1) stop
      | none =>
        -- A colon without a blank after it is part of an address or of a label, such as `fig:overview`.
        let isAddress := c == '@' || c == '_' || c == '.' && isInName reading text index ||
          c == ':' && isAfterLetter && (isAlphabetic (byteAt text next) || byteAt text next == 0x2F)
        -- What stands in parentheses before the rest of a word, as in `(un)likely`, is not one of its own.
        let reading := if c == ')' && isAlphabetic (byteAt text next) then { reading with letters := "" } else reading.finish text
        ({ reading with isAddress := reading.isAddress || isAddress, attaches := c == ')' } : Reading).read text dictionary next stop

/-- Whether a piece of a formula is a part of a sentence. A single word there is mostly short for something, such as the index
in `T_\text{eff}`. -/
private def isPhrase (text : String) (start stop : Nat) : Bool :=
  let first := scan text (isLetter ·) start
  let blank := scan text isBlank first
  scan text (isLetter ·) blank < stop

/-- The words of a line in which `state` is open. `dictionary` is the one for the language of the whole file. -/
def ofLine (text : String) (state : State) (dictionary : String := usualDictionary) : Array Word :=
  ((Prose.read take text 0 state none ({} : Reading)).finish text).settle.words
where
  take (reading : Reading) (role : Role) (state : State) (piece : Piece) (start stop : Nat) : Reading :=
    let isInFormula := state.any fun | .math _ | .argument .math .. => true | _ => false
    if !role.isProse || isInFormula && !isPhrase text start stop then { (reading.finish text).settle with attaches := isInFormula }
    else match piece with
      | .written =>
        ({ reading with attaches := reading.attaches && !isInFormula } : Reading).read text ((languageOf state).getD dictionary) start stop
      | .letters letters => reading.add letters ((languageOf state).getD dictionary) start stop
      | .nothing => reading
      | .name | .gap => (reading.finish text).settle

end Word

end Latex
