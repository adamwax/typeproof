import Latex.Bibliography
import Latex.Letters
import Web.Letters
import Web.PageText
import Web.Text

/-!
# References

A list of references is made from databases, but nothing tells which entry one of them comes from: BibTeX and Biber write a file of
their own, and LaTeX reads that. So this compares words.
-/

namespace Web

open Std (HashMap HashSet)

/-- A word in small letters without accents, and where it is. -/
structure Word where
  letters : String
  start : Nat
  stop : Nat
deriving BEq, Repr, Inhabited

namespace Word

private structure Reading where
  words : Array Word := #[]
  /-- The word that goes on, if it has letters. -/
  last : Word := default

private def Reading.stop (reading : Reading) : Reading :=
  if reading.last.letters.isEmpty then reading else { words := reading.words.push reading.last }

private def Reading.add (reading : Reading) (c : Char) (start stop : Nat) : Reading :=
  if !PageText.isWordly c && !Unicode.attaches c then reading.stop
  else
    let { words, last } := reading
    let letters := (Letters.spelled c).foldl (fun letters c => letters.push (Letters.small c)) last.letters
    { words, last := { letters, start := if last.letters.isEmpty then start else last.start, stop } }

/-- The words of a page. -/
def ofPage (page : PageText) : Array Word :=
  go page.text.toList 0 {}
where
  go : List Char → Nat → Reading → Array Word
    | '-' :: '\u200B' :: rest, place, reading => go rest (place + 2) reading
    | c :: rest, place, reading => go rest (place + 1) (reading.add c place (place + 1))
    | [], _, reading => reading.stop.words

/-- The words of a piece of a database, as TeX sets them. Accents are part of letters, and braces do not divide words. -/
partial def ofSource (source : String) : Array Word :=
  go source.toList 0 {}
where
  go : List Char → Nat → Reading → Array Word
    | [], _, reading => reading.stop.words
    | '{' :: rest, place, reading | '}' :: rest, place, reading => go rest (place + 1) reading
    | '\\' :: rest, place, reading =>
      let name := rest.takeWhile Char.isAlpha
      let (name, after) := if name.isEmpty then (rest.take 1, rest.drop 1) else (name, rest.drop name.length)
      let next := place + 1 + name.length
      let name := String.ofList name
      if Latex.isAccent name || name == "-" then
        let blanks := after.takeWhile Char.isWhitespace
        go (after.drop blanks.length) (next + blanks.length) reading
      else match Latex.special? name with
        | some letter =>
          let blanks := if name.any Char.isAlpha then after.takeWhile Char.isWhitespace else []
          go (after.drop blanks.length) (next + blanks.length) (letter.toList.foldl (·.add · place next) reading)
        | none => go after next reading.stop
    | c :: rest, place, reading => go rest (place + 1) (reading.add c place (place + 1))

end Word

/-- What some text says, to find the same in others. -/
structure Quote where
  /-- The words around a place, and how much each of them counts. -/
  words : Array (String × Float)
  /-- The first and the last of them that are at that place, if any is. -/
  chosen : Option (Nat × Nat)
deriving Repr, Inhabited

namespace Quote

/-- Single letters count less than words. -/
def weightOf (word : Word) : Float := if word.letters.length == 1 then 0.1 else 1

/-- Those of some words that are at a place, which has at least one character. -/
def chosenOf (words : Array Word) (start stop : Nat) : Option (Nat × Nat) :=
  let first := words.size - (words.filter fun word => start < word.stop).size
  let next := (words.filter fun word => word.start < max stop (start + 1)).size
  if first < next then some (first, next - 1) else none

/-- How many words on either side of a place can say what it belongs to. -/
def reach : Nat := 60

/-- What a page says around some of its text. Words of the same paragraph count much more than others. Those that are closer count
more, too. -/
def ofPage (page : PageText) (start stop : Nat) : Quote :=
  let words := Word.ofPage page
  let (left, right) := page.paragraphAround start
  let chosen := chosenOf words start stop
  let place := (chosen.map (·.1)).getD (words.filter (·.stop ≤ start)).size
  let before := place - reach
  { words := (words.extract before (place + reach)).mapIdx fun index word =>
      let distance := (max (before + index) place - min (before + index) place).toFloat
      let isNear := left ≤ word.start && word.stop ≤ right
      let isChosen := chosen.any (·.1 == before + index)
      (word.letters, (if isChosen then 3 else 1) * (if isNear then 1 else 0.05) * weightOf word / (1 + distance / 10))
    chosen := chosen.map fun (first, last) => (first - before, last - before) }

/-- What all of some words say, around those from `start` to `stop`. -/
def ofWords (words : Array Word) (start stop : Nat := 0) : Quote where
  words := words.map fun word => (word.letters, weightOf word)
  chosen := chosenOf words start stop

/-- How well each of some texts fits. The fewer texts have a word, the more it counts, and words of a text that the quote does not
have count a little against it. -/
def fits (quote : Quote) (texts : Array (Array String)) : Array Float :=
  let wanted := quote.words.foldl (init := (∅ : HashMap String Float)) fun wanted (word, weight) =>
    wanted.alter word fun known => some (max weight (known.getD 0))
  let found := texts.map fun text => text.foldl (init := (∅ : HashSet String)) fun found word =>
    if wanted.contains word then found.insert word else found
  let counts := found.foldl (init := (∅ : HashMap String Nat)) fun counts found => found.fold (init := counts) fun counts word =>
    counts.alter word fun count => some (count.getD 0 + 1)
  (texts.zip found).map fun (text, found) =>
    found.fold (init := -0.0001 * (text.size - found.size).toFloat) fun sum word =>
      sum + wanted.getD word 0 / (counts.getD word 1).toFloat

/-- The indices of the texts that fit best, the best one first. -/
def best (quote : Quote) (texts : Array (Array String)) (count : Nat) : Array Nat :=
  let ranked := (quote.fits texts).mapIdx fun index fit => (fit, index)
  ((ranked.filter (0 < ·.1)).qsort fun (fit, index) (other, otherIndex) => other < fit || (fit == other && index < otherIndex)).map (·.2)
    |>.extract 0 count

/-- Whether at least that share of it is in a text. -/
def isIn (quote : Quote) (text : Array Word) (least : Float) : Bool :=
  let text := text.foldl (init := (∅ : HashSet String)) fun text word => text.insert word.letters
  let (there, all) := quote.words.foldl (init := ((0 : Float), (0 : Float))) fun (there, all) (word, weight) =>
    (if text.contains word then there + weight else there, all + weight)
  there > least * all

/-- The word of a text that one of the quote is, or that is short for it or the other way round, as in the names of people and
journals. The words around tell which one it is. -/
def match? (quote : Quote) (index : Nat) (text : Array Word) : Option Word := do
  let word := (← quote.words[index]?).1
  let (said, written) := (quote.words.map (·.1), text.map (·.letters))
  -- Names can be the other way round, so words count that are near on any side, but more so if they are on the same one.
  let near (words : Array String) (index : Nat) : List (String × Int) :=
    [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5].filterMap fun shift : Int =>
      if index + shift < 0 then none else (words[(index + shift).toNat]?).map (·, shift)
  let around := near said index
  let fit (at_ : Nat) : Float := (near written at_).foldl (init := 0) fun sum (other, shift) =>
    around.foldl (init := sum) fun sum (one, distance) =>
      if one != other || one == word then sum
      else sum + (if shift == distance then 1 else 0.5) / (shift.natAbs * distance.natAbs).toFloat
  let all := Array.range text.size
  let same := all.filter (written[·]? == some word)
  let isShort (one other : String) : Bool := other.startsWith one && !one.any Char.isDigit
  let alike := all.filter fun at_ => (written[at_]?).any (fun other => isShort word other || isShort other word) && fit at_ > 0
  let at_ ← PageText.closest? (if same.isEmpty then alike else same) (- fit ·)
  text[at_]?

/-- Where a text has the chosen words, or as much of them as it has. -/
def placeIn? (quote : Quote) (text : Array Word) : Option (Nat × Nat) := do
  let (first, last) ← quote.chosen
  let start ← quote.match? first text <|> quote.match? last text
  let stop := (quote.match? last text).getD start
  -- A long selection can have words that the text has in another order.
  return (start.start, if start.stop ≤ stop.stop && stop.stop ≤ start.stop + 400 then stop.stop else start.stop)

end Quote

/-- The words of an entry from its key on. Their places count from there. -/
private def wordsOf (database : String) (entry : Latex.Bibliography.Entry) : Array Word :=
  Word.ofSource (Text.between database entry.start entry.stop)

private def charactersBefore (database : String) (entry : Latex.Bibliography.Entry) : Nat :=
  (Text.between database 0 entry.start).length

/-- Where in a database a reference comes from: what is chosen in the quote, or else the key of the entry. It is in one of the
entries with these keys, or in none if it is a footnote, which can be in a list of references, too. -/
def Quote.source? (quote : Quote) (database : String) (keys : Array String) : Option (Nat × Nat) := do
  let entries := (Latex.Bibliography.read database).filter fun entry => keys.contains entry.key
  let texts := entries.map (wordsOf database)
  let index ← (quote.best (texts.map (·.map Word.letters)) 1)[0]?
  let (entry, text) := (← entries[index]?, ← texts[index]?)
  guard (quote.isIn text 0.35)
  let (start, stop) := (quote.placeIn? text).getD (0, entry.key.length)
  let before := charactersBefore database entry
  return (before + start, before + stop)

/-- Which of some references comes from the entry at a place in a database, or else from the next one, and where it has the words
from there. An entry that is not cited can share words with a reference, too, but another one fits that better. -/
def referenceFrom? (database : String) (start stop : Nat) (references : Array (Array Word)) : Option (Nat × Option (Nat × Nat)) := do
  let offset := (String.ofList (database.toList.take start)).utf8ByteSize
  let entries := Latex.Bibliography.read database
  let own ← entries.findIdx? (offset ≤ ·.stop + 1) <|> (if entries.isEmpty then none else some (entries.size - 1))
  let entry ← entries[own]?
  let before := charactersBefore database entry
  let texts := entries.map (wordsOf database)
  let quote := Quote.ofWords (texts.getD own #[]) (start - before) (stop - before)
  let quote := if stop ≤ before + entry.key.length then { quote with chosen := none } else quote
  let index ← (quote.best (references.map (·.map Word.letters)) 1)[0]?
  let reference ← references[index]?
  let whole := Quote.ofWords reference
  let fits := whole.fits (texts.map (·.map Word.letters))
  guard (0.7 * fits.foldl max 0 ≤ fits.getD own 0 && whole.isIn (texts.getD own #[]) 0.25)
  return (index, quote.placeIn? reference)

end Web
