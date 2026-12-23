import Font.OpenType.Characters
import Font.OpenType.Word
import Pdf.Spelling
import Std.Data.HashMap

/-! What one gets by copying words from a PDF. A glyph of a font stands for the same text wherever it is. Where a word means
something else, its text has to stand beside the glyphs. -/

namespace Pdf.WordText

open Font.OpenType (Word PlacedGlyph)

/-- Glyphs side by side that stand for some characters of a word together, such as a letter and its accent. -/
structure Part where
  glyphs : Array PlacedGlyph
  /-- Missing for glyphs that a document chose by their numbers. -/
  text? : Option String

def parts (word : Word) : Array Part := Id.run do
  let { text, glyphs, .. } := word
  if text.isEmpty then return #[{ glyphs, text? := none }]
  let isStart := glyphs.foldl (init := Array.replicate text.size false) fun isStart glyph => isStart.setIfInBounds glyph.cluster true
  /- What the glyphs stand for whose text starts at each character. -/
  let mut texts := Array.replicate text.size ""
  let mut last := 0
  for char in text, isStart in isStart, index in [0:text.size] do
    if isStart then last := index
    texts := texts.modify last (·.push (.ofNat char.toNat))
  let mut parts := #[]
  let mut first := 0
  for h : index in [0:glyphs.size] do
    let start := glyphs[index].cluster
    if glyphs[index + 1]?.all (·.cluster != start) then
      parts := parts.push { glyphs := glyphs.extract first (index + 1), text? := texts.getD start "" }
      texts := texts.setIfInBounds start ""
      first := index + 1
  return parts

/-- How often each of several texts comes up. -/
abbrev Counts := Std.HashMap String Nat

def Counts.add (counts : Counts) (text : String) (times : Nat) : Counts :=
  counts.alter text fun count? => some (count?.getD 0 + times)

/-- The text that comes up most often. -/
def Counts.most? (counts : Counts) : Option String :=
  (counts.fold (init := none) more).map (·.1)
where
  more (best? : Option (String × Nat)) (text : String) (count : Nat) : Option (String × Nat) :=
    match best? with
    | some (other, highest) => if highest < count || highest == count && text < other then some (text, count) else best?
    | none => some (text, count)

/-- What the words of a document show of a font. -/
structure Uses where
  /-- How often each glyph stands for each text by itself. -/
  alone : Std.HashMap Nat Counts := {}
  /-- How often glyphs stand for a text together. -/
  together : Std.HashMap (String × List Nat) Nat := {}

def Uses.add (uses : Uses) (word : Word) : Uses :=
  (parts word).foldl (init := uses) fun { alone, together } { glyphs, text? } =>
    match glyphs, text? with
    | #[glyph], some text => { together, alone := alone.alter glyph.id.toNat fun counts? => some ((counts?.getD {}).add text 1) }
    | _, _ =>
      let ids := glyphs.toList.map (·.id.toNat)
      { alone := ids.foldl (·.insertIfNew · {}) alone
        together := text?.elim together fun text => together.alter (text, ids) fun count? => some (count?.getD 0 + 1) }

/-- The characters of a text, with accents and the parts of a vowel apart. -/
partial def takenApart (text : List Char) : List Char :=
  text.flatMap fun letter => match Font.OpenType.decompose? letter.val with
    | some (first, second) => takenApart [.ofNat first.toNat] ++ if second == 0 then [] else [.ofNat second.toNat]
    | none => [letter]

/-- What is left of a text without some of its letters. There is nothing if it lacks one of them. -/
def without? (text letters : List Char) : Option (List Char) :=
  letters.foldlM (init := text) fun left letter => if left.contains letter then some (left.erase letter) else none

/-- The text that each glyph stands for. That is what it stands for most often by itself, or else its character in the font. What else
is known comes from texts that it shows together with others: what these leave of such a text belongs to the widest of the glyphs
that nothing is known of, so that dots and accents beside it stand for nothing. -/
def Uses.texts (uses : Uses) (characters : Std.HashMap Nat String) (width : Nat → Int) : Std.HashMap Nat String :=
  let known := uses.alone.filterMap fun glyph counts => counts.most?.or characters[glyph]?
  let found : Std.HashMap Nat Counts := uses.together.fold (init := {}) fun found (text, glyphs) times =>
    let (named, others) := glyphs.partition known.contains
    let letters := named.flatMap fun glyph => (known.getD glyph "").toList
    let left? := (without? text.toList letters).or (without? (takenApart text.toList) letters)
    let widest := others.foldl (init := others.headD 0) fun widest glyph => if width widest < width glyph then glyph else widest
    left?.elim found fun left => others.foldl (init := found) fun found glyph =>
      found.alter glyph fun counts? => some ((counts?.getD {}).add (if glyph == widest then .ofList left else "") times)
  found.fold (init := known) fun texts glyph counts => counts.most?.elim texts (texts.insert glyph)

/-- Whether glyphs spell out a text by themselves. In Hebrew and Arabic, the letters of one part of a word can be in any order, since
programs that turn them around differ in that. -/
def Part.isSpelledBy (part : Part) (texts : Std.HashMap Nat String) : Bool :=
  part.text?.all fun text =>
    let known := "".intercalate (part.glyphs.toList.map fun glyph => texts.getD glyph.id.toNat "")
    let sorted (text : String) : Array Char := text.toList.toArray.qsort (· < ·)
    known == text || Spelling.isRightToLeft text && sorted known == sorted text

end Pdf.WordText
