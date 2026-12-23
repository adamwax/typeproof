import Font.OpenType.Face

/-!
# What a document can ask of a font

LaTeX's package `fontspec` looks up whether a font has a script, a language or a feature before it uses them. XeTeX answers with
lists of their names, one entry at a time.
-/

namespace Font.OpenType.Face

open Pdf (word16 word32)

/-- The scripts that the font says it's for. -/
def scripts (face : Face) : Array Tag := face.substitution.scriptTags

/-- The languages that the font treats in their own way in a script. In XeTeX's answer some can be missing that only `GPOS` has,
and 0 is in their place. -/
def languages (face : Face) (script : Tag) : Array Tag :=
  (face.scripts.idxOf? script).elim #[] fun i =>
    let (substituting, positioning) := (face.substitution.languageTags i, face.positioning.languageTags i)
    (Array.range (substituting.size + positioning.size)).map fun i => (substituting[i]?.or positioning[i]?).getD 0

/-- The features for a script and a language, or for all languages without a treatment of their own if the language is 0. -/
def features (face : Face) (script language : Tag) : Array Tag :=
  face.substitution.featureTags script language ++ face.positioning.featureTags script language

/-- The number of the glyph with a name, or 0. -/
def glyphNamed (face : Face) (name : String) : GlyphId :=
  ((face.glyphNames.get.idxOf? name).getD 0).toUInt32

/-- The runs of characters that the map at `position` has glyphs for, in order. There can be some in them that it has none for. -/
private def characterRuns (data : ByteArray) (position : Nat) : Array (Nat × Nat) :=
  let counted (first count : Nat) : Array (Nat × Nat) := if count == 0 then #[] else #[(first, first + count - 1)]
  match word16 data position with
  | 0 => counted 0 256
  | 4 =>
    let segments := word16 data (position + 6) / 2
    .ofFn (n := segments) fun i => (word16 data (position + 16 + 2 * segments + 2 * i), word16 data (position + 14 + 2 * i))
  | 6 => counted (word16 data (position + 6)) (word16 data (position + 8))
  | 10 => counted (word32 data (position + 12)) (min data.size (word32 data (position + 16)))
  | format =>
    if format != 12 && format != 13 then #[] else
    .ofFn (n := min (word32 data (position + 12)) (data.size / 12)) fun i =>
      (word32 data (position + 16 + 12 * i), word32 data (position + 20 + 12 * i))

/-- The first and the last character that the font has, or 0 twice if it has none. -/
def characterRange (face : Face) : UInt32 × UInt32 :=
  let runs := characterRuns face.data face.characters
  let first? := runs.findSome? fun (first, last) => find 1 (last + 1 - first) first.toUInt32
  let last? := runs.findSomeRev? fun (first, last) => find (0 - 1) (last + 1 - first) last.toUInt32
  (first?.getD 0, last?.getD 0)
where
  find (step : UInt32) : (count : Nat) → UInt32 → Option UInt32
    | 0, _ => none
    | count + 1, char => if face.has char then some char else find step count (char + step)

end Font.OpenType.Face
