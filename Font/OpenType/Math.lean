import Font.OpenType.Sized

/-!
# Fonts for mathematics

TeX's own fonts for formulas say in their `\fontdimen`s how far a fraction is from its line, and lead from a bracket to a larger
one. An OpenType font has a table `MATH` for that and for more. These are the questions that XeTeX has for it, with its answers.
-/

namespace Font.OpenType

open Pdf (word16 signed16)

/-- What a font says of all formulas, by the names in the description of OpenType and in the order of the table. In XeTeX
`\fontdimen10` is the first of them. -/
inductive MathConstant where
  | scriptPercentScaleDown | scriptScriptPercentScaleDown
  | delimitedSubFormulaMinHeight | displayOperatorMinHeight
  | mathLeading | axisHeight | accentBaseHeight | flattenedAccentBaseHeight
  | subscriptShiftDown | subscriptTopMax | subscriptBaselineDropMin
  | superscriptShiftUp | superscriptShiftUpCramped | superscriptBottomMin | superscriptBaselineDropMax
  | subSuperscriptGapMin | superscriptBottomMaxWithSubscript | spaceAfterScript
  | upperLimitGapMin | upperLimitBaselineRiseMin | lowerLimitGapMin | lowerLimitBaselineDropMin
  | stackTopShiftUp | stackTopDisplayStyleShiftUp | stackBottomShiftDown | stackBottomDisplayStyleShiftDown
  | stackGapMin | stackDisplayStyleGapMin
  | stretchStackTopShiftUp | stretchStackBottomShiftDown | stretchStackGapAboveMin | stretchStackGapBelowMin
  | fractionNumeratorShiftUp | fractionNumeratorDisplayStyleShiftUp
  | fractionDenominatorShiftDown | fractionDenominatorDisplayStyleShiftDown
  | fractionNumeratorGapMin | fractionNumDisplayStyleGapMin | fractionRuleThickness
  | fractionDenominatorGapMin | fractionDenomDisplayStyleGapMin
  | skewedFractionHorizontalGap | skewedFractionVerticalGap
  | overbarVerticalGap | overbarRuleThickness | overbarExtraAscender
  | underbarVerticalGap | underbarRuleThickness | underbarExtraDescender
  | radicalVerticalGap | radicalDisplayStyleVerticalGap | radicalRuleThickness | radicalExtraAscender
  | radicalKernBeforeDegree | radicalKernAfterDegree | radicalDegreeBottomRaisePercent
deriving BEq, Repr

/-- A larger form of a glyph. -/
structure LargerGlyph where
  glyph : GlyphId
  /-- Its height or its width, whichever is larger than before. -/
  length : Int
deriving BEq, Inhabited, Repr

/-- A piece of a glyph that can have any size. -/
structure GlyphPart where
  glyph : GlyphId
  /-- Whether it can be repeated, or left out. -/
  isExtender : Bool
  /-- How far the pieces before and after it can overlap with it. -/
  startConnector : Int
  endConnector : Int
  length : Int
deriving BEq, Inhabited, Repr

/-- A piece in its place in a glyph. -/
structure PlacedPart where
  glyph : GlyphId
  /-- How far it can overlap with the piece before it, if the glyph is as short as it can be with these pieces. -/
  mostOverlap : Int
  /-- How far it has to overlap with that piece. -/
  leastOverlap : Int
deriving BEq, Inhabited, Repr

namespace Face

/-- A part of the table `MATH`: 6 is about single glyphs, and 8 has larger ones. -/
private def mathPart (face : Face) (field : Nat) : Nat :=
  follow face.data face.mathTable (face.mathTable + field)

/-- What a list has for a glyph, or nothing if the glyph isn't in it: 0 is the list of italic corrections, and 2 that of places
for accents. -/
private def listed? (face : Face) (field : Nat) (glyph : GlyphId) : Option Int :=
  let { data, .. } := face
  let info := face.mathPart 6
  let list := follow data info (info + field)
  (coverage? data (follow data list list) glyph).map fun i =>
    if i < word16 data (list + 2) then signed16 data (list + 4 + 4 * i) else 0

/-- Where larger forms of a glyph are. -/
private def construction (face : Face) (glyph : GlyphId) (isHorizontal : Bool) : Nat :=
  let { data, .. } := face
  let list := face.mathPart 8
  let (upright, lying) := (word16 data (list + 6), word16 data (list + 8))
  let (glyphs, before, count) := if isHorizontal then (list + 4, upright, lying) else (list + 2, 0, upright)
  match coverage? data (follow data list glyphs) glyph with
  | some i => if i < count then follow data list (list + 10 + 2 * (before + i)) else data.size
  | none => data.size

/-- A corner of a glyph. The number is the one that it has in the table. -/
private inductive Corner where
  | topRight | topLeft | bottomRight | bottomLeft

/-- How far another glyph moves away from a corner of a glyph at some height. It's negative where the corner has room. -/
private def cornerKern (face : Face) (glyph : GlyphId) (corner : Corner) (height : Int) : Int :=
  let { data, .. } := face
  let info := face.mathPart 6
  let list := follow data info (info + 6)
  match coverage? data (follow data list list) glyph with
  | some i =>
    if i ≥ word16 data (list + 2) then 0 else
    let steps := follow data list (list + 4 + 8 * i + 2 * corner.ctorIdx)
    let count := word16 data steps
    let passed := (List.range count).countP fun i => signed16 data (steps + 2 + 4 * i) ≤ height
    signed16 data (steps + 2 + 4 * (count + passed))
  | none => 0

end Face

namespace SizedFont

variable (font : SizedFont)

/-- What the font says of all formulas. It's a percentage if the name says so, and else a length. A font that isn't for
mathematics has 0. -/
def mathConstant (constant : MathConstant) : Int :=
  font.parameters.getD (constant.ctorIdx + 9) 0

/-- What XeTeX takes for a `\fontdimen` of TeX's symbols, the fonts of family 2, if the font there is one for mathematics. -/
def symbolParameter : (number : Nat) → Int
  | 5 => font.mathConstant .accentBaseHeight
  | 6 => font.size
  | 8 => font.mathConstant .fractionNumeratorDisplayStyleShiftUp
  | 9 => font.mathConstant .fractionNumeratorShiftUp
  | 10 => font.mathConstant .stackTopShiftUp
  | 11 => font.mathConstant .fractionDenominatorDisplayStyleShiftDown
  | 12 => font.mathConstant .fractionDenominatorShiftDown
  | 13 | 14 => font.mathConstant .superscriptShiftUp
  | 15 => font.mathConstant .superscriptShiftUpCramped
  | 16 | 17 => font.mathConstant .subscriptShiftDown
  | 18 => font.mathConstant .superscriptBaselineDropMax
  | 19 => font.mathConstant .subscriptBaselineDropMin
  | 20 => font.mathConstant .delimitedSubFormulaMinHeight
  | 21 => min (3 * font.size / 2) (font.mathConstant .delimitedSubFormulaMinHeight)
  | 22 => font.mathConstant .axisHeight
  | _ => 0

/-- The same for family 3, which has large symbols. -/
def extensionParameter : (number : Nat) → Int
  | 5 => font.mathConstant .accentBaseHeight
  | 6 => font.size
  | 8 => font.mathConstant .fractionRuleThickness
  | 9 => font.mathConstant .upperLimitGapMin
  | 10 => font.mathConstant .lowerLimitGapMin
  | 11 => font.mathConstant .upperLimitBaselineRiseMin
  | 12 => font.mathConstant .lowerLimitBaselineDropMin
  | 13 => font.mathConstant .stackGapMin
  | _ => 0

/-- The larger forms of a glyph, the smallest first. That is often the glyph itself. -/
def largerGlyphs (glyph : GlyphId) (isHorizontal : Bool) : Array LargerGlyph :=
  let { data, .. } := font.face
  let construction := font.face.construction glyph isHorizontal
  .ofFn (n := word16 data (construction + 2)) fun i =>
    let record := construction + 4 + 4 * i
    { glyph := (word16 data record).toUInt32, length := font.length (signed16 data (record + 2)) }

/-- The pieces for a glyph of any size, from left to right or from bottom to top. There are none if it can't have any size. -/
def parts (glyph : GlyphId) (isHorizontal : Bool) : Array GlyphPart :=
  let { data, .. } := font.face
  let construction := font.face.construction glyph isHorizontal
  let assembly := follow data construction construction
  .ofFn (n := word16 data (assembly + 4)) fun i =>
    let record := assembly + 6 + 10 * i
    { glyph := (word16 data record).toUInt32, isExtender := word16 data (record + 8) &&& 1 != 0
      startConnector := font.length (signed16 data (record + 2)), endConnector := font.length (signed16 data (record + 4))
      length := font.length (signed16 data (record + 6)) }

/-- How far pieces of a glyph overlap at least. -/
def minConnectorOverlap : Int :=
  font.length (signed16 font.face.data (font.face.mathPart 8))

/-- Puts pieces together for a glyph that can be at least `size` long. Those that can be repeated are as often in it as that takes,
and all of them equally often. -/
def assemble (parts : Array GlyphPart) (size : Int) : Array PlacedPart :=
  let place (copies : Nat) : Array PlacedPart × Int :=
    let repeated := parts.flatMap fun part => if part.isExtender then .replicate copies part else #[part]
    let (placed, length, _) := repeated.foldl (init := (#[], 0, 0)) fun (placed, length, room) part =>
      let mostOverlap := min part.startConnector room
      let leastOverlap := min mostOverlap font.minConnectorOverlap
      (placed.push { glyph := part.glyph, mostOverlap, leastOverlap }, length - leastOverlap + part.length, part.endConnector)
    (placed, length)
  let copies : Nat :=
    if (place 0).2 ≥ size || !parts.any (·.isExtender) then 0 else
    let (one, two) := ((place 1).2, (place 2).2)
    if one ≥ size || two ≤ one then 1 else 1 + ((size - one + (two - one) - 1) / (two - one)).toNat
  (place copies).1

/-- The italic correction of a glyph in a formula. -/
def mathItalicCorrection (glyph : GlyphId) : Int :=
  font.length ((font.face.listed? 0 glyph).getD 0)

/-- Where the middle of an accent goes over a glyph, and which place of an accent goes there. -/
def accentPosition (glyph : GlyphId) : Int :=
  font.length ((font.face.listed? 2 glyph).getD ((font.face.advance glyph).toInt / 2))

/-- How far a superscript or a subscript moves away from a glyph so that they fit into each other. It's negative if it moves
closer. `shift` is how far the script was moved up or down. -/
def scriptKern (glyph : GlyphId) (scriptFont : SizedFont) (script : GlyphId) (isSuperscript : Bool) (shift : Int) : Int :=
  let ratio := scriptFont.sizeInPoints / font.sizeInPoints
  let units (font : SizedFont) (points : Float32) : Int :=
    whole (points * font.face.unitsPerEm.toFloat32 / font.sizeInPoints)
  let edge (font : SizedFont) (glyph : GlyphId) (isTop : Bool) : Int :=
    let { bottom, top, .. } := (font.face.box? glyph).getD {}
    units font (font.points (if isTop then top else bottom).toFloat32)
  let (own, others) := (edge font glyph isSuperscript, edge scriptFont script !isSuperscript)
  let rise := units font (unscaled shift).toFloat32 * if isSuperscript then 1 else -1
  let kernAt (height scriptHeight : Int) : Int :=
    let (corner, scriptCorner) := if isSuperscript then (.topRight, .bottomLeft) else (.bottomRight, .topLeft)
    let scriptKern := scriptFont.face.cornerKern script scriptCorner scriptHeight
    whole (toFloat32 (font.face.cornerKern glyph corner height) + ratio * toFloat32 scriptKern)
  font.length <| max (kernAt (whole (toFloat32 rise + ratio * toFloat32 others)) others)
    (kernAt own (whole (toFloat32 (own - rise) / ratio)))
where
  toFloat32 (number : Int) : Float32 := .ofInt number
  whole (number : Float32) : Int := number.toInt64.toInt

end SizedFont

end Font.OpenType
