import Font.OpenType.Face

/-! What an OpenType font says of all its glyphs together. -/

namespace Font.OpenType

open Pdf (word16 word32 signed16)

/-- Lengths that hold for the whole font, in its units. -/
structure Measures where
  /-- How far letters go up from the baseline. -/
  ascent : Int
  /-- Where letters end below the baseline, so it's negative. -/
  descent : Int
  /-- The space between two lines, apart from what letters reach. -/
  lineGap : Int
  /-- The height of a capital letter and of a small one, or 0 if the font doesn't say. -/
  capHeight : Int
  xHeight : Int
  /-- The angle between letters and the vertical in 65536ths of a degree, negative if they lean to the right. -/
  italicAngle : Int
deriving BEq, Inhabited, Repr

/-- The sizes that a font is made for, in tenths of a PostScript point. -/
structure SizeRange where
  designSize : Nat
  /-- The number that all fonts share that differ in nothing but these sizes, or 0. -/
  family : Nat
  /-- It's for sizes above `smallest`, up to `largest`. Both can be 0. -/
  smallest : Nat
  largest : Nat
deriving BEq, Inhabited, Repr

namespace Face

/-- Where a table is. A table that the font lacks is at the end of the file, where every number is 0. -/
private def position (face : Face) (name : String) : Nat := ((face.table? (tag name)).map (·.1)).getD face.data.size

/-- The ascent and descent in the table `hhea`, which `xdvipdfmx` always takes for the frames of links. -/
def lineMeasures (face : Face) : Int × Int :=
  let hhea := face.position "hhea"
  (signed16 face.data (hhea + 4), signed16 face.data (hhea + 6))

/-- Reads the font's own measures. There are several places for the first two, and XeTeX takes FreeType's choice. -/
def measures (face : Face) : Measures :=
  let { data, .. } := face
  let position := face.position
  let os2 := position "OS/2"
  let signed (position : Nat) : Int := signed16 data position
  let typographic := (signed (os2 + 68), signed (os2 + 70))
  let ((ascent, descent), lineGap) :=
    if word16 data (os2 + 62) &&& 128 != 0 then (typographic, signed (os2 + 72))
    else if face.lineMeasures != (0, 0) then (face.lineMeasures, signed (position "hhea" + 8))
    else if typographic != (0, 0) then (typographic, signed (os2 + 72))
    else ((signed (os2 + 74), -signed (os2 + 76)), 0)
  let hasHeights := word16 data os2 ≥ 2 && os2 < data.size
  { ascent, descent, lineGap
    xHeight := if hasHeights then signed (os2 + 86) else 0
    capHeight := if hasHeights then signed (os2 + 88) else 0
    italicAngle := signed (position "post" + 4) * 65536 + word16 data (position "post" + 6) }

/-- Where the table `MATH` is. Fonts for mathematics have it, and for others this is the end of the file. -/
def mathTable (face : Face) : Nat :=
  match face.table? (tag "MATH") with
  | some (position, _) => if word16 face.data position == 1 then position else face.data.size
  | none => face.data.size

/-- Whether the font is made for mathematics. -/
def isMath (face : Face) : Bool := face.mathTable < face.data.size

/-- What the font says of all formulas, in the order of `MathConstant`. The first two and the last are percentages. -/
def mathConstants (face : Face) : Array Int := Id.run do
  unless face.isMath do return #[]
  let { data, .. } := face
  let list := follow data face.mathTable (face.mathTable + 4)
  let constants := (Array.range 56).map fun i => signed16 data (list + if i < 4 then 2 * i else 4 * i - 8)
  /- Cambria Math has the third and the fourth in each other's place, and Microsoft Word knows that. -/
  let isCambria := (face.table? (tag "MATH")).any fun (position, stop) => stop - position == 25722
  return if isCambria && constants.extract 2 4 == #[3000, 2500] then constants.swapIfInBounds 2 3 else constants

/-- The sizes that the font is made for, if it says so in the feature `size`. Some of Adobe's old programs counted the place of
that from the list of all features. -/
def sizeRange? (face : Face) : Option SizeRange :=
  let { data, features, .. } := face.positioning
  (List.range (word16 data features)).findSome? fun i => do
    guard ((word32 data (features + 2 + 6 * i)).toUInt32 == tag "size")
    let feature := features + word16 data (features + 6 + 6 * i)
    let offset := word16 data feature
    guard (offset != 0)
    (read? data (feature + offset)).or (read? data (features + offset))
where
  read? (data : ByteArray) (position : Nat) : Option SizeRange :=
    let field (i : Nat) : Nat := word16 data (position + 2 * i)
    let range := { designSize := field 0, family := field 1, smallest := field 3, largest := field 4 }
    let isAlone := (List.range 4).all fun i => field (i + 1) == 0
    let isSound := field 3 ≤ field 0 && field 0 ≤ field 4 && 256 ≤ field 2 && field 2 < 32768
    if field 0 != 0 && (isAlone || isSound) then some range else none

end Face

end Font.OpenType
