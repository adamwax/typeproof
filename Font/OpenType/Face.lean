import Font.OpenType.Layout
import Pdf.TrueType

/-! What an OpenType font says of its glyphs one by one. -/

namespace Font.OpenType

open Pdf (word16 word32 signed16 Cff)
open Pdf.Syntax (byteAt)

/-- How far glyphs move the pen in one direction. -/
structure Advances where
  /-- Where the glyphs' records start, each with an advance and a side bearing. -/
  position : Nat
  /-- Where the table with the records ends. -/
  stop : Nat
  /-- How many glyphs have a record. The last one's advance is that of all glyphs after it, which have a side bearing
  only. -/
  count : Nat
deriving Inhabited

namespace Advances

/-- How far a glyph moves the pen. -/
def advance (advances : Advances) (data : ByteArray) (glyph : GlyphId) : Nat :=
  let { position, stop, count } := advances
  let record := position + 4 * min glyph.toNat (count - 1)
  if count == 0 || record + 2 > stop then 0 else word16 data record

/-- How far a glyph's box is from where the glyph starts. -/
def bearing (advances : Advances) (data : ByteArray) (glyph : Nat) : Int :=
  let { position, stop, count } := advances
  let place := position + if glyph < count then 4 * glyph + 2 else 2 * (count + glyph)
  if count == 0 || place + 2 > stop then 0 else signed16 data place

end Advances

/-- A box around a glyph, in the font's units. -/
structure Box where
  left : Int32 := 0
  bottom : Int32 := 0
  right : Int32 := 0
  top : Int32 := 0
deriving BEq, Inhabited, Repr

namespace Box

@[inline] def width (box : Box) : Int32 := box.right - box.left

@[inline] def height (box : Box) : Int32 := box.top - box.bottom

/-- The box around some points. -/
def ofPoints (points : Array (Float × Float)) : Box :=
  match points[0]? with
  | none => {}
  | some (x, y) =>
    let (left, bottom, right, top) := points.foldl (init := (x, y, x, y)) fun (left, bottom, right, top) (x, y) =>
      (min left x, min bottom y, max right x, max top y)
    { left := round left, bottom := round bottom, right := round right, top := round top }
where
  round (value : Float) : Int32 := value.round.toInt32

/-- The box around all points of an outline, also those that only guide its curves. FreeType has them in 1024ths of a unit
first, and then rounds them down to whole units. -/
def ofPath (path : Pdf.Path) : Box :=
  ofPoints <| path.flatMap fun
    | .move x y | .line x y => #[(whole x, whole y)]
    | .curve x₁ y₁ x₂ y₂ x y => #[(whole x₁, whole y₁), (whole x₂, whole y₂), (whole x, whole y)]
    | .close => #[]
where
  whole (value : Float) : Float := ((value * 1024).round / 1024).floor

end Box

/-- The points of a TrueType glyph and where on the baseline the glyph starts, which its side bearing says. `place` tells the
first byte of an outline and the one after its last. A glyph can be put together from others. The coordinates are rounded as in
FreeType. -/
def outlinePoints (data : ByteArray) (place : Nat → Nat × Nat) (bearing : Nat → Int) :
    (depth : Nat) → (glyph : Nat) → Option (Array (Float × Float) × Float)
  | 0, _ => none
  | depth + 1, glyph => do
    let (start, stop) := place glyph
    let contours := if stop ≤ start then 0 else signed16 data start
    if contours == 0 then return (#[], .ofInt (-bearing glyph))
    let mut origin := .ofInt (signed16 data (start + 2) - bearing glyph)
    if contours > 0 then
      let count := word16 data (start + 8 + 2 * contours.toNat) + 1
      let instructions := start + 10 + 2 * contours.toNat
      let (flags, next) := Pdf.TrueType.flags data (instructions + 2 + word16 data instructions) 0 0 .empty count
      let (xs, next) := Pdf.TrueType.coordinates data next flags 2 16
      return (xs.zip (Pdf.TrueType.coordinates data next flags 4 32).1, origin)
    let mut points := #[]
    let mut position := start + 10
    let mut hasMore := true
    while hasMore && position + 4 ≤ stop do
      let flags := word16 data position
      let has (bit : Nat) : Bool := flags &&& bit != 0
      let fraction (i : Nat) : Float := .ofInt (signed16 data i) / 16384
      let (part, itsOrigin) ← outlinePoints data place bearing depth (word16 data (position + 2))
      let mut part := part
      if has 0x200 then origin := itsOrigin
      let arguments := position + 4
      position := arguments + if has 1 then 4 else 2
      let (a, b, c, d) :=
        if has 8 then (fraction position, 0, 0, fraction position)
        else if has 64 then (fraction position, 0, 0, fraction (position + 2))
        else if has 128 then
          (fraction position, fraction (position + 2), fraction (position + 4), fraction (position + 6))
        else (1, 0, 0, 1)
      let isScaled := has (8 ||| 64 ||| 128)
      if isScaled then
        part := part.map fun (x, y) => ((x * a).round + (y * c).round, (x * b).round + (y * d).round)
        position := position + if has 8 then 2 else if has 64 then 4 else 8
      let (x, y) ←
        if has 2 then
          let (x, y) := if has 1 then (signed16 data arguments, signed16 data (arguments + 2))
            else (signed8 arguments, signed8 (arguments + 1))
          let (x, y) : Float × Float := (.ofInt x, .ofInt y)
          if isScaled && has 0x800 then pure ((x * (a * a + c * c).sqrt).round, (y * (b * b + d * d).sqrt).round)
          else pure (x, y)
        else
          -- Two points are laid over each other.
          let (own, new) := if has 1 then (word16 data arguments, word16 data (arguments + 2))
            else ((byteAt data arguments).toNat, (byteAt data (arguments + 1)).toNat)
          let (x, y) ← points[own]?
          let (x', y') ← part[new]?
          pure (x - x', y - y')
      points := points ++ part.map fun (x', y') => (x' + x, y' + y)
      hasMore := has 32
    return (points, origin)
where
  signed8 (i : Nat) : Int :=
    let byte := byteAt data i
    if byte < 128 then byte.toNat else (byte.toNat : Int) - 256

structure Face where
  data : ByteArray
  /-- Where each table starts and ends. -/
  tables : Array (Tag × Nat × Nat)
  unitsPerEm : Nat
  glyphCount : Nat
  /-- Where the map is that leads from characters to glyphs. -/
  characters : Nat
  /-- The font's glyph for a character, or 0. -/
  glyph : UInt32 → GlyphId
  /-- Where the table is that says which glyphs to use before variation selectors. -/
  variations : Option Nat
  horizontal : Advances
  vertical : Advances
  /-- How far glyphs without a record move the pen down. -/
  lineHeight : Int32
  /-- The outlines, if the font has them in the table `CFF`. -/
  compact : Thunk (Option Cff)
  /-- The names of the glyphs, or nothing if the font has none for them. -/
  glyphNames : Thunk (Array String)
  /-- The boxes around the glyphs, in blocks of 64, each found when it's asked for. -/
  boxes : Array (Thunk (Array (Thunk (Option Box))))
  definitions : Definitions
  substitution : FeatureTable
  positioning : FeatureTable

namespace Face

/-- The position of a table and of its end. -/
def table? (face : Face) (tag : Tag) : Option (Nat × Nat) :=
  (face.tables.find? (·.1 == tag)).map (·.2)

/-- Whether the font has outlines. Some have only pictures of their glyphs. -/
def hasOutlines (face : Face) : Bool :=
  [tag "glyf", tag "CFF "].any fun tag => (face.table? tag).isSome

/-- Where the outline of a glyph is in the table `glyf`, if the font has one. -/
def outlineSpan (face : Face) (glyph : Nat) : Nat × Nat :=
  let { data, glyphCount, .. } := face
  match face.table? (tag "glyf"), face.table? (tag "loca"), face.table? (tag "head") with
  | some (outlines, stop), some (offsets, _), some (head, _) =>
    let hasLongOffsets := word16 data (head + 50) != 0
    let offset (i : Nat) : Nat := if hasLongOffsets then word32 data (offsets + 4 * i) else 2 * word16 data (offsets + 2 * i)
    if glyph ≥ glyphCount then (0, 0) else (outlines + offset glyph, min stop (outlines + offset (glyph + 1)))
  | _, _, _ => (0, 0)

/-- Finds the box around a glyph from its outline, if the font has outlines. -/
private def measureBox (face : Face) (glyph : Nat) : Option Box := do
  guard (glyph < face.glyphCount)
  if (face.table? (tag "glyf")).isNone then return .ofPath ((← face.compact.get).outline glyph)
  let { data, horizontal, .. } := face
  return (outlinePoints data face.outlineSpan (horizontal.bearing data) 16 glyph).elim {} fun (points, origin) =>
    .ofPoints (points.map fun (x, y) => (x - origin, y))

/-- A point of a glyph's outline by its number, if they are in the table `glyf`. -/
def outlinePoint? (face : Face) (glyph : GlyphId) (i : Nat) : Option (Float × Float) := do
  let (points, origin) ← outlinePoints face.data face.outlineSpan (face.horizontal.bearing face.data) 16 glyph.toNat
  let (x, y) ← points[i]?
  return (x - origin, y)

/-- The box around a glyph, if the font has outlines. -/
def box? (face : Face) (glyph : GlyphId) : Option Box := do
  let glyph := glyph.toNat
  let block ← face.boxes[glyph / 64]?
  (← block.get[glyph % 64]?).get

/-- Looks characters up in the map at `position`. -/
def characterMap (data : ByteArray) (position : Nat) : UInt32 → GlyphId :=
  match word16 data position with
  | 0 => fun char => if char < 256 then (byteAt data (position + 6 + char.toNat)).toUInt32 else 0
  | 4 =>
    let segments := word16 data (position + 6) / 2
    let ends := position + 14
    let starts := ends + 2 * segments + 2
    let deltas := starts + 2 * segments
    let offsets := deltas + 2 * segments
    fun char =>
      let char := char.toNat
      match search? segments fun i => locate char (word16 data (starts + 2 * i)) (word16 data (ends + 2 * i)) with
      | none => 0
      | some i =>
        let delta := word16 data (deltas + 2 * i)
        match word16 data (offsets + 2 * i) with
        | 0 => (char + delta).toUInt16.toUInt32
        | offset =>
          match word16 data (offsets + 2 * i + offset + 2 * (char - word16 data (starts + 2 * i))) with
          | 0 => 0
          | glyph => (glyph + delta).toUInt16.toUInt32
  | 6 =>
    let first := word16 data (position + 6)
    let count := word16 data (position + 8)
    fun char =>
      let char := char.toNat
      if first ≤ char && char < first + count then (word16 data (position + 10 + 2 * (char - first))).toUInt32 else 0
  | 10 =>
    let first := word32 data (position + 12)
    let count := word32 data (position + 16)
    fun char =>
      let char := char.toNat
      if first ≤ char && char < first + count then (word16 data (position + 20 + 2 * (char - first))).toUInt32 else 0
  | format =>
    if format != 12 && format != 13 then fun _ => 0
    else
      let count := min (word32 data (position + 12)) (data.size / 12)
      fun char =>
        let char := char.toNat
        let group (i : Nat) : Nat := position + 16 + 12 * i
        match search? count fun i => locate char (word32 data (group i)) (word32 data (group i + 4)) with
        | none => 0
        | some i =>
          let first := word32 data (group i + 8)
          (if format == 12 then first + (char - word32 data (group i)) else first).toUInt32

private def isCollection (data : ByteArray) : Bool := word32 data 0 == (tag "ttcf").toNat

/-- How many fonts a file has. -/
def count (data : ByteArray) : Nat := if isCollection data then min data.size (word32 data 8) else 1

/-- Reads the font with the given number in a file, which may hold several. -/
def ofBytes (data : ByteArray) (number : Nat := 0) : Except String Face := do
  if number ≥ count data then throw "the file has fewer fonts"
  let start := if isCollection data then word32 data (12 + 4 * number) else 0
  unless [0x00010000, 0x00020000, (tag "OTTO").toNat, (tag "true").toNat].contains (word32 data start) do
    throw "not an OpenType font"
  let tables := Array.ofFn (n := word16 data (start + 4)) fun i =>
    let record := start + 12 + 16 * i
    let offset := word32 data (record + 8)
    ((word32 data record).toUInt32, offset, min data.size (offset + word32 data (record + 12)))
  let span? (name : String) : Option (Nat × Nat) := (tables.find? (·.1 == tag name)).map (·.2)
  let table? (name : String) : Option Nat := (span? name).map (·.1)
  let position (name : String) : Nat := (table? name).getD data.size
  let length (name : String) : Nat := (span? name).elim 0 fun (start, stop) => stop - start
  let some head := table? "head" | throw "the font has no `head` table"
  let some maxp := table? "maxp" | throw "the font has no `maxp` table"
  let glyphCount := word16 data (maxp + 4)
  let advances (header metrics : String) : Advances :=
    match table? header, span? metrics with
    | some header, some (position, stop) => { position, stop, count := word16 data (header + 34) }
    | _, _ => default
  let definitions := .read data (position "GDEF") (length "GDEF", length "GSUB", length "GPOS")
  let characters := (table? "cmap").bind chooseMap |>.getD data.size
  let glyphOf := characterMap data characters
  let compact : Thunk (Option Cff) := .mk fun _ => do
    let start ← table? "CFF "
    (Cff.ofBytes (data.extract start data.size)).toOption
  let face : Face := {
    data, tables, glyphCount, definitions, characters, compact, boxes := #[]
    unitsPerEm := max 1 (word16 data (head + 18))
    glyph := fun char =>
      let glyph := glyphOf char
      if glyph.toNat < glyphCount then glyph else 0
    glyphNames := .mk fun _ => match compact.get, span? "post" with
      | some compact, _ => compact.names
      | none, some post =>
        Pdf.TrueType.names { data, tables := #[("post", post)], unitsPerEm := 1, glyphs := #[], compact := none }
      | none, none => #[]
    variations := (table? "cmap").bind (subtable? · fun platform encoding => platform == 0 && encoding == 5)
    horizontal := advances "hhea" "hmtx"
    vertical := advances "vhea" "vmtx"
    lineHeight := match table? "OS/2" with
      | some position => lineHeight (position + 68)
      | none => lineHeight (position "hhea" + 4)
    substitution := .read data (position "GSUB") false definitions.markSets.size
    positioning := .read data (position "GPOS") true definitions.markSets.size }
  let boxes := .ofFn (n := (glyphCount + 63) / 64) fun block =>
    .mk fun _ => .ofFn (n := 64) fun i => .mk fun _ => face.measureBox (64 * block + i)
  return { face with boxes }
where
  /-- The last of the maps that `wanted` picks by platform and encoding. -/
  subtable? (cmap : Nat) (wanted : Nat → Nat → Bool) : Option Nat :=
    let record (i : Nat) := cmap + 4 + 8 * i
    ((List.range (word16 data (cmap + 2))).reverse.find? fun i =>
      wanted (word16 data (record i)) (word16 data (record i + 2))).map fun i => cmap + word32 data (record i + 4)
  /-- XeTeX leaves the choice to FreeType, which takes the last map that covers all of Unicode, or else the last
  for its first 65536 characters. -/
  chooseMap (cmap : Nat) : Option Nat :=
    subtable? cmap (fun platform encoding => platform == 3 && encoding == 10 || platform == 0 && encoding == 4)
      <|> subtable? cmap fun platform encoding =>
        platform == 0 && encoding != 5 || platform == 2 || platform == 3 && encoding == 1
  /-- From a font's highest to its lowest point. -/
  lineHeight (position : Nat) : Int32 :=
    .ofInt (signed16 data position - signed16 data (position + 2))

def has (face : Face) (char : UInt32) : Bool :=
  face.glyph char != 0

/-- The glyph for a character that a variation selector follows. Without a special one, it's that of the character
alone. -/
def variant (face : Face) (char selector : UInt32) : GlyphId :=
  special.getD (face.glyph char)
where
  special : Option GlyphId := do
    let position ← face.variations
    let data := face.data
    guard (word16 data position == 14)
    let record (i : Nat) : Nat := position + 10 + 11 * i
    let i ← search? (word32 data (position + 6)) fun i =>
      locate selector.toNat (word24 data (record i)) (word24 data (record i))
    let offset := word32 data (record i + 7)
    guard (offset != 0)
    let table := position + offset
    let mapping (i : Nat) : Nat := table + 4 + 5 * i
    let i ← search? (word32 data table) fun i =>
      locate char.toNat (word24 data (mapping i)) (word24 data (mapping i))
    return (word16 data (mapping i + 3)).toUInt32

/-- How far a glyph moves the pen, in the font's units. -/
def advance (face : Face) (glyph : GlyphId) : Int32 :=
  if glyph.toNat ≥ face.glyphCount then 0 else (face.horizontal.advance face.data glyph).toInt32

/-- How far a glyph moves the pen down in text that runs from top to bottom. -/
def downAdvance (face : Face) (glyph : GlyphId) : Int32 :=
  if face.vertical.count == 0 then face.lineHeight else (face.vertical.advance face.data glyph).toInt32

end Face

end Font.OpenType
