import Pdf.Cff

/-! Outlines from TrueType fonts, which PDF embeds as `FontFile2`. -/

namespace Pdf

open Syntax (byteAt)

structure TrueType where
  data : ByteArray
  /-- Where each table is, by its four-letter tag. -/
  tables : Array (String × Nat × Nat)
  unitsPerEm : Nat
  glyphs : Spans
  /-- The compact font inside, for OpenType files that hold their outlines that way. -/
  compact : Option Cff
deriving Inhabited

namespace TrueType

def table? (font : TrueType) (tag : String) : Option (Nat × Nat) :=
  (font.tables.find? (·.1 == tag)).map (·.2)

/-- Whether a file is a font of tables, as TrueType and OpenType fonts are. -/
def isFont (data : ByteArray) : Bool :=
  word32 data 0 == 0x00010000 || ["true", "OTTO", "ttcf"].any (Syntax.startsWith data 0)

/-- Reads where a font has its tables, but none of its glyphs. -/
def tablesOf (data : ByteArray) : TrueType :=
  let start := if Syntax.startsWith data 0 "ttcf" then word32 data 12 else 0
  let tables := Array.ofFn (n := word16 data (start + 4)) fun i =>
    let record := start + 12 + 16 * i
    let offset := word32 data (record + 8)
    (Syntax.latin1 (data.extract record (record + 4)), offset, min data.size (offset + word32 data (record + 12)))
  let font : TrueType := { data, tables, unitsPerEm := 1000, glyphs := #[], compact := none }
  match font.table? "head" with
  | some (head, _) => { font with unitsPerEm := max 1 (word16 data (head + 18)) }
  | none => font

def ofBytes (data : ByteArray) : Except String TrueType := do
  let font := tablesOf data
  if let some (start, stop) := font.table? "CFF " then
    return { font with compact := some (← Cff.ofBytes (data.extract start stop)) }
  let some (glyf, _) := font.table? "glyf" | throw "a TrueType font without outlines"
  let some (loca, locaEnd) := font.table? "loca" | throw "a TrueType font without a glyph index"
  let isLong := (font.table? "head").any fun (head, _) => word16 data (head + 50) != 0
  let offset (glyph : Nat) : Nat :=
    glyf + if isLong then word32 data (loca + 4 * glyph) else 2 * word16 data (loca + 2 * glyph)
  let count := (locaEnd - loca) / (if isLong then 4 else 2) - 1
  return { font with glyphs := .ofFn (n := count) fun glyph => (offset glyph, min data.size (offset (glyph + 1))) }

structure Point where
  x : Float
  y : Float
  onCurve : Bool
deriving Inhabited

/-- Draws a closed contour of quadratic curves. Two control points in a row have a point of the curve
halfway between them. -/
def contour (points : Array Point) (path : Path) : Path := Id.run do
  if points.size < 2 then return path
  let middle (p q : Point) : Point := { x := (p.x + q.x) / 2, y := (p.y + q.y) / 2, onCurve := true }
  let first := points[0]!
  let last := points[points.size - 1]!
  let start := if first.onCurve then first else if last.onCurve then last else middle first last
  let mut path := path.push (.move start.x start.y)
  let mut current := start
  let mut control : Option Point := none
  let curveTo (path : Path) (from_ control to : Point) : Path :=
    path.push (.curve (from_.x + 2 / 3 * (control.x - from_.x)) (from_.y + 2 / 3 * (control.y - from_.y))
      (to.x + 2 / 3 * (control.x - to.x)) (to.y + 2 / 3 * (control.y - to.y)) to.x to.y)
  let rest := if first.onCurve then points.extract 1 points.size else points
  for point in rest do
    match control, point.onCurve with
    | none, true =>
      path := path.push (.line point.x point.y)
      current := point
    | none, false => control := some point
    | some bend, true =>
      path := curveTo path current bend point
      current := point
      control := none
    | some bend, false =>
      let between := middle bend point
      path := curveTo path current bend between
      current := between
      control := some point
  if let some bend := control then path := curveTo path current bend start
  return path.push .close

/-- Reads `count` flags of a simple glyph. A flag may ask to be repeated. -/
def flags (data : ByteArray) (position : Nat) (flag : UInt8) (repeats : Nat) (found : ByteArray) :
    (count : Nat) → ByteArray × Nat
  | 0 => (found, position)
  | count + 1 =>
    if repeats > 0 then flags data position flag (repeats - 1) (found.push flag) count
    else
      let flag := byteAt data position
      if flag &&& 8 != 0 then
        flags data (position + 2) flag (byteAt data (position + 1)).toNat (found.push flag) count
      else flags data (position + 1) flag 0 (found.push flag) count

/-- Reads the steps between coordinates along one axis. `short` and `same` are the flag bits for it. -/
def coordinates (data : ByteArray) (position : Nat) (flags : ByteArray) (short same : UInt8) :
    Array Float × Nat := Id.run do
  let mut position := position
  let mut value : Int := 0
  let mut found := #[]
  for flag in flags do
    if flag &&& short != 0 then
      let step : Int := (byteAt data position).toNat
      value := if flag &&& same != 0 then value + step else value - step
      position := position + 1
    else if flag &&& same == 0 then
      value := value + signed16 data position
      position := position + 2
    found := found.push (.ofInt value)
  return (found, position)

def simple (data : ByteArray) (start contours : Nat) : Path := Id.run do
  let ends := Array.ofFn (n := contours) fun i => word16 data (start + 10 + 2 * i) + 1
  let count := ends.back?.getD 0
  let instructions := start + 10 + 2 * contours
  let (flags, next) := flags data (instructions + 2 + word16 data instructions) 0 0 .empty count
  let (xs, next) := coordinates data next flags 2 16
  let (ys, _) := coordinates data next flags 4 32
  let points := Array.ofFn (n := count) fun i =>
    { x := xs.getD i 0, y := ys.getD i 0, onCurve := byteAt flags i &&& 1 != 0 : Point }
  let mut path := #[]
  let mut first := 0
  for last in ends do
    if first < last then
      path := contour (points.extract first last) path
      first := last
  return path

/-- The outline of a glyph in font units. The state is how many more glyphs it may be put together from. -/
partial def rawOutline (font : TrueType) (glyph : Nat) : StateM Nat Path := do
  let some (start, stop) := font.glyphs[glyph]? | return #[]
  if stop ≤ start + 10 || (← get) == 0 then return #[]
  modify (· - 1)
  let data := font.data
  let contours := signed16 data start
  if contours ≥ 0 then return simple data start contours.toNat
  let mut path := #[]
  let mut position := start + 10
  let mut more := true
  while more && position + 4 ≤ stop do
    let flags := word16 data position
    let has (bit : Nat) := flags &&& bit != 0
    let part := word16 data (position + 2)
    let wide := has 1
    let (first, second) : Int × Int :=
      if wide then (signed16 data (position + 4), signed16 data (position + 6))
      else
        let small (byte : UInt8) : Int := if byte < 128 then byte.toNat else (byte.toNat : Int) - 256
        (small (byteAt data (position + 4)), small (byteAt data (position + 5)))
    let fraction (at_ : Nat) : Float := .ofInt (signed16 data at_) / 16384
    position := position + (if wide then 8 else 6)
    let mut place : Matrix := if has 2 then .translate (.ofInt first) (.ofInt second) else {}
    if has 8 then
      place := { place with a := fraction position, d := fraction position }
      position := position + 2
    else if has 64 then
      place := { place with a := fraction position, d := fraction (position + 2) }
      position := position + 4
    else if has 128 then
      place := { place with
        a := fraction position, b := fraction (position + 2), c := fraction (position + 4)
        d := fraction (position + 6) }
      position := position + 8
    path := path ++ (← rawOutline font part).transform place
    more := has 32
  return path

/-- How many glyphs one glyph may be put together from, those inside its parts included. -/
def mostParts : Nat := 100

/-- The outline of a glyph, in a space where the font size is 1. -/
def outline (font : TrueType) (glyph : Nat) : Path :=
  match font.compact with
  | some compact => (compact.outline glyph).transform (compact.matrix glyph)
  | none =>
    let scale := 1 / font.unitsPerEm.toFloat
    ((font.rawOutline glyph).run mostParts).1.transform (.scale scale scale)

/-- The advance width of a glyph, as a fraction of the font size. -/
def advance (font : TrueType) (glyph : Nat) : Float :=
  match font.table? "hhea", font.table? "hmtx" with
  | some (hhea, _), some (hmtx, _) =>
    let count := word16 font.data (hhea + 34)
    (word16 font.data (hmtx + 4 * min glyph (count - 1))).toFloat / font.unitsPerEm.toFloat
  | _, _ => 0

/-- The box around all glyphs, as fractions of the font size. -/
def boundingBox (font : TrueType) : Vector Float 4 :=
  let head := ((font.table? "head").map (·.1)).getD font.data.size
  .ofFn fun edge => .ofInt (signed16 font.data (head + 36 + 2 * edge.val)) / font.unitsPerEm.toFloat

/-- Finds the character map for a platform and encoding. -/
def characterMap? (font : TrueType) (platform encoding : Nat) : Option Nat := do
  let (cmap, _) ← font.table? "cmap"
  let record ← (List.range (word16 font.data (cmap + 2))).find? fun i =>
    word16 font.data (cmap + 4 + 8 * i) == platform && word16 font.data (cmap + 6 + 8 * i) == encoding
  return cmap + word32 font.data (cmap + 8 + 8 * record)

/-- Looks a character up in the character map at `position`, giving 0 if it has no glyph. -/
def lookup (font : TrueType) (position character : Nat) : Nat :=
  let data := font.data
  match word16 data position with
  | 0 => if character < 256 then (byteAt data (position + 6 + character)).toNat else 0
  | 4 =>
    let segments := word16 data (position + 6) / 2
    let ends := position + 14
    let starts := ends + 2 * segments + 2
    let deltas := starts + 2 * segments
    let offsets := deltas + 2 * segments
    match (List.range segments).find? fun i => character ≤ word16 data (ends + 2 * i) with
    | some i =>
      let first := word16 data (starts + 2 * i)
      let delta := word16 data (deltas + 2 * i)
      let offset := word16 data (offsets + 2 * i)
      if character < first then 0
      else if offset == 0 then (character + delta) % 65536
      else
        let glyph := word16 data (offsets + 2 * i + offset + 2 * (character - first))
        if glyph == 0 then 0 else (glyph + delta) % 65536
    | none => 0
  | 6 =>
    let first := word16 data (position + 6)
    if first ≤ character && character < first + word16 data (position + 8) then
      word16 data (position + 10 + 2 * (character - first))
    else 0
  | 12 => Id.run do
    for i in [0:min (word32 data (position + 12)) (data.size / 12)] do
      let group := position + 16 + 12 * i
      if character ≤ word32 data (group + 4) then
        return if character < word32 data group then 0 else word32 data (group + 8) + character - word32 data group
    return 0
  | _ => 0

/-- The glyphs' names, if the font lists them. -/
def names (font : TrueType) : Array String := Id.run do
  let some (post, stop) := font.table? "post" | return #[]
  let data := font.data
  if word32 data post == 0x00010000 then return Encoding.macGlyphs
  if word32 data post != 0x00020000 then return #[]
  let count := word16 data (post + 32)
  let mut own := #[]
  let mut position := post + 34 + 2 * count
  while position < stop do
    let length := (byteAt data position).toNat
    own := own.push (Syntax.latin1 (data.extract (position + 1) (position + 1 + length)))
    position := position + 1 + length
  return .ofFn (n := count) fun glyph =>
    let index := word16 data (post + 34 + 2 * glyph)
    if index < 258 then Encoding.macGlyphs.getD index "" else own.getD (index - 258) ""

end TrueType

end Pdf
