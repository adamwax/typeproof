import Pdf.Bytes
import Pdf.Shading

/-! Shadings that no gradient can stand for: colours that are a function of the place, and meshes of triangles or of curved
patches. They are painted into pictures. -/

namespace Pdf

/-- A corner of a triangle. Its colour is in sRGB, or is the one number that a function makes a colour of. -/
structure Corner where
  x : Float
  y : Float
  red : Float
  green : Float
  blue : Float
deriving Inhabited

/-- A picture that a mesh is painted into. -/
structure Painting where
  width : Nat
  height : Nat
  pixels : ByteArray
  /-- What the function of the mesh gives at 1024 places, three bytes each. -/
  table : Option ByteArray
  /-- How many more pixels may be painted. -/
  budget : Nat := 2 ^ 26

namespace Painting

/-- Paints `count` pixels next to each other, the colour changing by the same step from one to the next. -/
def paintRow (table : Option ByteArray) (position : Nat) (red green blue redStep greenStep blueStep : Float)
    (pixels : ByteArray) : (count : Nat) → ByteArray
  | 0 => pixels
  | count + 1 =>
    let pixels := match table with
      | some table =>
        let entry := 3 * (max 0 (min 1023 (red * 1023 + 0.5))).toUInt64.toNat
        pixels.set! position (table.get! entry) |>.set! (position + 1) (table.get! (entry + 1))
          |>.set! (position + 2) (table.get! (entry + 2))
      | none =>
        pixels.set! position (red * 255 + 0.5).toUInt8 |>.set! (position + 1) (green * 255 + 0.5).toUInt8
          |>.set! (position + 2) (blue * 255 + 0.5).toUInt8
    paintRow table (position + 4) (red + redStep) (green + greenStep) (blue + blueStep) redStep greenStep blueStep
      (pixels.set! (position + 3) 255) count

/-- Paints the pixels whose centres are in a triangle. Triangles with a side in common leave no gap between them. -/
def triangle (p q r : Corner) (painting : Painting) : Painting := Id.run do
  let { width, height, table, .. } := painting
  let area := (q.x - p.x) * (r.y - p.y) - (r.x - p.x) * (q.y - p.y)
  let cost := 1 + min (width * height) area.abs.toUInt64.toNat
  if area == 0 || !area.isFinite || cost > painting.budget then return painting
  let order (a b : Corner) : Corner × Corner := if a.y < b.y || (a.y == b.y && a.x ≤ b.x) then (a, b) else (b, a)
  let (top, middle) := order p q
  let (middle, bottom) := order middle r
  let (top, middle) := order top middle
  let slope (part : Corner → Float) : Float × Float :=
    let first := part q - part p
    let second := part r - part p
    ((first * (r.y - p.y) - second * (q.y - p.y)) / area, (second * (q.x - p.x) - first * (r.x - p.x)) / area)
  let (redAcross, redDown) := slope (·.red)
  let (greenAcross, greenDown) := slope (·.green)
  let (blueAcross, blueDown) := slope (·.blue)
  let firstAfter (edge : Float) (most : Nat) : Nat := min most (max 0 (edge - 0.5).ceil).toUInt64.toNat
  let mut pixels := painting.pixels
  let painting := { painting with pixels := .empty, budget := painting.budget - cost }
  for row in [firstAfter top.y height:firstAfter bottom.y height] do
    let y := row.toFloat + 0.5
    let cross (a b : Corner) : Float := a.x + (y - a.y) * (b.x - a.x) / (b.y - a.y)
    let long := cross top bottom
    let short := if y < middle.y then cross top middle else cross middle bottom
    let start := firstAfter (min long short) width
    let stop := firstAfter (max long short) width
    let dx := start.toFloat + 0.5 - p.x
    let dy := y - p.y
    pixels := paintRow table (4 * (row * width + start)) (p.red + redAcross * dx + redDown * dy)
      (p.green + greenAcross * dx + greenDown * dy) (p.blue + blueAcross * dx + blueDown * dy) redAcross greenAcross blueAcross
      pixels (stop - start)
  return { painting with pixels }

end Painting

/-- How the numbers of a mesh are packed, and what they stand for. -/
structure Packing where
  data : ByteArray
  flagBits : Nat
  placeBits : Nat
  colorBits : Nat
  /-- How many numbers make a colour. -/
  parts : Nat
  /-- The least and greatest of each number, those of the two coordinates first. -/
  decode : Array Float
  /-- Maps the space of the mesh to the page. -/
  toPage : Matrix
  /-- What makes a colour of its numbers, unless a function does. -/
  space : Option ColorSpace

namespace Packing

/-- The number in `bits` bits from bit `position` on, highest first. -/
def number (packing : Packing) (position bits : Nat) : Nat :=
  let first := position / 8
  let last := (position + bits + 7) / 8
  let value := (last - first).fold (init := 0) fun index _ value =>
    value * 256 + (Syntax.byteAt packing.data (first + index)).toNat
  value / 2 ^ (8 * last - position - bits) % 2 ^ bits

def scaled (packing : Packing) (position bits index : Nat) : Float :=
  let low := packing.decode.getD (2 * index) 0
  let part := (packing.number position bits).toFloat / (2 ^ bits - 1 : Nat).toFloat
  low + part * (packing.decode.getD (2 * index + 1) 1 - low)

def placeSize (packing : Packing) : Nat := 2 * packing.placeBits
def colorSize (packing : Packing) : Nat := packing.parts * packing.colorBits

/-- A point of the mesh. -/
def place (packing : Packing) (position : Nat) : Float × Float :=
  let x := packing.scaled position packing.placeBits 0
  let y := packing.scaled (position + packing.placeBits) packing.placeBits 1
  (packing.toPage.applyX x y, packing.toPage.applyY x y)

/-- The corner that has the colour at `position`. -/
def corner (packing : Packing) (position : Nat) (x y : Float) : Corner :=
  let { colorBits, parts, .. } := packing
  match packing.space with
  | none => { x, y, red := (packing.number position colorBits).toFloat / (2 ^ colorBits - 1 : Nat).toFloat, green := 0, blue := 0 }
  | some space =>
    let { red, green, blue, .. } := space.toColor (.ofFn (n := parts) fun part =>
      packing.scaled (position + part * colorBits) colorBits (part + 2))
    { x, y, red, green, blue }

/-- The corners of triangles, each with the flag before it. Every one starts on a whole byte. -/
def corners (packing : Packing) : Array (Nat × Corner) :=
  let size := (packing.flagBits + packing.placeSize + packing.colorSize + 7) / 8
  .ofFn (n := packing.data.size / size) fun index =>
    let start := 8 * size * index
    let (x, y) := packing.place (start + packing.flagBits)
    (packing.number start packing.flagBits, packing.corner (start + packing.flagBits + packing.placeSize) x y)

end Packing

/-- Triangles whose corners come one after another. A flag says which side of the last triangle a corner joins, if any. -/
def Painting.freeTriangles (corners : Array (Nat × Corner)) (painting : Painting) : Painting :=
  let (painting, _) := corners.foldl (init := (painting, #[])) fun (painting, last) (flag, corner) =>
    let next := match last, flag % 4 with
      | #[_, b, c], 1 => #[b, c, corner]
      | #[a, _, c], 2 => #[a, c, corner]
      | #[_, _, _], _ => #[corner]
      | last, _ => last.push corner
    match next with
    | #[a, b, c] => (painting.triangle a b c, next)
    | _ => (painting, next)
  painting

/-- Triangles between rows of corners. -/
def Painting.lattice (corners : Array Corner) (perRow : Nat) (painting : Painting) : Painting := Id.run do
  let mut painting := painting
  for row in [1:corners.size / perRow] do
    for column in [1:perRow] do
      let at_ (row column : Nat) : Corner := corners.getD (row * perRow + column) default
      let b := at_ (row - 1) column
      let c := at_ row (column - 1)
      painting := painting.triangle (at_ (row - 1) (column - 1)) b c |>.triangle b c (at_ row column)
  return painting

/-- A curved patch: the 16 points that shape it, in rows of four, and the colours of its corners in the order that PDF
gives them, which is once around. -/
structure Patch where
  xs : FloatArray
  ys : FloatArray
  corners : Array Corner
deriving Inhabited

namespace Patch

/-- Where the points of a patch are in its rows, in the order that PDF gives them: around the edge, then those inside. -/
def order : Array Nat := #[0, 1, 2, 3, 7, 11, 15, 14, 13, 12, 8, 4, 5, 6, 10, 9]

/-- Puts the points inside a patch where its edge alone would have them. -/
def fillIn (points : FloatArray) : FloatArray :=
  [(0, 0), (0, 3), (3, 0), (3, 3)].foldl (init := points) fun out (row, column) =>
    let point (row column : Nat) : Float := points.get! (4 * row + column)
    let nextRow := if row == 0 then 1 else 2
    let nextColumn := if column == 0 then 1 else 2
    out.set! (4 * nextRow + nextColumn) <| (6 * (point row nextColumn + point nextRow column) - 4 * point row column
      - 2 * (point row (3 - column) + point (3 - row) column) + 3 * (point (3 - row) nextColumn + point nextRow (3 - column))
      - point (3 - row) (3 - column)) / 9

/-- How much each of four points counts at `t` on a cubic curve. -/
def weights (t : Float) : Float × Float × Float × Float :=
  let s := 1 - t
  (s * s * s, 3 * s * s * t, 3 * s * t * t, t * t * t)

/-- Corners all over a patch, in `count + 1` rows of as many. Where a patch folds over itself, PDF wants the later rows on
top, each of which goes from the side of the first point to that of the tenth. -/
def grid (patch : Patch) (count : Nat) : Array Corner := Id.run do
  let { xs, ys, corners } := patch
  let mut found := .emptyWithCapacity ((count + 1) * (count + 1))
  for row in [0:count + 1] do
    let v := row.toFloat / count.toFloat
    let (a, b, c, d) := weights v
    let across (points : FloatArray) (start : Nat) : Float :=
      a * points.get! start + b * points.get! (start + 1) + c * points.get! (start + 2) + d * points.get! (start + 3)
    let rowXs := FloatArray.mk (.ofFn (n := 4) fun index => across xs (4 * index))
    let rowYs := FloatArray.mk (.ofFn (n := 4) fun index => across ys (4 * index))
    for column in [0:count + 1] do
      let u := column.toFloat / count.toFloat
      let (a, b, c, d) := weights u
      let along (points : FloatArray) : Float := a * points.get! 0 + b * points.get! 1 + c * points.get! 2 + d * points.get! 3
      let blend (t first last : Float) : Float := first + t * (last - first)
      let mix (part : Corner → Float) : Float :=
        blend u (blend v (part corners[0]!) (part corners[1]!)) (blend v (part corners[3]!) (part corners[2]!))
      found := found.push { x := along rowXs, y := along rowYs, red := mix (·.red), green := mix (·.green), blue := mix (·.blue) }
  return found

/-- How many rows of corners make a patch look smooth, going by its size in pixels. -/
def fineness (patch : Patch) : Nat :=
  let extent (points : FloatArray) : Float := (points.foldl max (-1e9)) - (points.foldl min 1e9)
  max 3 (min 24 (max (extent patch.xs) (extent patch.ys) / 12)).toUInt64.toNat

end Patch

/-- Patches whose points and colours come one after another. A flag says which side of the last patch the next one joins, if
any. Patches of 16 points say where the four inside are. -/
def Packing.patches (packing : Packing) (hasInside : Bool) : Array Patch := Id.run do
  let mut found := #[]
  let mut last : Patch := { xs := ⟨.replicate 16 0⟩, ys := ⟨.replicate 16 0⟩, corners := .replicate 4 default }
  let mut position := 0
  for _ in [0:packing.data.size] do
    let flag := packing.number position packing.flagBits % 4
    let known := if flag == 0 then 0 else 4
    let points := (if hasInside then 16 else 12) - known
    let colors := 4 - known / 2
    let start := position + packing.flagBits
    let stop := start + points * packing.placeSize + colors * packing.colorSize
    if stop > packing.data.size * 8 then break
    let mut patch := last
    for index in [0:known] do
      let old := Patch.order[(3 * flag + index) % 12]!
      patch := { patch with xs := patch.xs.set! index (last.xs.get! old), ys := patch.ys.set! index (last.ys.get! old) }
    for index in [0:points] do
      let (x, y) := packing.place (start + index * packing.placeSize)
      let target := Patch.order[known + index]!
      patch := { patch with xs := patch.xs.set! target x, ys := patch.ys.set! target y }
    if !hasInside then patch := { patch with xs := Patch.fillIn patch.xs, ys := Patch.fillIn patch.ys }
    let kept := (Array.range (known / 2)).map fun index => last.corners[(flag + index) % 4]!
    let fresh := (Array.range colors).map fun index =>
      packing.corner (start + points * packing.placeSize + index * packing.colorSize) 0 0
    patch := { patch with corners := kept ++ fresh }
    found := found.push patch
    last := patch
    position := (stop + 7) / 8 * 8
  return found

/-- What a mesh consists of. -/
inductive Pieces where
  | triangles (corners : Array (Nat × Corner))
  | rows (corners : Array Corner) (perRow : Nat)
  | patches (patches : Array Patch)

namespace Pieces

/-- The smallest rectangle around all points. -/
def bounds (pieces : Pieces) : Rectangle :=
  let add (box : Rectangle) (x y : Float) : Rectangle :=
    { left := min box.left x, low := min box.low y, right := max box.right x, high := max box.high y }
  let nothing : Rectangle := { left := 1e9, low := 1e9, right := -1e9, high := -1e9 }
  match pieces with
  | .triangles corners => corners.foldl (init := nothing) fun box (_, { x, y, .. }) => add box x y
  | .rows corners _ => corners.foldl (init := nothing) fun box { x, y, .. } => add box x y
  | .patches found => found.foldl (init := nothing) fun box { xs, ys, .. } =>
    Nat.fold 16 (init := box) fun index _ box => add box (xs.get! index) (ys.get! index)

/-- Paints the pieces, moved so that `left` and `low` are at the corner of the picture and there are `scale` pixels to a point. -/
def paint (pieces : Pieces) (left low scale : Float) (painting : Painting) : Painting :=
  let move (corner : Corner) : Corner := { corner with x := (corner.x - left) * scale, y := (corner.y - low) * scale }
  match pieces with
  | .triangles corners => painting.freeTriangles (corners.map fun (flag, corner) => (flag, move corner))
  | .rows corners perRow => painting.lattice (corners.map move) perRow
  | .patches found => found.foldl (init := painting) fun painting patch =>
    let patch := { patch with
      xs := ⟨patch.xs.data.map fun x => (x - left) * scale⟩, ys := ⟨patch.ys.data.map fun y => (y - low) * scale⟩ }
    painting.lattice (patch.grid patch.fineness) (patch.fineness + 1)

end Pieces

namespace Shading

/-- Paints a mesh into a picture of the part of the page that is wanted, at four pixels to the point if that is not too many. -/
def mesh? (file : File) (dict : Dict) (data : ByteArray) (space : ColorSpace) (function : Option Function) (place : Matrix)
    (region : Rectangle) : Option (Image × Matrix) := do
  let number (key : String) (most : Nat) : Option Nat := (file.get dict key).toNat?.filter fun value => 0 < value && value ≤ most
  let kind := (file.get dict "ShadingType").toNat?.getD 0
  let flagBits ← if kind == 5 then some 0 else number "BitsPerFlag" 8
  let placeBits ← number "BitsPerCoordinate" 32
  let colorBits ← number "BitsPerComponent" 16
  let packing : Packing := {
    data, flagBits, placeBits, colorBits, decode := file.getFloats dict "Decode"
    parts := if function.isSome then 1 else max 1 space.components
    space := if function.isSome then none else some space, toPage := place }
  let pieces : Pieces ← match kind with
    | 4 => some (.triangles packing.corners)
    | 5 => (number "VerticesPerRow" data.size).map (.rows (packing.corners.map (·.2)))
    | 6 => some (.patches (packing.patches false))
    | 7 => some (.patches (packing.patches true))
    | _ => none
  let region := region.intersect pieces.bounds
  let area := region.width * region.height
  if !(region.width > 0 && region.height > 0 && area.isFinite) then none
  let scale := min 4 (2097152 / area).sqrt
  let size (length : Float) : Nat := max 1 (min 65536 (length * scale).ceil).toUInt64.toNat
  let width := size region.width
  let height := size region.height
  let table := function.map fun function => Nat.fold 1024 (init := ByteArray.emptyWithCapacity 3072) fun index _ out =>
    let low := packing.decode.getD 4 0
    let input := low + index.toFloat / 1023 * (packing.decode.getD 5 1 - low)
    let { red, green, blue, .. } := space.toColor (function.eval #[input])
    let byte (part : Float) : UInt8 := (part * 255 + 0.5).toUInt8
    out.push (byte red) |>.push (byte green) |>.push (byte blue)
  let { pixels, .. } := pieces.paint region.left region.low scale { width, height, table, pixels := zeros (4 * width * height) }
  return ({ width, height, data := .rgba pixels, name := hash pixels },
    Matrix.scale (width.toFloat / scale) (height.toFloat / scale) * Matrix.translate region.left region.low)

/-- Paints a function of the place into a picture of its whole domain. -/
def field? (file : File) (dict : Dict) (space : ColorSpace) (function : Function) (place : Matrix) : Option (Image × Matrix) := do
  let domain := match file.getFloats dict "Domain" with
    | #[left, right, low, high] => #[left, right, low, high]
    | _ => #[0, 1, 0, 1]
  let across := domain[1]! - domain[0]!
  let up := domain[3]! - domain[2]!
  let place := ({ a := across, d := up, e := domain[0]!, f := domain[2]! } : Matrix)
    * (Matrix.ofFloats? (file.getFloats dict "Matrix")).getD {} * place
  let most := (min 65536 (2 ^ 26 / max 1 function.cost)).toFloat.sqrt
  let size (x y : Float) : Nat := max 2 (min most (3 * (x * x + y * y).sqrt).ceil).toUInt64.toNat
  let width := size place.a place.b
  let height := size place.c place.d
  let xs : FloatArray := width.fold (init := .emptyWithCapacity width) fun column _ xs =>
    xs.push (domain[0]! + (column.toFloat + 0.5) / width.toFloat * across)
  let pixels := height.fold (init := ByteArray.emptyWithCapacity (4 * width * height)) fun row _ out =>
    let y := domain[2]! + (row.toFloat + 0.5) / height.toFloat * up
    let outputs := function.evalMany #[xs, Calculator.constant width y]
    width.fold (init := out) fun column _ out =>
      let { red, green, blue, .. } := space.toColor (outputs.map (·.get! column))
      let byte (part : Float) : UInt8 := (part * 255 + 0.5).toUInt8
      out.push (byte red) |>.push (byte green) |>.push (byte blue) |>.push 255
  return ({ width, height, data := .rgba pixels, name := hash pixels }, place)

/-- Paints a shading that is no gradient, and says where the picture goes. `region` is the part of the page that matters. -/
def picture? (file : File) (named : Dict) (shading : Object) (place : Matrix) (region : Rectangle) : Option (Image × Matrix) := do
  let dict := shading.toDict
  let space ← ColorSpace.read file named (dict.get "ColorSpace") 8
  let function := if dict.contains "Function" then Function.read file (dict.get "Function") 8 else none
  if (file.get dict "ShadingType").toNat? == some 1 then field? file dict space (← function) place
  else mesh? file dict (file.streamData shading) space function place region

end Shading

end Pdf
