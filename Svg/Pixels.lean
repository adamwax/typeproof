import Pdf.Draw

/-!
# Pixels

Filters go by the points of a picture, so they work on pixels. Everything else in a drawing is lines and areas.
-/

namespace Svg

/-! ## Rows of numbers -/

private theorem toNat_lt_size {size : Nat} {index : USize} (h : index < size.toUSize) : index.toNat < size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)

/-- The number at a place. Beyond the end, there are only zeros. -/
@[inline] def numberAt (data : FloatArray) (index : USize) : Float :=
  if h : index < data.usize then data.uget index (toNat_lt_size h) else 0

@[inline] def putNumber (data : FloatArray) (index : USize) (value : Float) : FloatArray :=
  if h : index < data.usize then data.uset index value (toNat_lt_size h) else data

/-- The byte at a place. Beyond the end, there are only zeros. -/
@[inline] def byteIn (data : ByteArray) (index : USize) : UInt8 :=
  if h : index < data.usize then data.uget index (toNat_lt_size h) else 0

/-- Goes through the numbers below a count. -/
@[inline] def times {α : Type} (count : Nat) (start : α) (step : α → USize → α) : α :=
  go count 0 start
where
  @[specialize] go : Nat → USize → α → α
    | 0, _, state => state
    | left + 1, index, state => go left (index + 1) (step state index)

def zeros (count : Nat) : FloatArray := times count (.emptyWithCapacity count) fun data _ => data.push 0

/-! ## Pictures -/

/-- A picture in pixels, rows from the top. -/
structure Pixels where
  width : Nat
  height : Nat
  /-- Whether all of it has the same colour. Then `data` only has how opaque each pixel is. Otherwise, it has four numbers for each:
  red, green and blue, multiplied by how opaque it is, and that. -/
  isFlat : Bool := false
  red : Float := 0
  green : Float := 0
  blue : Float := 0
  data : FloatArray
  /-- How far edges are blurred at the least, in pixels. -/
  softness : Float := 0
deriving Inhabited

namespace Pixels

def count (pixels : Pixels) : Nat := pixels.width * pixels.height

/-- How many numbers each pixel has. -/
def channels (pixels : Pixels) : Nat := if pixels.isFlat then 1 else 4

/-- Reads a pixel, with the colours multiplied by how opaque it is. -/
@[inline] def read {α : Type} (pixels : Pixels) (index : USize) (use : (red green blue alpha : Float) → α) : α :=
  if pixels.isFlat then
    let alpha := numberAt pixels.data index
    use (pixels.red * alpha) (pixels.green * alpha) (pixels.blue * alpha) alpha
  else
    let place := 4 * index
    use (numberAt pixels.data place) (numberAt pixels.data (place + 1)) (numberAt pixels.data (place + 2))
      (numberAt pixels.data (place + 3))

/-- Reads a pixel with its colours as they are. What is less opaque than one can see is clear, as in programs that have 8 bits for
that. The edge of a blur would have colours far away from everything else. -/
@[inline] def readWhole {α : Type} (pixels : Pixels) (index : USize) (use : (red green blue alpha : Float) → α) : α :=
  pixels.read index fun red green blue alpha =>
    if alpha > 0.002 then use (red / alpha) (green / alpha) (blue / alpha) alpha else use 0 0 0 0

/-- How opaque a pixel is. -/
@[inline] def alphaAt (pixels : Pixels) (index : USize) : Float :=
  if pixels.isFlat then numberAt pixels.data index else numberAt pixels.data (4 * index + 3)

/-- The same everywhere. -/
def filled (width height : Nat) (color : Pdf.Color) : Pixels where
  width
  height
  isFlat := true
  red := color.red
  green := color.green
  blue := color.blue
  data := times (width * height) (.emptyWithCapacity (width * height)) fun data _ => data.push color.alpha
  softness := 1 / 0

/-- Makes the opacity of each pixel anew, and keeps the colour that all of them have. -/
@[inline] def withAlpha (pixels : Pixels) (alpha : USize → Float) : Pixels :=
  { pixels with
    isFlat := true
    data := times pixels.count (.emptyWithCapacity pixels.count) fun data index => data.push (alpha index) }

/-- Makes each pixel anew. `pixel` hands on its colours, multiplied by how opaque it is, and that. -/
@[inline] def make (width height : Nat) (softness : Float)
    (pixel : USize → ((red green blue alpha : Float) → FloatArray) → FloatArray) : Pixels where
  width
  height
  data := times (width * height) (.emptyWithCapacity (4 * width * height)) fun data index =>
    pixel index fun red green blue alpha => (((data.push red).push green).push blue).push alpha
  softness

/-- Only how opaque the pixels are, in black. -/
def shade (pixels : Pixels) : Pixels := { pixels.withAlpha pixels.alphaAt with red := 0, green := 0, blue := 0 }

/-- Lays a picture over another one of the same size. -/
def over (top bottom : Pixels) : Pixels :=
  .make top.width top.height (min top.softness bottom.softness) fun index put =>
    top.read index fun red green blue alpha => bottom.read index fun red' green' blue' alpha' =>
      let rest := 1 - alpha
      put (red + red' * rest) (green + green' * rest) (blue + blue' * rest) (alpha + alpha' * rest)

/-- A part of a picture. Beyond its edges, everything is clear. -/
def cropped (pixels : Pixels) (left top width height : Nat) : Pixels :=
  let size := pixels.channels
  let data := times height (.emptyWithCapacity (size * width * height)) fun data row =>
    times width data fun data column =>
      let isIn := top + row.toNat < pixels.height && left + column.toNat < pixels.width
      let start := ((top.toUSize + row) * pixels.width.toUSize + left.toUSize + column) * size.toUSize
      times size data fun data channel => data.push (if isIn then numberAt pixels.data (start + channel) else 0)
  { pixels with width, height, data }

/-- Puts the mean of so many pixels in the place of each group of them. -/
def shrunk (pixels : Pixels) (across down : Nat) : Pixels :=
  if across ≤ 1 && down ≤ 1 then pixels else
  let size := pixels.channels
  let (width, height) := ((pixels.width + across - 1) / across, (pixels.height + down - 1) / down)
  let data := times height (.emptyWithCapacity (size * width * height)) fun data row => times width data fun data column =>
    let (rows, columns) := (min down (pixels.height - row.toNat * down), min across (pixels.width - column.toNat * across))
    let start := (row * down.toUSize * pixels.width.toUSize + column * across.toUSize) * size.toUSize
    times size data fun data channel =>
      let sum := times rows 0.0 fun sum row => times columns sum fun sum column =>
        sum + numberAt pixels.data (start + (row * pixels.width.toUSize + column) * size.toUSize + channel)
      data.push (sum / (rows * columns).toFloat)
  { pixels with width, height, data, softness := pixels.softness / (max across down).toFloat }

/-- The part of a picture outside of which no pixel is more opaque than `least`: where it starts and ends, across and down. -/
def seen (pixels : Pixels) (least : Float) : (Nat × Nat) × (Nat × Nat) :=
  let isSeen (index : USize) : Bool := pixels.alphaAt index > least
  let row? (row : Nat) : Bool := (List.range pixels.width).any fun column => isSeen (row * pixels.width + column).toUSize
  let column? (first last : Nat) (column : Nat) : Bool :=
    (List.range' first (last - first)).any fun row => isSeen (row * pixels.width + column).toUSize
  let top := ((List.range pixels.height).find? row?).getD pixels.height
  let bottom := ((List.range pixels.height).find? fun row => row? (pixels.height - 1 - row)).elim top (pixels.height - ·)
  let { width, .. } := pixels
  let left := ((List.range width).find? (column? top bottom)).getD width
  let right := ((List.range width).find? fun column => column? top bottom (width - 1 - column)).elim left (width - ·)
  ((left, right), (top, bottom))

end Pixels

end Svg
