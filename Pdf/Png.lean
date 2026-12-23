import Pdf.Bytes
import Pdf.Deflate
import Pdf.Predict

/-! PNG images. PDF has no filter for the format, but it can hold the compressed rows of a plain image
as they are. Images that are interlaced or partly clear have to be unpacked. -/

namespace Pdf

open Syntax (byteAt)

inductive Png.Colors where
  | gray
  | rgb
  | palette (entries : ByteArray)
deriving Inhabited

structure Png where
  width : Nat
  height : Nat
  /-- Bits in each sample. -/
  depth : Nat
  colors : Png.Colors
  /-- Whether every pixel ends with a sample saying how opaque it is. -/
  hasOpacity : Bool
  isInterlaced : Bool
  /-- An opacity for each entry of the palette, or else the one colour that is clear. -/
  clear : Option ByteArray
  /-- Pixels per metre, across and down, or 0 where the file does not say. -/
  density : Nat × Nat
  /-- The filtered rows, as a zlib stream. To measure a picture takes none of them. -/
  rows : Thunk ByteArray
deriving Inhabited

namespace Png

def signature : ByteArray := ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩

/-- The type of each chunk, and where its contents start and stop. -/
def chunks (data : ByteArray) (position : Nat := signature.size) (found : Array (String × Nat × Nat) := #[]) :
    Array (String × Nat × Nat) :=
  let start := position + 8
  let stop := start + word32 data position
  if stop + 4 ≤ data.size then
    chunks data (stop + 4) (found.push (Syntax.latin1 (data.extract (position + 4) start), start, stop))
  else found
termination_by data.size - position

def ofBytes (data : ByteArray) : Except String Png := do
  if data.extract 0 signature.size != signature then throw "not a PNG image"
  let chunks := chunks data
  let chunk? (type : String) : Option ByteArray :=
    (chunks.find? (·.1 == type)).map fun (_, start, stop) => data.extract start stop
  let some header := chunk? "IHDR" | throw "a PNG image without a header"
  if (chunk? "IEND").isNone then throw "a PNG image that ends early"
  let depth := (byteAt header 8).toNat
  if !#[1, 2, 4, 8, 16].contains depth then throw s!"a PNG image with samples of {depth} bits"
  let kind := byteAt header 9
  let colors ← match kind, chunk? "PLTE" with
    | 0, _ | 4, _ => pure Colors.gray
    | 2, _ | 6, _ => pure Colors.rgb
    | 3, some entries => pure (Colors.palette entries)
    | 3, none => throw "a PNG image without its palette"
    | _, _ => throw s!"a PNG image of unknown colour type {kind}"
  let density := match chunk? "pHYs" with
    | some physical => if byteAt physical 8 == 1 then (word32 physical 0, word32 physical 4) else (0, 0)
    | none => (0, 0)
  let width := word32 header 0
  let height := word32 header 4
  if width == 0 || height == 0 then throw "a PNG image without a size"
  let parts := chunks.filter (·.1 == "IDAT")
  let size := parts.foldl (init := 0) fun size (_, start, stop) => size + (stop - start)
  if size == 0 then throw "a PNG image without pixels"
  if width * height * depth / 8 > Flate.bestCompression * size + 2 ^ 20 then throw "a PNG image that lacks most of its rows"
  return {
    width, height, depth, colors, density
    rows := .mk fun _ => parts.foldl (init := .emptyWithCapacity size) fun rows (_, start, stop) =>
      data.copySlice start rows rows.size (stop - start)
    hasOpacity := kind == 4 || kind == 6
    isInterlaced := byteAt header 12 != 0
    clear := chunk? "tRNS" }

def channels (image : Png) : Nat :=
  (match image.colors with | .rgb => 3 | _ => 1) + if image.hasOpacity then 1 else 0

/-- For each pass over the image, its first column and row and the steps between the ones it holds. -/
def passes (image : Png) : List (Nat × Nat × Nat × Nat) :=
  if image.isInterlaced then
    [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
  else [(0, 0, 1, 1)]

/-- What unpacking multiplies samples by, so that grey of a few bits fills its byte. -/
def scale (image : Png) : Nat :=
  match image.colors with
  | .palette _ => 1
  | _ => if image.depth < 8 then 255 / (2 ^ image.depth - 1) else 1

/-- Bytes in a whole pixel once each sample has a byte, or two in an image of 16 bits. -/
def cell (image : Png) : Nat := (image.depth + 7) / 8 * image.channels

/-- Bytes in a row of so many pixels. -/
def rowSize (image : Png) (columns : Nat) : Nat := (columns * image.channels * image.depth + 7) / 8

/-- Undoes the filters on rows, which continue what is below the row `above`. -/
def unfilter (image : Png) (rows : ByteArray) (columns : Nat) (above : ByteArray := .empty) : ByteArray :=
  Pdf.unfilter rows (image.rowSize columns) (max 1 (image.channels * image.depth / 8)) above

/-- Puts the pixels of a pass where they belong. Each sample takes a whole byte there, or two in an image of 16 bits, and is
scaled. -/
def spread (image : Png) (rows : ByteArray) (pass : Nat × Nat × Nat × Nat) (out : ByteArray) : ByteArray := Id.run do
  let (left, top, across, down) := pass
  let bits := image.depth * image.channels
  let columns := (image.width - left + across - 1) / across
  let rowSize := image.rowSize columns
  let mut out := out
  for row in [0:rows.size / rowSize] do
    for column in [0:columns] do
      let source := row * rowSize * 8 + column * bits
      let target := ((top + row * down) * image.width + left + column * across) * image.cell
      if image.depth < 8 then
        let shift := 8 - image.depth - source % 8
        let sample := (byteAt rows (source / 8)).toNat >>> shift % 2 ^ image.depth
        out := out.set! target (sample * image.scale).toUInt8
      else
        out := rows.copySlice (source / 8) out target image.cell
  return out

/-- The samples of the whole image in reading order. -/
def samples (image : Png) : ByteArray := Id.run do
  let data := (Flate.inflateFrom image.rows.get 2).out
  let mut out := zeros (image.width * image.height * image.cell)
  let mut position := 0
  for pass in image.passes do
    let (left, top, across, down) := pass
    let columns := (image.width - left + across - 1) / across
    if columns != 0 then
      let stop := position + (image.height - top + down - 1) / down * (image.rowSize columns + 1)
      out := image.spread (image.unfilter (data.extract position stop) columns) pass out
      position := stop
  return out

/-- Copies `count` bytes from one place to another. -/
def copyBytes (data : ByteArray) (source : USize) (out : ByteArray) (target : USize) : (count : Nat) → ByteArray
  | 0 => out
  | count + 1 => copyBytes data (source + 1) (quickSet out target (quickGet data source)) (target + 1) count

/-- Takes pixels apart into their colours, which are `first` bytes each, and the `second` bytes that come after each. -/
def split (data : ByteArray) (first second : Nat) : ByteArray × ByteArray :=
  let pixels := data.size / (first + second)
  let (firsts, seconds) := (zeros (pixels * first), zeros (pixels * second))
  if first == 3 && second == 1 then rgba firsts seconds 0 0 0 pixels else go firsts seconds 0 0 0 pixels
where
  /-- The most common pixels. -/
  rgba (colors opacities : ByteArray) (source target other : USize) : (pixels : Nat) → ByteArray × ByteArray
    | 0 => (colors, opacities)
    | pixels + 1 =>
      let colors := quickSet colors target (quickGet data source)
      let colors := quickSet colors (target + 1) (quickGet data (source + 1))
      let colors := quickSet colors (target + 2) (quickGet data (source + 2))
      rgba colors (quickSet opacities other (quickGet data (source + 3))) (source + 4) (target + 3) (other + 1) pixels
  go (firsts seconds : ByteArray) (source target other : USize) : (pixels : Nat) → ByteArray × ByteArray
    | 0 => (firsts, seconds)
    | pixels + 1 =>
      let middle := source + first.toUSize
      go (copyBytes data source firsts target first) (copyBytes data middle seconds other second)
        (middle + second.toUSize) (target + first.toUSize) (other + second.toUSize) pixels

/-- Whether PDF needs a second picture for how opaque the pixels are. It can leave out one colour by itself, but some viewers
don't when samples have 16 bits. -/
def needsMask (image : Png) : Bool :=
  image.hasOpacity || image.clear.isSome && (image.depth == 16 || image.colors matches .palette _)

/-- Whether PDF can hold the rows as they are. -/
def isPlain (image : Png) : Bool := !image.isInterlaced && !image.needsMask

/-- Whether pdfTeX copies the rows as they are. It unpacks them if there is a palette, or if the file says more about its colors than
its header does, even where that changes nothing. A profile for other colors than it has doesn't count. -/
def isCopied (image : Png) (data : ByteArray) : Bool :=
  let saysMore : String × Nat × Nat → Bool
    | ("gAMA", start, _) => word32 data start != 100000
    | ("iCCP", start, stop) =>
      let chunk := data.extract start stop
      let profile := (Flate.inflateFrom chunk ((chunk.findIdx? (· == 0)).getD 0 + 4)).out
      Syntax.latin1 (profile.extract 16 20) == if image.colors matches .gray then "GRAY" else "RGB "
    | (type, _) => ["bKGD", "cHRM", "sBIT", "sPLT", "sRGB", "tRNS"].contains type
  image.isPlain && !(image.colors matches .palette _) && !((chunks data).takeWhile (·.1 != "IDAT")).any saysMore

/-- The colours of some pixels, and how opaque they are if the image needs a mask. -/
def takeApart (image : Png) (samples : ByteArray) : ByteArray × ByteArray :=
  let clear := image.clear.getD .empty
  if image.hasOpacity then
    let size := image.cell / image.channels
    split samples (image.cell - size) size
  else if !image.needsMask then (samples, .empty)
  else match image.colors with
    | .palette _ =>
      (samples, samples.foldl (init := .emptyWithCapacity samples.size) fun out index =>
        out.push (if index.toNat < clear.size then byteAt clear index.toNat else 255))
    | _ =>
      (samples, (samples.size / image.cell).fold (init := .emptyWithCapacity (samples.size / image.channels)) fun pixel _ out =>
        let isClear := image.cell.all fun index _ => byteAt samples (pixel * image.cell + index) == byteAt clear index
        let level := if isClear then 0 else 255
        out.push level |>.push level)

/-- An image with its transparency apart. -/
structure Unpacked where
  /-- Bits in each sample, of colour and opacity alike. -/
  depth : Nat
  color : ByteArray
  opacity : Option ByteArray
  /-- Whether both are zlib streams already, because the image came in more than one part. -/
  isCompressed : Bool
deriving Inhabited

/-- How many bytes of rows are unpacked at a time. -/
def partSize : Nat := 2 ^ 20

/-- Unpacks an image, in parts unless it is interlaced, so that a large one takes hardly more memory than a small one. -/
partial def unpack (image : Png) : Unpacked :=
  if image.isInterlaced then
    let (color, opacity) := image.takeApart image.samples
    finish color opacity false
  else go image.height 16 .empty 0 .empty (.ofSize partSize) (.ofSize partSize)
where
  finish (color opacity : ByteArray) (isCompressed : Bool) : Unpacked :=
    { depth := if image.depth == 16 then 16 else 8, color, opacity := if image.needsMask then some opacity else none, isCompressed }

  /-- Decodes the block at bit `position` of the stream, and says where the next one is. Behind the last one are zeros. -/
  decode (position : Nat) (window : ByteArray) : ByteArray × Nat :=
    let stream := image.rows.get
    let limit := 8 * stream.size
    if position ≥ limit then (window ++ zeros partSize, limit) else
    let { out, result } := Flate.block stream limit Flate.mostOutput position window
    (out, if Flate.isLastBlock stream position then limit else result.toOption.getD limit)

  /-- Unpacks the last `left` rows. They start at `start` in `window`, as far as they are there, and go on with the block at
  `position`, which may copy what is before them. `above` is the row over them. -/
  go (left position : Nat) (window : ByteArray) (start : Nat) (above : ByteArray) (color opacity : Compressor) : Unpacked :=
    let rowSize := image.rowSize image.width
    let count := min left (max 1 (partSize / (rowSize + 1)))
    let stop := start + count * (rowSize + 1)
    if window.size < stop then
      let used := min start (window.size - Flate.windowSize)
      let used := if 2 * used < window.size then 0 else used
      let (window, position) := decode position (if used == 0 then window else window.extract used window.size)
      go left position window (start - used) above color opacity
    else
      let rows := image.unfilter (window.extract start stop) image.width above
      let samples := rows.extract above.size rows.size
      let samples := if image.depth ≥ 8 then samples else image.spread samples (0, 0, 1, 1) (zeros (count * image.width))
      let (colors, opacities) := image.takeApart samples
      let isLast := count == left
      if isLast && left == image.height then finish colors opacities false else
      let color := color.add colors isLast
      let opacity := opacity.add opacities isLast
      if isLast then finish color.finish opacity.finish true
      else go (left - count) position window stop (rows.extract (rows.size - rowSize) rows.size) color opacity

end Png

end Pdf
