import Pdf.ColorSpace
import Pdf.Geometry
import Pdf.Jpeg
import Pdf.Rows
import Pdf.Shrink

/-! Images as the reader hands them on: a JPEG file that a browser decodes, or pixels. A large one can stay packed until someone asks for
its pixels, and then there are only as many as they need. -/

namespace Pdf

/-- How many pixels of an image become one, across and down. -/
structure Grain where
  across : Nat := 1
  down : Nat := 1
deriving BEq, Repr, Inhabited

/-- The finer of two in each direction. -/
instance : Min Grain := ⟨fun grain other => { across := min grain.across other.across, down := min grain.down other.down }⟩

namespace Picture

open Syntax (byteAt)

/-- Pixels with the same number of bytes each, rows from the top. -/
structure Raster where
  width : Nat
  height : Nat
  data : ByteArray
  /-- How many pixels the image takes up, across and down. The last ones can stand for less of it than the others. -/
  extent : Float × Float := (width.toFloat, height.toFloat)
deriving Inhabited

/-- The most pixels an image is handed on with, which is what a canvas can hold in Safari on a phone. -/
def mostPixels : Nat := 4096 * 4096

/-- How many steps it takes to go so far. -/
def steps (length step : Nat) : Nat := (length + step - 1) / step

/-- The finest grain that is no finer than `grain` and leaves no more than `mostPixels`. -/
def fit? (width height : Nat) (grain : Grain) : Option Grain :=
  (List.range Shrink.mostAcross).findSome? fun step =>
    let limit (length wanted : Nat) : Nat := max 1 (min (min length Shrink.mostAcross) (max wanted (step + 1)))
    let grain : Grain := { across := limit width grain.across, down := limit height grain.down }
    if steps width grain.across * steps height grain.down ≤ mostPixels then some grain else none

/-- An image's samples before they mean colours. -/
structure Samples where
  width : Nat
  height : Nat
  /-- How many samples each pixel has. -/
  count : Nat
  /-- Bits in each sample. -/
  bits : Nat
  rows : Rows
deriving Inhabited

/-- Bytes that may be missing from an image, besides half of what there should be, before it is taken for damaged. -/
def mostMissing : Nat := 2 ^ 20

/-- The most bytes that a row can have. -/
def mostPerRow : Nat := 2 ^ 24

/-- Every byte, in order. -/
def allBytes : ByteArray := ⟨.ofFn (n := 256) (·.val.toUInt8)⟩

/-- What each byte of a row stands for when `parts` bytes of a table take the place of each sample in it. Samples of 16 bits count
by their highest 8. -/
def chunks (bits parts : Nat) (table : ByteArray) : ByteArray :=
  let bits := min bits 8
  (2048 / bits).fold (init := .emptyWithCapacity (2048 / bits * parts)) fun index _ out =>
    let sample := (index * bits / 8) >>> (8 - bits - index * bits % 8) % 2 ^ bits
    table.copySlice (parts * sample) out out.size parts false

namespace Samples

/-- Whether an image has far less data than it takes, if there are `found` bytes. -/
def isDamaged (samples : Samples) (found : Nat) : Bool := samples.rows.size * samples.height > 2 * found + mostMissing

/-- The samples of an image, unless it is damaged. Its data can stand for `most` bytes. -/
def of? (width height count bits most : Nat) (source : Unzip) (parameters : Filter.Parameters := {}) : Option Samples :=
  let samples := { width, height, count, bits, rows := { source, size := (width * count * bits + 7) / 8, parameters } }
  if samples.rows.size == 0 || height == 0 || samples.rows.size > mostPerRow || samples.isDamaged most then none else some samples

/-- The largest sample when each has a byte. -/
def largest (samples : Samples) : Nat := if samples.bits < 8 then 2 ^ samples.bits - 1 else 255

/-- The sample at a place in the row that starts at a byte of `data`. -/
@[inline] def get (samples : Samples) (data : ByteArray) (start index : Nat) : Nat :=
  let { bits, .. } := samples
  if bits == 8 then (byteAt data (start + index)).toNat
  else if bits == 16 then word16 data (start + 2 * index)
  else (byteAt data (start + index * bits / 8)).toNat >>> (8 - bits - index * bits % 8) % 2 ^ bits

/-- Some rows with `parts` bytes in place of each sample, as `chunks` has them. -/
def expand (samples : Samples) (parts : Nat) (chunks data : ByteArray) : ByteArray :=
  if samples.bits < 8 then
    let size := chunks.size / 256
    let rowSize := samples.rows.size
    let whole := samples.width * samples.count * parts
    (data.size / rowSize).fold (init := .emptyWithCapacity (data.size / rowSize * whole)) fun row _ out =>
      let stop := out.size + whole
      rowSize.fold (init := out) fun index _ out =>
        chunks.copySlice (size * (byteAt data (row * rowSize + index)).toNat) out out.size (min size (stop - out.size)) false
  else
    let data := if samples.bits == 8 then data
      else (data.size / 2).fold (init := .emptyWithCapacity (data.size / 2)) fun index _ out =>
        out.push ((word16 data (2 * index) * 255 + 32767) / 65535).toUInt8
    if parts == 3 then
      data.foldl (init := .emptyWithCapacity (3 * data.size)) fun out byte =>
        let place := 3 * byte.toUSize
        out.push (quickGet chunks place) |>.push (quickGet chunks (place + 1)) |>.push (quickGet chunks (place + 2))
    else if chunks == allBytes then data
    else data.foldl (init := .emptyWithCapacity data.size) fun out byte => out.push (quickGet chunks byte.toUSize)

/-- Goes through the rows of an image, and collects pixels of `parts` bytes. `add` is given as many rows at a time as make whole rows
of the smaller image. -/
@[specialize] def collect? {σ : Type} (samples : Samples) (grain : Grain) (parts : Nat) (start : σ)
    (add : (count : Nat) → Grain → σ → ByteArray → σ × ByteArray) : Option (Raster × σ) := do
  let { width, height, rows, .. } := samples
  let grain ← fit? width height grain
  let (wide, tall) := (steps width grain.across, steps height grain.down)
  let strip := grain.down * (65536 / (grain.down * rows.size) + 1)
  let (state, data) := (steps height strip).fold (init := (start, .emptyWithCapacity (wide * tall * parts)))
    fun index _ (state, out) => add (min strip (height - index * strip)) grain state out
  let extent := (width.toFloat / grain.across.toFloat, height.toFloat / grain.down.toFloat)
  return ({ width := wide, height := tall, data, extent }, state)

end Samples

/-- How samples become red, green, and blue. -/
inductive Tint where
  /-- Each pixel has one sample, for which there are `chunks`. -/
  | table (chunks : ByteArray)
  /-- The samples are the components as they are, 255 standing for 1. -/
  | direct (space : ColorSpace)
  /-- What the samples of each component mean is in a table of its own. -/
  | tables (space : ColorSpace) (components : Array FloatArray)

def Tint.of (space : ColorSpace) (decode : Array Float) (samples : Samples) : Tint :=
  let { count, bits, .. } := samples
  let largest := samples.largest
  let value (component sample : Nat) : Float :=
    let low := decode.getD (2 * component) 0
    low + (min sample largest).toFloat / largest.toFloat * (decode.getD (2 * component + 1) 1 - low)
  if count == 1 then .table (chunks bits 3 (space.pixels #[⟨.ofFn (n := 256) (value 0 ·)⟩]))
  else if space.takesBytes && largest == 255 && decode == space.defaultDecode 8 then .direct space
  else .tables space (.ofFn (n := count) fun component => ⟨.ofFn (n := 256) (value component ·)⟩)

/-- The red, green, and blue of every pixel in some rows. -/
def Tint.paint (tint : Tint) (samples : Samples) (data : ByteArray) : ByteArray :=
  let bytes (_ : Unit) := samples.expand 1 (chunks samples.bits 1 allBytes) data
  match tint with
  | .table chunks => samples.expand 3 chunks data
  | .direct space => space.pixelsOfBytes (bytes ())
  | .tables space components =>
    let data := bytes ()
    let count := samples.count
    space.pixels <| components.mapIdx fun component table =>
      (data.size / count).fold (init := .emptyWithCapacity (data.size / count)) fun pixel _ values =>
        values.push (table.get! (data.get! (pixel * count + component)).toNat)

/-- How opaque the pixels of an image are. -/
inductive Opacity where
  | full
  /-- Those are clear whose samples all lie between two limits. -/
  | key (limits : Array Nat)
  /-- Another image says so. Its samples stand for `chunks`. -/
  | mask (samples : Samples) (chunks : ByteArray)

/-- How opaque each pixel in some rows is if the colours between limits are clear. -/
def unlessBetween (limits : Array Nat) (samples : Samples) (data : ByteArray) : ByteArray :=
  let { width, count, rows, .. } := samples
  (data.size / rows.size).fold (init := .emptyWithCapacity (data.size / rows.size * width)) fun row _ out =>
    width.fold (init := out) fun x _ out =>
      let isClear := count.all fun component _ =>
        let sample := samples.get data (row * rows.size) (x * count + component)
        limits.getD (2 * component) 0 ≤ sample && sample ≤ limits.getD (2 * component + 1) 0
      out.push (if isClear then 0 else 255)

/-- The pixels of an image as if all of it were opaque. -/
def opaque? (samples : Samples) (tint : Tint) (grain : Grain) : Option Raster := do
  let (raster, rows) ← samples.collect? grain 4 samples.rows fun count { across, down } rows out =>
    let (data, rows) := rows.take count
    (rows, Shrink.colors (tint.paint samples data) samples.width count across down out)
  if samples.isDamaged rows.found then none else some raster

/-- How opaque each pixel of a mask is. -/
def levels? (samples : Samples) (chunks : ByteArray) (grain : Grain) : Option Raster := do
  let (raster, rows) ← samples.collect? grain 1 samples.rows fun count { across, down } rows out =>
    let (data, rows) := rows.take count
    (rows, Shrink.levels (samples.expand 1 chunks data) samples.width count across down out)
  if samples.isDamaged rows.found then none else some raster

/-- Gives colours the opacity of a mask that has another size. What comes of it is as large as the larger one, if there may be so many
pixels. -/
def join (colors opacity : Raster) : Raster :=
  let (width, height) := (max colors.width opacity.width, max colors.height opacity.height)
  let (width, height) := if width * height ≤ mostPixels then (width, height) else (colors.width, colors.height)
  let place (index size full : Nat) : Nat := if size == full then index else index * size / full
  { width, height
    data := height.fold (init := .emptyWithCapacity (width * height * 4)) fun y _ out =>
      let row := place y colors.height height * colors.width
      let opacityRow := place y opacity.height height * opacity.width
      width.fold (init := out) fun x _ out =>
        let pixel := 4 * (row + place x colors.width width)
        out.push (byteAt colors.data pixel) |>.push (byteAt colors.data (pixel + 1)) |>.push (byteAt colors.data (pixel + 2))
          |>.push (byteAt opacity.data (opacityRow + place x opacity.width width)) }

/-- The pixels of an image. -/
def pixels? (samples : Samples) (tint : Tint) (opacity : Opacity) (grain : Grain) : Option Raster := do
  let { width, height, .. } := samples
  match opacity with
  | .full => opaque? samples tint grain
  | .key limits =>
    let (raster, rows) ← samples.collect? grain 4 samples.rows fun count { across, down } rows out =>
      let (data, rows) := rows.take count
      (rows, Shrink.withOpacity (tint.paint samples data) (unlessBetween limits samples data) width count across down out)
    if samples.isDamaged rows.found then none else some raster
  | .mask mask chunks =>
    if mask.width == width && mask.height == height then
      let (raster, rows, others) ← samples.collect? grain 4 (samples.rows, mask.rows) fun count { across, down } (rows, others) out =>
        let (data, rows) := rows.take count
        let (levels, others) := others.take count
        ((rows, others), Shrink.withOpacity (tint.paint samples data) (mask.expand 1 chunks levels) width count across down out)
      if samples.isDamaged rows.found then none
      else if mask.isDamaged others.found then opaque? samples tint grain
      else some raster
    else
      let colors ← opaque? samples tint grain
      -- As much of the image becomes one pixel in both.
      let grain := { across := grain.across * mask.width / width, down := grain.down * mask.height / height }
      return ((levels? mask chunks grain).map (join colors)).getD colors

/-- The names that images inside a content stream may use in place of the full ones. -/
def fullKeys : List (String × String) :=
  [("BPC", "BitsPerComponent"), ("CS", "ColorSpace"), ("D", "Decode"), ("DP", "DecodeParms"), ("F", "Filter"),
    ("H", "Height"), ("IM", "ImageMask"), ("I", "Interpolate"), ("W", "Width")]

def expandKeys (dict : Dict) : Dict :=
  ⟨dict.entries.map fun (key, value) => ((fullKeys.lookup key).getD key, value)⟩

/-- The samples of an image, unless they are packed in a way this reader does not know. `count` is how many
each pixel has, unless the data says. -/
def samples? (file : File) (dict : Dict) (raw : ByteArray) (count : Nat) : Option Samples := do
  let number (key : String) : Nat := (file.get dict key).toNat?.getD 0
  let (width, height) := (number "Width", number "Height")
  let bits := number "BitsPerComponent"
  let bits := if file.isTrue dict "ImageMask" then 1 else if [1, 2, 4, 8, 16].contains bits then bits else 8
  let filters := file.filters dict
  if let some ("FlateDecode", settings) := filters.back? then
    let parameters := Trailer.parameters settings
    if parameters.predictor < 2 || parameters.rowSize == (width * count * bits + 7) / 8 then
      let { data, codec } := File.undo filters.pop raw
      guard codec.isNone
      return ← Samples.of? width height count bits (Flate.bestCompression * data.size) (.ofZlib data) parameters
  let { data, codec } := File.undo filters raw
  match codec with
  | none => Samples.of? width height count bits data.size { window := data }
  | some ("DCTDecode", settings) =>
    let { width, height, components, data } ← (Jpeg.decode data (file.get settings "ColorTransform").toNat?).toOption
    Samples.of? width height components 8 data.size { window := data }
  | _ => none

/-- How many bytes the samples of an image take when no filter packs them. -/
def plainSize (file : File) (named dict : Dict) : Nat :=
  let number (key : String) : Nat := (file.get dict key).toNat?.getD 0
  let bits := if file.isTrue dict "ImageMask" then 1 else
    number "BitsPerComponent" * ((ColorSpace.read file named (dict.get "ColorSpace") 8).map (·.components)).getD 0
  (number "Width" * bits + 7) / 8 * number "Height"

/-- How opaque a stencil is where a sample is 0, and where it is 1. -/
def stencil (file : File) (dict : Dict) : ByteArray :=
  chunks 1 1 (if (file.getFloats dict "Decode").getD 0 0 == 1 then ⟨#[0, 255]⟩ else ⟨#[255, 0]⟩)

/-- What the `SMask` or `Mask` that goes with an image says. -/
def opacity? (file : File) (dict : Dict) : Option Opacity := do
  if let .stream mask raw := file.get dict "SMask" then
    let samples ← (samples? file mask raw 1).filter (·.count == 1)
    let decode := file.getFloats mask "Decode"
    let (low, high) := (decode.getD 0 0, decode.getD 1 1)
    let level (sample : Nat) : UInt8 := ColorSpace.toByte (low + sample.toFloat / samples.largest.toFloat * (high - low))
    return .mask samples (chunks samples.bits 1 ⟨.ofFn (n := 256) (level ·)⟩)
  match file.get dict "Mask" with
  | .stream mask raw =>
    let samples ← (samples? file mask raw 1).filter (·.bits == 1)
    return .mask samples (stencil file mask)
  | .array limits => return .key (limits.map fun limit => (file.resolve limit).toNat?.getD 0)
  | _ => none

/-- Whether a browser would show a JPEG file with the colours that a PDF means it to have, given the space's profile. -/
def isBrowserReady (file : File) (dict : Dict) (space : ColorSpace) (profile : Option ByteArray) (header : Jpeg.Header) : Bool :=
  let hasSpace := match space, header.components.size with
    | .gray, 1 => true
    | .rgb, 3 => true
    | .calibrated curves _, count => profile.isSome && curves.size == count
    | _, _ => false
  hasSpace && (file.getItems dict "Decode").isEmpty
    && ["SMask", "Mask"].all fun key => match file.get dict key with | .null => true | _ => false

/-- What a viewer can make a picture of. -/
inductive Contents where
  /-- Red, green, blue, and opacity. -/
  | pixels (raster : Raster)
  | jpeg (file : ByteArray) (width height : Nat)

/-- Unpacks an image, as small as `grain` allows. A stencil paints `ink` where its samples say to. -/
def unpack? (file : File) (named dict : Dict) (raw : ByteArray) (ink : Color) (grain : Grain := {}) : Option Contents := do
  if file.isTrue dict "ImageMask" then
    let levels ← levels? (← samples? file dict raw 1) (stencil file dict) grain
    let (red, green, blue) := (ColorSpace.toByte ink.red, ColorSpace.toByte ink.green, ColorSpace.toByte ink.blue)
    return .pixels { levels with
      data := levels.data.foldl (init := .emptyWithCapacity (4 * levels.data.size)) fun out level =>
        out.push red |>.push green |>.push blue |>.push level }
  let space := ColorSpace.read file named (dict.get "ColorSpace") 8
  if let some ("DCTDecode", _) := (file.filters dict).back? then
    let { data, .. } := file.decode dict raw
    let header ← (Jpeg.readHeader data).toOption
    let space ← space.or (ColorSpace.ofCount? header.components.size)
    let profile := match space with
      | .calibrated .. => ColorSpace.profile? file named (dict.get "ColorSpace")
      | _ => none
    if isBrowserReady file dict space profile header then
      return .jpeg (Jpeg.forBrowser data profile) header.width header.height
  let samples ← samples? file dict raw ((space.map (·.components)).getD 1)
  let space ← space.or (ColorSpace.ofCount? samples.count)
  let decode := file.getFloats dict "Decode"
  let decode := if decode.isEmpty then space.defaultDecode samples.bits else decode
  return .pixels (← pixels? samples (.of space decode samples) ((opacity? file dict).getD .full) grain)

/-- Takes an object out of its file, and puts the streams that it refers to with the others. A reference is the index of one of those. -/
private def gather (file : File) : (depth : Nat) → Object → StateM (Array (Dict × ByteArray)) Object
  | 0, _ => return .null
  | depth + 1, object => do
    let entries (dict : Dict) : StateM (Array (Dict × ByteArray)) Dict :=
      return ⟨← dict.entries.mapM fun (key, value) => return (key, ← gather file depth value)⟩
    match file.resolve object with
    | .stream dict data =>
      let dict ← entries dict
      modifyGet fun streams => (.ref streams.size 0, streams.push (dict, data))
    | .dict dict => return .dict (← entries dict)
    | .array items => return .array (← items.mapM (gather file depth))
    | object => return object

/-- Takes an image out of its file. -/
def pack (file : File) (named dict : Dict) (raw : ByteArray) (ink : Color) : Packed :=
  let dict := dict.only ["BitsPerComponent", "ColorSpace", "Decode", "DecodeParms", "Filter", "Height", "ImageMask", "Mask", "SMask", "Width"]
  let names := match file.get dict "ColorSpace" with
    | .array items => items.toList.filterMap Object.toName?
    | space => space.toName?.toList
  let ((dict, spaces), others) := (do return (← gather file 8 (.dict dict), ← gather file 8 (.dict (named.only names)))).run #[]
  { dict := dict.toDict, data := raw, others, spaces := spaces.toDict, ink }

/-- Unpacks an image that has been taken out of its file. -/
def _root_.Pdf.Packed.unpack? (packed : Packed) (grain : Grain) : Option Contents :=
  let { dict, data, others, spaces, ink } := packed
  let objects := others.size.fold (init := {}) fun index _ objects =>
    objects.insert index (.pure (.stream others[index].1 others[index].2))
  Picture.unpack? { objects, trailer := {} } spaces dict data ink grain


/-- The size of an image, without unpacking it. -/
def sizeOf (file : File) (dict : Dict) (raw : ByteArray) : Nat × Nat :=
  let header? := match file.filters dict with
    | #[("DCTDecode", _)] => (Jpeg.readHeader raw).toOption
    | _ => none
  let number (key : String) : Nat := (file.get dict key).toNat?.getD 0
  header?.elim (number "Width", number "Height") fun { width, height, .. } => (width, height)

/-- Reads an image, and names it. If it has more pixels than `mostUnpacked?`, it stays packed. -/
def read (file : File) (named dict : Dict) (raw : ByteArray) (ink : Color) (name : UInt64) (mostUnpacked? : Option Nat) : Option Image := do
  let dict := expandKeys dict
  let isSmooth := file.isTrue dict "Interpolate"
  let (width, height) := sizeOf file dict raw
  if mostUnpacked?.any (· < width * height) then
    return { width, height, data := .packed (pack file named dict raw ink), name, isSmooth }
  match ← unpack? file named dict raw ink with
  | .pixels { width, height, data, .. } => return { width, height, data := .rgba data, name, isSmooth }
  | .jpeg file width height => return { width, height, data := .jpeg file, name, isSmooth }

end Picture

end Pdf
