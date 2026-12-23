import Pdf.Draw
import Pdf.Function
import Pdf.Profile

namespace Pdf

inductive ColorSpace where
  | gray
  | rgb
  | cmyk
  /-- CIE L*a*b*: the white point's X and Z, and the limits of a* and b*. -/
  | lab (whiteX whiteZ : Float) (range : Array Float)
  /-- What `CalGray`, `CalRGB`, and most ICC profiles describe: how much light each component stands for, at 256 places from
  none of it to all, and the red, green, and blue light of sRGB that each of them adds in full. -/
  | calibrated (curves : Array FloatArray) (lights : Array Float)
  | indexed (palette : Array Color)
  /-- `Separation` and `DeviceN`: `transform` turns amounts of ink into a colour of `alternate`. -/
  | inks (count : Nat) (alternate : ColorSpace) (transform : Function)
  | pattern (under : Option ColorSpace)
deriving Inhabited

namespace ColorSpace

def toByte (part : Float) : UInt8 := (part * 255 + 0.5).toUInt8

/-- Red, green, and blue in one word, which can then be mixed with others all at once. Each has 21 bits: 8 to spare, 8 for the
number, and 5 for its fraction. -/
@[inline] def pack (red green blue : UInt64) : UInt64 := (red <<< 42 ||| green <<< 21 ||| blue) <<< 5

/-- A half for each of three packed numbers. -/
def halves : UInt64 := 0x400002000010

/-- Averages packed colours, `amount` parts of 256 being the second. -/
@[inline] def mix (amount first second : UInt64) : UInt64 :=
  (first * (256 - amount) + second * amount) >>> 8 &&& 0x7ffc03ffe01fff

/-- What a press prints for amounts of cyan, magenta, yellow, and black, out of 256. PDF leaves this to the reader. Here it is
the average of what Poppler paints for every way of combining full inks, by how much of the paper each of these covers. -/
def printed (cyan magenta yellow black : UInt64) : UInt64 :=
  mix cyan
    (mix magenta
      (mix yellow (mix black (pack 255 255 255) (pack 35 31 32)) (mix black (pack 255 242 0) (pack 28 26 0)))
      (mix yellow (mix black (pack 236 0 140) (pack 36 0 0)) (mix black (pack 237 28 36) (pack 34 0 0))))
    (mix magenta
      (mix yellow (mix black (pack 0 173 239) (pack 0 15 36)) (mix black (pack 0 166 80) (pack 0 19 0)))
      (mix yellow (mix black (pack 46 49 146) (pack 0 0 2)) (mix black (pack 54 54 57) (pack 0 0 0))))

def ofCmyk (cyan magenta yellow black : Float) : Color :=
  let amount (part : Float) : UInt64 := (part * 256 + 0.5).toUInt64
  let color := printed (amount cyan) (amount magenta) (amount yellow) (amount black)
  let part (place : UInt64) : Float := (color >>> place &&& 0x1fff).toFloat / 8160
  { red := part 42, green := part 21, blue := part 0 }

/-- How strongly light excites each of the eye's three kinds of cones, by Bradford's transform of CIE XYZ. -/
def cones (x y z : Float) : Float × Float × Float :=
  (0.8951 * x + 0.2664 * y - 0.1614 * z, -0.7502 * x + 1.7135 * y + 0.0367 * z, 0.0389 * x - 0.0685 * y + 1.0296 * z)

/-- The red, green, and blue light that looks beside sRGB's white as `(x, y, z)` does beside the white `(whiteX, 1, whiteZ)`. -/
def lightOf (whiteX whiteZ x y z : Float) : Float × Float × Float :=
  let (long, medium, short) := cones x y z
  let (whiteLong, whiteMedium, whiteShort) := cones whiteX 1 whiteZ
  let long := long / whiteLong
  let medium := medium / whiteMedium
  let short := short / whiteShort
  (2.3896421 * long - 1.3457863 * medium - 0.0438557 * short, -0.1374417 * long + 1.1617746 * medium - 0.0243329 * short,
    -0.0398094 * long - 0.0744849 * medium + 1.1142943 * short)

/-- The component of an sRGB colour that stands for so much light. -/
def encodeLight (light : Float) : Float :=
  let light := max 0 (min 1 light)
  if light ≤ 0.0031308 then 12.92 * light else 1.055 * light.pow (1 / 2.4) - 0.055

/-- A space whose components go through curves and then add up the X, Y, and Z in `matrix`. -/
def calibrate (whiteX whiteZ : Float) (curves : Array FloatArray) (matrix : Array Float) : ColorSpace :=
  .calibrated curves <| (Array.range curves.size).flatMap fun component =>
    let part (axis : Nat) : Float := matrix.getD (3 * component + axis) 0
    let (red, green, blue) := lightOf whiteX whiteZ (part 0) (part 1) (part 2)
    #[red, green, blue]

def ofLab (whiteX whiteZ lightness a b : Float) : Color :=
  let middle := (lightness + 16) / 116
  let decode (x : Float) : Float := if x ≥ 6 / 29 then x * x * x else 108 / 841 * (x - 4 / 29)
  let (red, green, blue) :=
    lightOf whiteX whiteZ (decode (middle + a / 500) * whiteX) (decode middle) (decode (middle - b / 200) * whiteZ)
  { red := encodeLight red, green := encodeLight green, blue := encodeLight blue }

def components : ColorSpace → Nat
  | .gray | .indexed _ => 1
  | .rgb | .lab .. => 3
  | .cmyk => 4
  | .calibrated curves _ => curves.size
  | .inks count .. => count
  | .pattern under => match under with
    | some space => space.components
    | none => 0

def toColor (space : ColorSpace) (values : Array Float) : Color :=
  let unit (index : Nat) : Float := max 0 (min 1 (values.getD index 0))
  match space with
  | .gray => { red := unit 0, green := unit 0, blue := unit 0 }
  | .rgb => { red := unit 0, green := unit 1, blue := unit 2 }
  | .cmyk => ofCmyk (unit 0) (unit 1) (unit 2) (unit 3)
  | .lab whiteX whiteZ range =>
    let limited (index : Nat) : Float :=
      max (range.getD (2 * index - 2) (-100)) (min (range.getD (2 * index - 1) 100) (values.getD index 0))
    ofLab whiteX whiteZ (values.getD 0 0) (limited 1) (limited 2)
  | .calibrated curves lights =>
    let amounts := curves.mapIdx fun index curve =>
      let place := unit index * 255
      let low := curve.get! place.floor.toUInt64.toNat
      low + (place - place.floor) * (curve.get! place.ceil.toUInt64.toNat - low)
    let sum (part : Nat) : Float := amounts.size.fold (init := 0) fun index _ sum =>
      sum + amounts[index] * lights.getD (3 * index + part) 0
    { red := encodeLight (sum 0), green := encodeLight (sum 1), blue := encodeLight (sum 2) }
  | .indexed palette => palette.getD (max 0 (values.getD 0 0)).toUInt64.toNat (palette.back?.getD {})
  | .inks _ alternate transform => alternate.toColor (transform.eval values)
  | .pattern under => match under with
    | some space => space.toColor values
    | none => {}

/-- The colour that `cs` leaves current. -/
def initial : ColorSpace → Array Float
  | .cmyk => #[0, 0, 0, 1]
  | .inks count .. => .replicate count 1
  | space => .replicate space.components 0

/-- The `Decode` that images of this space have when they do not say. -/
def defaultDecode (space : ColorSpace) (bits : Nat) : Array Float :=
  match space with
  | .indexed _ => #[0, (2 ^ bits - 1 : Nat).toFloat]
  | .lab _ _ range => #[0, 100] ++ (if range.size == 4 then range else #[-100, 100, -100, 100])
  | space => (Array.replicate space.components #[0, 1]).flatten

def ofCount? : Nat → Option ColorSpace
  | 1 => some .gray
  | 3 => some .rgb
  | 4 => some .cmyk
  | _ => none

/-- A calibrated space, or the plain one if they look alike, as most calibrated spaces describe sRGB. -/
def simplify (space : ColorSpace) : ColorSpace :=
  let plain := if space.components == 1 then .gray else .rgb
  let isClose (values : Array Float) : Bool :=
    let a := space.toColor values
    let b := plain.toColor values
    (a.red - b.red).abs < 0.02 && (a.green - b.green).abs < 0.02 && (a.blue - b.blue).abs < 0.02
  if [0.25, 0.5, 1].all fun level => [#[level, level, level], #[level, 0, 0], #[0, level, 0], #[0, 0, level]].all isClose
  then plain else space

/-- Reads a colour space. `named` is the `ColorSpace` dictionary of the current resources. -/
def read (file : File) (named : Dict) (object : Object) : (depth : Nat) → Option ColorSpace
  | 0 => none
  | depth + 1 =>
    match file.resolve object with
    | .name "DeviceGray" | .name "G" => some .gray
    | .name "DeviceRGB" | .name "RGB" => some .rgb
    | .name "DeviceCMYK" | .name "CMYK" => some .cmyk
    | .name "Pattern" => some (.pattern none)
    | .name name => (named.find? name).bind (read file named · depth)
    | .array items => do
      let item (index : Nat) := file.resolve (items.getD index .null)
      let floats (key : String) (default : Array Float) : Array Float :=
        let values := file.getFloats (item 1).toDict key
        if values.size == default.size then values else default
      let white := floats "WhitePoint" #[0.9642, 1, 0.8249]
      match item 0 with
      | .name "ICCBased" =>
        let dict := (item 1).toDict
        let count := (file.get dict "N").toNat?
        let measured := (Profile.ofBytes? (file.streamData (item 1))).filter (some ·.curves.size == count)
        (measured.map fun { curves, matrix } => simplify (calibrate 0.9642 0.8249 curves matrix)).or
          <| (count.bind ofCount?).or (read file named (dict.get "Alternate") depth)
      | .name "Lab" => return .lab white[0]! white[2]! (floats "Range" #[-100, 100, -100, 100])
      | .name "CalGray" =>
        let gamma := (file.get (item 1).toDict "Gamma").toFloat?.getD 1
        return simplify (calibrate white[0]! white[2]! #[Profile.sample (·.pow gamma)] white)
      | .name "CalRGB" =>
        let curves := (floats "Gamma" #[1, 1, 1]).map fun gamma => Profile.sample (·.pow gamma)
        return simplify (calibrate white[0]! white[2]! curves (floats "Matrix" #[1, 0, 0, 0, 1, 0, 0, 0, 1]))
      | .name "Indexed" | .name "I" =>
        let base ← read file named (items.getD 1 .null) depth
        let last := (item 2).toNat?.getD 0
        let table := match item 3 with
          | .string bytes => bytes
          | table => file.streamData table
        let decode := base.defaultDecode 8
        let size := base.components
        return .indexed <| .ofFn (n := min 256 (last + 1)) fun index =>
          base.toColor <| .ofFn (n := size) fun component =>
            let low := decode.getD (2 * component) 0
            let high := decode.getD (2 * component + 1) 1
            low + (Syntax.byteAt table (index * size + component)).toFloat / 255 * (high - low)
      | .name "Separation" | .name "DeviceN" =>
        let count := match item 1 with
          | .array names => names.size
          | _ => 1
        return .inks count (← read file named (items.getD 2 .null) depth) (← Function.read file (item 3) 8)
      | .name "Pattern" => return .pattern (read file named (items.getD 1 .null) depth)
      | name => if items.size ≤ 2 then read file named name depth else none
    | _ => none

/-- The ICC profile of a colour space that has one. -/
def profile? (file : File) (named : Dict) (object : Object) : Option ByteArray :=
  let space := match file.resolve object with
    | .name name => file.get named name
    | space => space
  match space.toItems.map file.resolve with
  | #[.name "ICCBased", profile] => some (file.streamData profile)
  | _ => none

/-- The red, green, and blue of pixels in CMYK, whose samples are bytes. -/
def cmykPixels (data : ByteArray) : ByteArray :=
  go (data.size / 4) 0 (.emptyWithCapacity (data.size / 4 * 3))
where
  go (left position : Nat) (out : ByteArray) : ByteArray :=
    match left with
    | 0 => out
    | left + 1 =>
      let amount (index : Nat) : UInt64 :=
        let sample := (Syntax.byteAt data (position + index)).toUInt64
        sample + sample >>> 7
      let color := printed (amount 0) (amount 1) (amount 2) (amount 3) + halves
      go left (position + 4) (out.push (color >>> 47).toUInt8 |>.push (color >>> 26).toUInt8 |>.push (color >>> 5).toUInt8)

/-- The red, green, and blue of pixels in a calibrated space with three components, whose samples are bytes. -/
def calibratedPixels (curves : Array FloatArray) (lights : Array Float) (data : ByteArray) : ByteArray :=
  let amounts : FloatArray := Nat.fold 2304 (init := .emptyWithCapacity 2304) fun index _ amounts =>
    let curve := curves.getD (index / 768) .empty
    amounts.push (curve.get! (index % 768 / 3) * lights.getD (index / 768 * 3 + index % 3) 0 * steps.toFloat)
  let encoded : ByteArray := steps.fold (init := .emptyWithCapacity steps) fun index _ encoded =>
    encoded.push (toByte (encodeLight (index.toFloat / steps.toFloat)))
  go amounts encoded (data.size / 3) 0 (.emptyWithCapacity data.size)
where
  /-- How finely light is told apart. -/
  steps : Nat := 16384
  /-- `amounts` has the red, green, and blue light of each amount of each component, those of the first coming first. -/
  go (amounts : FloatArray) (encoded : ByteArray) (left position : Nat) (out : ByteArray) : ByteArray :=
    match left with
    | 0 => out
    | left + 1 =>
      let first := 3 * (Syntax.byteAt data position).toNat
      let second := 768 + 3 * (Syntax.byteAt data (position + 1)).toNat
      let third := 1536 + 3 * (Syntax.byteAt data (position + 2)).toNat
      let byte (part : Nat) : UInt8 :=
        let light := (amounts.get! (first + part) + amounts.get! (second + part) + amounts.get! (third + part)).toUInt64.toNat
        if h : light < encoded.size then encoded[light] else 255
      go amounts encoded left (position + 3) (out.push (byte 0) |>.push (byte 1) |>.push (byte 2))

/-- Whether `pixelsOfBytes` knows the space. -/
def takesBytes : ColorSpace → Bool
  | .gray | .rgb | .cmyk => true
  | .calibrated curves _ => curves.size == 3
  | _ => false

/-- The red, green, and blue of pixels whose components are bytes, 255 standing for 1. -/
def pixelsOfBytes (space : ColorSpace) (data : ByteArray) : ByteArray :=
  match space with
  | .gray => data.foldl (init := .emptyWithCapacity (3 * data.size)) fun out byte => out.push byte |>.push byte |>.push byte
  | .cmyk => cmykPixels data
  | .calibrated curves lights => calibratedPixels curves lights data
  | _ => data

/-- The red, green, and blue bytes of many colours. Each array holds the same component of every colour. -/
partial def pixels (space : ColorSpace) (columns : Array FloatArray) : ByteArray :=
  let count := (columns.getD 0 .empty).size
  match space with
  | .inks _ alternate transform => alternate.pixels (transform.evalMany columns)
  | space =>
    if space.takesBytes then
      space.pixelsOfBytes <| count.fold (init := .emptyWithCapacity (columns.size * count)) fun index _ out =>
        columns.foldl (init := out) fun out column => out.push (toByte (column.get! index))
    else count.fold (init := .emptyWithCapacity (3 * count)) fun index _ out =>
      let { red, green, blue, .. } := space.toColor (columns.map (·.get! index))
      out.push (toByte red) |>.push (toByte green) |>.push (toByte blue)

end ColorSpace

end Pdf
