import Pdf.ColorSpace
import Pdf.Embed
import Ps.Operators.Control

/-! What PostScript's colour spaces mean in the terms of PDF. -/

namespace Ps

open Pdf (Object)
open Pdf.ColorSpace (lightOf encodeLight)

/-- Runs a procedure on some numbers, and takes so many numbers back. -/
def apply (run : Run) (procedure : Value) (inputs : Array Float) (outputs : Nat) : M (Array Float) := do
  for input in inputs do pushReal input
  run procedure
  popFloats outputs

/-- The name of a colour space's family, and what comes with it. -/
def familyOf (space : Value) : M (String × Array Value) := do
  match space with
  | .name name _ => return (← textOf name, #[])
  | .array span _ =>
    let parts ← items span
    let .name name _ := parts.getD 0 .null | fail "typecheck"
    return (← textOf name, parts)
  | .null => return ("DeviceGray", #[])
  | _ => fail "typecheck"

def clamp (low high value : Float) : Float := if value.isNaN then low else max low (min high value)

/-- A calibrated space of one or three components, with its procedures worked out in advance. -/
structure Calibrated where
  /-- What each component decodes to, at 256 places of its range. -/
  range : Array Float
  curves : Array FloatArray
  matrix : Array Float
  /-- The same for the second stage. -/
  middleRange : Array Float
  middleCurves : Array FloatArray
  middleMatrix : Array Float
  white : Array Float
deriving Inhabited

namespace Calibrated

/-- The value of a curve that was worked out at evenly spaced places of a range. -/
@[inline] def look (curve : FloatArray) (low high value : Float) : Float :=
  if curve.size < 2 then value
  else
    let place := clamp 0 1 ((value - low) / (high - low)) * (curve.size - 1).toFloat
    let index := min (curve.size - 2) place.floor.toUInt64.toNat
    let part := place - index.toFloat
    curve.get! index * (1 - part) + curve.get! (index + 1) * part

/-- The colour in sRGB that components stand for. -/
def toRgb (space : Calibrated) (values : Array Float) : Float × Float × Float :=
  let { range, curves, matrix, middleRange, middleCurves, middleMatrix, white } := space
  let decode (ranges : Array Float) (curves : Array FloatArray) (index : Nat) (value : Float) : Float :=
    let low := ranges.getD (2 * index) 0
    let high := ranges.getD (2 * index + 1) 1
    look (curves.getD index .empty) low high (clamp low high value)
  let first := values.mapIdx (decode range curves)
  let multiply (matrix : Array Float) (values : Array Float) (row : Nat) : Float :=
    values.size.fold (init := 0) fun column _ sum => sum + values.getD column 0 * matrix.getD (3 * column + row) 0
  let middle := (Array.range 3).map fun row => decode middleRange middleCurves row (multiply matrix first row)
  let xyz (row : Nat) : Float := multiply middleMatrix middle row
  let whiteY := white.getD 1 1
  let (red, green, blue) := lightOf (white.getD 0 0.9505 / whiteY) (white.getD 2 1.089 / whiteY)
    (xyz 0 / whiteY) (xyz 1 / whiteY) (xyz 2 / whiteY)
  (encodeLight red, encodeLight green, encodeLight blue)

end Calibrated

def floatsIn (block : Nat) (key : String) (usual : Array Float) : M (Array Float) := do
  match ← entry? block key with
  | some (.array span _) => return ((← items span).mapM Value.toFloat?).getD usual
  | _ => return usual

/-- Works out procedures at evenly spaced places of their ranges. -/
def tabulate (run : Run) (block : Nat) (key : String) (ranges : Array Float) (count places : Nat) : M (Array FloatArray) := do
  let procedures ← match ← entry? block key with
    | some (.array span isExecutable) => if isExecutable then pure #[.array span true] else items span
    | _ => return .replicate count .empty
  procedures.mapIdxM fun index procedure => do
    let .array span _ := procedure | fail "typecheck"
    if span.length == 0 then return .empty
    let low := ranges.getD (2 * index) 0
    let high := ranges.getD (2 * index + 1) 1
    let mut curve := FloatArray.emptyWithCapacity places
    for place in [0:places] do
      let outputs ← apply run procedure #[low + (high - low) * place.toFloat / (places - 1).toFloat] 1
      curve := curve.push (outputs.getD 0 0)
    return curve

/-- Runs the procedures of a calibrated space for one colour, without working them out for all others. -/
def calibratedColor (run : Run) (block count : Nat) (color : Array Float) : M (Float × Float × Float) := do
  let letters := if count == 1 then "A" else "ABC"
  let identity : Array Float := #[1, 0, 0, 0, 1, 0, 0, 0, 1]
  let decode (key rangeKey : String) (values : Array Float) : M (Array Float) := do
    let range ← floatsIn block rangeKey (Array.replicate values.size #[0, 1]).flatten
    let values := values.mapIdx fun index value => clamp (range.getD (2 * index) 0) (range.getD (2 * index + 1) 1) value
    let procedures ← match ← entry? block key with
      | some (.array span isExecutable) => if isExecutable then pure #[.array span true] else items span
      | _ => return values
    values.mapIdxM fun index value => do
      match procedures.getD index .null with
      | .array span _ => if span.length == 0 then return value else return (← apply run (.array span true) #[value] 1).getD 0 0
      | _ => return value
  let multiply (matrix values : Array Float) : Array Float := (Array.range 3).map fun row =>
    values.size.fold (init := 0) fun column _ sum => sum + values.getD column 0 * matrix.getD (3 * column + row) 0
  let first ← decode s!"Decode{letters}" s!"Range{letters}" color
  let middle ← decode "DecodeLMN" "RangeLMN" (multiply (← floatsIn block s!"Matrix{letters}" (if count == 1 then #[1, 1, 1] else identity)) first)
  let xyz := multiply (← floatsIn block "MatrixLMN" identity) middle
  let white ← floatsIn block "WhitePoint" #[0.9505, 1, 1.089]
  let whiteY := white.getD 1 1
  let (red, green, blue) := lightOf (white.getD 0 0.9505 / whiteY) (white.getD 2 1.089 / whiteY)
    (xyz.getD 0 0 / whiteY) (xyz.getD 1 0 / whiteY) (xyz.getD 2 0 / whiteY)
  return (encodeLight red, encodeLight green, encodeLight blue)

/-- Reads a `CIEBasedA` or `CIEBasedABC` space. -/
def calibrated (run : Run) (block count : Nat) : M Calibrated := do
  let letters := if count == 1 then "A" else "ABC"
  let units (count : Nat) : Array Float := (Array.replicate count #[0, 1]).flatten
  let identity : Array Float := #[1, 0, 0, 0, 1, 0, 0, 0, 1]
  let range ← floatsIn block s!"Range{letters}" (units count)
  let middleRange ← floatsIn block "RangeLMN" (units 3)
  return {
    range, middleRange
    curves := ← tabulate run block s!"Decode{letters}" range count 256
    matrix := ← floatsIn block s!"Matrix{letters}" (if count == 1 then #[1, 1, 1] else identity)
    middleCurves := ← tabulate run block "DecodeLMN" middleRange 3 1024
    middleMatrix := ← floatsIn block "MatrixLMN" identity
    white := ← floatsIn block "WhitePoint" #[0.9505, 1, 1.089] }

/-- How many numbers a colour of a space has. -/
partial def componentsOf (space : Value) (depth : Nat := 0) : M Nat := do
  let (family, parts) ← familyOf space
  match family with
  | "DeviceGray" | "CIEBasedA" | "Separation" | "Indexed" => return 1
  | "DeviceRGB" | "CIEBasedABC" | "CIEBasedDEF" => return 3
  | "DeviceCMYK" | "CIEBasedDEFG" => return 4
  | "DeviceN" =>
    let .array names _ := parts.getD 1 .null | fail "typecheck"
    return names.length
  | "Pattern" => if parts.size > 1 && depth < 4 then componentsOf (parts.getD 1 .null) (depth + 1) else return 0
  | _ => fail "undefined"

/-- The dictionary that comes with a calibrated space. -/
def dictOf (parts : Array Value) : M Nat := do
  let .dict block := parts.getD 1 .null | fail "typecheck"
  return block

/-- The colour that a color table gives for an index. -/
def paletteColor (run : Run) (parts : Array Value) (index : Nat) : M (Array Float) := do
  let base := parts.getD 1 .null
  let count ← componentsOf base
  match parts.getD 3 .null with
  | .string span _ =>
    let bytes ← bytesOf span
    let (family, _) ← familyOf base
    let scale : Float := if family == "Indexed" then 1 else 1 / 255
    return (Array.range count).map fun part => (Pdf.Syntax.byteAt bytes (index * count + part)).toFloat * scale
  | .array span _ => apply run (.array span true) #[index.toFloat] count
  | _ => fail "typecheck"

/-- What to paint with for a colour of a space, or nothing where the colour leaves no mark. -/
partial def paintOf (run : Run) (space : Value) (color : Array Float) (depth : Nat := 0) : M Paint := do
  if depth > 8 then fail "limitcheck"
  let (family, parts) ← familyOf space
  let unit (index : Nat) : Float := clamp 0 1 (color.getD index 0)
  match family with
  | "DeviceGray" => return .gray (unit 0)
  | "DeviceRGB" => return .rgb (unit 0) (unit 1) (unit 2)
  | "DeviceCMYK" => return .cmyk (unit 0) (unit 1) (unit 2) (unit 3)
  | "CIEBasedA" | "CIEBasedABC" =>
    let (red, green, blue) ← calibratedColor run (← dictOf parts) (if family == "CIEBasedA" then 1 else 3) color
    return if family == "CIEBasedA" then .gray green else .rgb red green blue
  | "CIEBasedDEF" => return .rgb (unit 0) (unit 1) (unit 2)
  | "CIEBasedDEFG" => return .cmyk (unit 0) (unit 1) (unit 2) (unit 3)
  | "Separation" | "DeviceN" =>
    let under := parts.getD 2 .null
    let count ← componentsOf under
    paintOf run under (← apply run (parts.getD 3 .null) (color.map (clamp 0 1)) count) (depth + 1)
  | "Indexed" =>
    let .int most := parts.getD 2 .null | fail "typecheck"
    let index := clamp 0 (.ofInt most) (color.getD 0 0)
    paintOf run (parts.getD 1 .null) (← paletteColor run parts index.toUInt64.toNat) (depth + 1)
  | _ => fail "undefined"

/-- Gives the page an object, and returns its number. -/
def newObject (object : Object) : M Nat := modifyGet fun s =>
  (s.page.resources.objects.size + 1, s.withPage fun page =>
    { page with resources := { page.resources with objects := page.resources.objects.push object } })

/-- Writes a function that gives what a procedure does at evenly spaced places of a cube. -/
def sampledFunction (run : Run) (procedure : Value) (inputs outputs : Nat) (ranges : Array Float) : M Nat := do
  let places := match inputs with | 1 => 256 | 2 => 33 | 3 => 17 | 4 => 9 | 5 => 6 | 6 => 5 | _ => 3
  let total := places ^ inputs
  if total > 100000 then fail "limitcheck"
  let mut samples := ByteArray.empty
  for sample in [0:total] do
    let point := (Array.range inputs).map fun axis => (sample / places ^ axis % places).toFloat / (places - 1).toFloat
    let values ← apply run procedure point outputs
    for value in values, output in [0:outputs] do
      let low := ranges.getD (2 * output) 0
      let high := ranges.getD (2 * output + 1) 1
      let word := (clamp 0 1 ((value - low) / (high - low)) * 65535).round.toUInt64
      samples := (samples.push (word >>> 8).toUInt8).push word.toUInt8
  let units (count : Nat) : Object := .array (Array.replicate count #[(0 : Object), 1]).flatten
  let dict : Pdf.Dict := ⟨#[("FunctionType", 0), ("Domain", units inputs),
    ("Range", .array (ranges.map (Pdf.Embed.real ·))), ("Size", .array (.replicate inputs places)), ("BitsPerSample", 16)]⟩
  newObject (deflated dict samples)

/-- A colour space as an object of a PDF, for pictures and shadings, and how many components it has. A calibrated space of
three components is taken for that of the device. -/
partial def spaceObject (run : Run) (space : Value) (depth : Nat := 0) : M (Object × Nat) := do
  if depth > 8 then fail "limitcheck"
  let (family, parts) ← familyOf space
  match family with
  | "DeviceGray" | "CIEBasedA" => return (.name "DeviceGray", 1)
  | "DeviceRGB" | "CIEBasedABC" | "CIEBasedDEF" => return (.name "DeviceRGB", 3)
  | "DeviceCMYK" | "CIEBasedDEFG" => return (.name "DeviceCMYK", 4)
  | "Separation" | "DeviceN" =>
    let under := parts.getD 2 .null
    let (alternate, outputs) ← spaceObject run under (depth + 1)
    let nameObject (value : Value) : M Object := do
      match value with
      | .name name _ => return .name (← textOf name)
      | .string span _ => return .name (Pdf.Syntax.latin1 (← bytesOf span))
      | _ => fail "typecheck"
    let (names, inputs) ← match parts.getD 1 .null with
      | .array span _ => pure (Object.array (← (← items span).mapM nameObject), span.length)
      | name => pure (← nameObject name, 1)
    let units : Array Float := (Array.replicate outputs #[0, 1]).flatten
    let function ← sampledFunction run (parts.getD 3 .null) inputs outputs units
    return (.array #[.name family, names, alternate, .ref function 0], inputs)
  | "Indexed" =>
    let base := parts.getD 1 .null
    let (object, count) ← spaceObject run base (depth + 1)
    let .int most := parts.getD 2 .null | fail "typecheck"
    if most < 0 || most > 4095 then fail "rangecheck"
    let most := min 255 most.toNat
    let table ← match parts.getD 3 .null with
      | .string span _ => pure ((← bytesOf span).extract 0 ((most + 1) * count))
      | _ =>
        let mut table := ByteArray.empty
        for index in [0:most + 1] do
          for value in ← paletteColor run parts index do table := table.push (clamp 0 1 value * 255).round.toUInt8
        pure table
    let table := table ++ Pdf.zeros ((most + 1) * count - table.size)
    return (.array #[.name "Indexed", object, most, .string table], 1)
  | _ => fail "undefined"

end Ps
