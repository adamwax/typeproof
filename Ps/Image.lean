import Ps.Fonts

/-! Painting pictures made of samples. -/

namespace Ps

open Pdf (Object Matrix)
open Pdf.Syntax (byteAt)

/-- A picture as a program describes it. -/
structure Samples where
  width : Nat
  height : Nat
  bits : Nat
  /-- Maps the program's coordinates onto samples. -/
  matrix : Matrix
  decode : Array Float := #[]
  /-- Where the samples come from: one source for all components, or one for each. -/
  sources : Array Value
  isInterpolated : Bool := false
deriving Inhabited

def mostSamples : Nat := 2 ^ 28

/-! ## Reading samples -/

/-- Takes so many bytes from every source. Procedures take turns, as they may all read from one file. -/
partial def gather (run : Run) (sources : Array Value) (count : Nat) : M (Array ByteArray) := do
  if count * sources.size > mostSamples then fail "limitcheck"
  if sources.any fun source => match source with | .array .. => true | _ => false then
    takeTurns (.replicate sources.size .empty)
  else sources.mapM fun source => do
    match source with
    | .file number _ => readBytes run number count
    | .string span _ =>
      let bytes ← bytesOf span
      if bytes.isEmpty then return .empty
      let mut out := bytes
      while out.size < count do out := out ++ out
      return out.extract 0 count
    | _ => fail "typecheck"
where
  takeTurns (gathered : Array ByteArray) : M (Array ByteArray) := do
    if gathered.all (·.size ≥ count) then return gathered.map (·.extract 0 count)
    let mut gathered := gathered
    let mut isOver := false
    for source in sources, index in [0:sources.size] do
      let piece ← match source with
        | .array span _ =>
          run (.array span true)
          bytesOf (← popString)
        | .file number _ => readBytes run number 4096
        | .string span _ => bytesOf span
        | _ => fail "typecheck"
      spend (piece.size / 64 + 1)
      if piece.isEmpty then isOver := true
      gathered := gathered.modify index (· ++ piece)
    if isOver then return gathered else takeTurns gathered

/-- Puts samples of eight bits that come from one source for each component side by side. -/
def interleave (parts : Array ByteArray) (count : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (count * parts.size)
  for index in [0:count] do
    for part in parts do out := out.push (byteAt part index)
  return out

/-- Spreads samples of any size to eight bits each. Rows begin at a new byte. -/
def spread (data : ByteArray) (perRow rows bits : Nat) : ByteArray := Id.run do
  let most := 2 ^ bits - 1
  let stride := (perRow * bits + 7) / 8
  let mut out := ByteArray.emptyWithCapacity (perRow * rows)
  for row in [0:rows] do
    for column in [0:perRow] do
      let position := column * bits
      let start := row * stride + position / 8
      let word := (byteAt data start).toNat * 65536 + (byteAt data (start + 1)).toNat * 256 + (byteAt data (start + 2)).toNat
      let sample := word >>> (24 - bits - position % 8) &&& most
      out := out.push (if bits ≥ 8 then (sample >>> (bits - 8)).toUInt8 else (sample * 255 / most).toUInt8)
  return out

/-! ## Writing pictures -/

/-- The part of a file that a filter has not touched yet, if it is one of those that PDF has too and that is best left alone. -/
def untouched? (run : Run) (name : String) (source : Value) : M (Option (ByteArray × Option Nat)) := do
  let .file number _ := source | return none
  let file ← fileAt number
  let .filter found parameters under := file.source | return none
  if found != name || !file.isOpen then return none
  let data ← match under with
    | .file outer _ =>
      fillAll run outer
      let { data, position, .. } ← fileAt outer
      let stop := if name == "DCTDecode" then jpegEnd data position else data.size
      updateFile outer fun file => { file with position := stop }
      pure (data.extract position stop)
    | under => drain run under
  updateFile number fun file => { file with source := .none }
  spend (data.size / 64)
  return some (data, parameters)

def isInline (dict : Pdf.Dict) (data : ByteArray) : Bool :=
  data.size ≤ 1024 && !dict.contains "Filter" && !dict.contains "Mask" && match dict.get "ColorSpace" with
    | .array _ => false
    | _ => true

/-- Paints a picture whose dictionary is complete but for what a filter adds. -/
def paintPicture (dict : Pdf.Dict) (data : ByteArray) (place : Matrix) (isMask : Bool) : M Unit := do
  spend (data.size / 16)
  let content ←
    if isInline dict data then
      let entries : Pdf.Dict := ⟨dict.entries.filter fun (key, _) => key != "Type" && key != "Subtype"⟩
      let hexadecimal := data.foldl (init := ByteArray.emptyWithCapacity (2 * data.size + 1)) fun out byte =>
        (out.push (Pdf.Serialize.hexDigit (byte >>> 4))).push (Pdf.Serialize.hexDigit (byte &&& 15))
      let head := Pdf.Serialize.items (entries.insert "Filter" (.name "ASCIIHexDecode")) "BI".toUTF8
      pure (head ++ "\nID ".toUTF8 ++ hexadecimal ++ ">\nEI\n".toUTF8)
    else
      let number ← newObject (if dict.contains "Filter" then .stream dict data else deflated dict data)
      let index ← modifyGet fun s => (s.page.resources.images.size, s.withPage fun page =>
        { page with resources := { page.resources with images := page.resources.images.push number } })
      pure s!"/Im{index} Do\n".toUTF8
  paint fun g canvas => canvas.picture content place (if isMask then some g.paint else none) g.clip

/-- Where a picture goes on the page. -/
def placeOf (samples : Samples) : M Matrix := do
  let some inverse := samples.matrix.inverse? | fail "undefinedresult"
  let turned : Matrix := { a := samples.width.toFloat, d := -samples.height.toFloat, f := samples.height.toFloat }
  return turned * inverse * (← graphics).matrix

def pictureDict (samples : Samples) (bits : Nat) (extra : Array (String × Object)) : Pdf.Dict :=
  let entries : Array (String × Object) := #[("Type", .name "XObject"), ("Subtype", .name "Image"), ("Width", samples.width),
    ("Height", samples.height), ("BitsPerComponent", bits)]
  let dict : Pdf.Dict := ⟨entries ++ extra⟩
  if samples.isInterpolated then dict.insert "Interpolate" (.bool true) else dict

def paintMask (run : Run) (samples : Samples) (isOnePainted : Bool) : M Unit := do
  let place ← placeOf samples
  let decode : Object := .array (if isOnePainted then #[1, 0] else #[0, 1])
  let extra : Array (String × Object) := #[("ImageMask", .bool true), ("Decode", decode)]
  if let some (data, parameters) ← untouched? run "CCITTFaxDecode" (samples.sources.getD 0 .null) then
    let filter ← faxFilter parameters
    paintPicture (pictureDict samples 1 (extra ++ filter)) data place true
  else
    let data := (← gather run samples.sources ((samples.width + 7) / 8 * samples.height)).getD 0 .empty
    if samples.width > 0 && samples.height > 0 then paintPicture (pictureDict samples 1 extra) data place true
where
  faxFilter (parameters : Option Nat) : M (Array (String × Object)) := do
    let mut entries : Array (String × Object) := #[]
    for key in ["K", "Columns", "Rows"] do
      if let some (.int value) ← parameter? parameters key then entries := entries.push (key, value)
    for key in ["BlackIs1", "EncodedByteAlign", "EndOfLine", "EndOfBlock"] do
      if let some (.bool value) ← parameter? parameters key then entries := entries.push (key, .bool value)
    return #[("Filter", .name "CCITTFaxDecode"), ("DecodeParms", .dict ⟨entries⟩)]

/-- What the procedures of `settransfer` make of the 256 samples that a component can have. -/
def transferTables (run : Run) (count : Nat) : M (Array ByteArray) := do
  let mut tables := #[]
  for component in [0:count] do
    let mut table := ByteArray.empty
    for sample in [0:256] do
      let level := sample.toFloat / 255
      let color := (Array.replicate count 0.0).set! component level
      let paint ← transferred run (match count with
        | 1 => .gray level
        | 3 => .rgb (color.getD 0 0) (color.getD 1 0) (color.getD 2 0)
        | _ => .cmyk (color.getD 0 0) (color.getD 1 0) (color.getD 2 0) (color.getD 3 0))
      let changed := match paint with
        | .gray level => #[level]
        | .rgb red green blue => #[red, green, blue]
        | .cmyk cyan magenta yellow black => #[cyan, magenta, yellow, black]
        | .pattern .. => #[]
      table := table.push (changed.getD component 0 * 255).round.toUInt8
    tables := tables.push table
  return tables

/-- Paints a picture with the colours of a space. `keyed` lists the samples that leave the page as it is. -/
def paintSamples (run : Run) (samples : Samples) (space : Value) (keyed : Array Int := #[]) (extra : Array (String × Object) := #[]) :
    M Unit := do
  let { width, height, bits, decode, sources, .. } := samples
  let place ← placeOf samples
  let (object, count) ← spaceObject run space
  if sources.size != 1 && sources.size != count then fail "rangecheck"
  let usual : Array Float :=
    if (object.toItems.getD 0 .null).toName? == some "Indexed" then #[0, (2 ^ bits - 1 : Nat).toFloat]
    else (Array.replicate count #[0, 1]).flatten
  let entries : Array (String × Object) := #[("ColorSpace", object)] ++ extra
  let entries := if decode.isEmpty || decode == usual then entries else entries.push ("Decode", .array (decode.map (Pdf.Embed.real ·)))
  let entries := if keyed.isEmpty then entries else entries.push ("Mask", .array (keyed.map .int))
  let transfer := (← graphics).transfer
  if transfer.isEmpty && sources.size == 1 then
    let source := sources.getD 0 .null
    if let .file number _ := source then
      if let .filter "DCTDecode" _ under := (← fileAt number).source then
        if ← isPlainJpeg run under count then
          if let some (data, parameters) ← untouched? run "DCTDecode" source then
            let transform ← parameter? parameters "ColorTransform"
            let filter : Array (String × Object) := #[("Filter", .name "DCTDecode")] ++ match transform with
              | some (.int value) => #[("DecodeParms", .dict ⟨#[("ColorTransform", .int value)]⟩)]
              | _ => #[]
            return ← paintPicture (pictureDict samples 8 (entries ++ filter)) data place false
  let perRow := if sources.size == 1 then width * count else width
  let gathered ← gather run sources ((perRow * bits + 7) / 8 * height)
  if width == 0 || height == 0 then return
  spend (width * height * count / 8)
  if sources.size == 1 && transfer.isEmpty && bits != 12 then
    paintPicture (pictureDict samples bits entries) (gathered.getD 0 .empty) place false
  else
    let gathered := if bits == 8 then gathered else gathered.map (spread · perRow height bits)
    let data := if gathered.size == 1 then gathered.getD 0 .empty else interleave gathered (width * height)
    let isDevice := match object with | .name _ => true | _ => false
    let data ← if transfer.isEmpty || !isDevice then pure data
      else
        let tables ← transferTables run count
        pure (data.size.fold (init := data) fun index _ data =>
          data.set! index (byteAt (tables.getD (index % count) .empty) (byteAt data index).toNat))
    paintPicture (pictureDict samples 8 entries) data place false
where
  /-- Whether the JPEG file ahead has the size and the components that the program says. -/
  isPlainJpeg (run : Run) (under : Value) (count : Nat) : M Bool := do
    let head ← match under with
      | .file number _ =>
        fillAll run number
        let { data, position, .. } ← fileAt number
        pure (data.extract position data.size)
      | .string span _ => bytesOf span
      | _ => return false
    let .ok header := Pdf.Jpeg.readHeader head | return false
    return header.width == samples.width && header.height == samples.height && header.components.size == count && header.bits == 8

/-! ## Operators -/

/-- Reads the dictionary of a picture. -/
def samplesOf (block : Nat) : M Samples := do
  let natural (key : String) : M Nat := do
    match ← entry? block key with
    | some (.int value) => if value < 0 then fail "rangecheck" else return value.toNat
    | some (.real value) => return value.toUInt64.toNat
    | _ => fail "undefined"
  let some (.array matrix _) ← entry? block "ImageMatrix" | fail "undefined"
  let some source ← entry? block "DataSource" | fail "undefined"
  let sources ← match ← entry? block "MultipleDataSources", source with
    | some (.bool true), .array span _ => items span
    | _, _ => pure #[source]
  return {
    width := ← natural "Width", height := ← natural "Height", bits := ← natural "BitsPerComponent"
    matrix := ← matrixOf matrix, decode := ← floatsIn block "Decode" #[], sources
    isInterpolated := match ← entry? block "Interpolate" with | some (.bool value) => value | _ => false }

def isAllowed (bits : Nat) : Bool := [1, 2, 4, 8, 12, 16].contains bits

/-- The colour space that pictures are in: the current one, or what the paint stands for. -/
def currentSpace : M Value := do
  let g ← graphics
  match g.space with
  | .null => return .name (← intern (match g.paint with | .rgb .. => "DeviceRGB" | .cmyk .. => "DeviceCMYK" | _ => "DeviceGray")) false
  | space => return space

/-- Paints a picture that comes with a mask of its own. -/
def maskedImage (run : Run) (block : Nat) : M Unit := do
  let some (.dict dataBlock) ← entry? block "DataDict" | fail "undefined"
  let some (.dict maskBlock) ← entry? block "MaskDict" | fail "undefined"
  let kind ← natParameter (some block) "InterleaveType" 3
  let space ← currentSpace
  let samples ← samplesOf dataBlock
  let maskDecode ← floatsIn maskBlock "Decode" #[0, 1]
  let maskEntries : Array (String × Object) :=
    #[("ImageMask", .bool true), ("Decode", .array (if maskDecode == #[1, 0] then #[1, 0] else #[0, 1]))]
  if kind == 3 then
    let mask ← samplesOf maskBlock
    let data := (← gather run mask.sources ((mask.width + 7) / 8 * mask.height)).getD 0 .empty
    let number ← newObject (deflated (pictureDict mask 1 maskEntries) data)
    paintSamples run samples space (extra := #[("Mask", .ref number 0)])
  else
    let count ← componentsOf space
    let { width, height, bits, sources, .. } := samples
    if bits != 8 && kind == 1 then fail "limitcheck"
    let maskHeight ← natParameter (some maskBlock) "Height" height
    let rowBytes := (width * count * bits + 7) / 8
    let maskBytes := (width + 7) / 8
    let mut color := ByteArray.empty
    let mut mask := ByteArray.empty
    if kind == 1 then
      let data := (← gather run sources ((count + 1) * width * height)).getD 0 .empty
      for row in [0:height] do
        let mut byte : UInt8 := 0
        for column in [0:width] do
          let start := (row * width + column) * (count + 1)
          byte := byte <<< 1 ||| (if byteAt data start == 0 then 0 else 1)
          if column % 8 == 7 || column + 1 == width then
            mask := mask.push (byte <<< (7 - column % 8).toUInt8)
            byte := 0
          for part in [0:count] do color := color.push (byteAt data (start + 1 + part))
    else
      let perBlock := if maskHeight ≥ height then maskHeight / max 1 height else 1
      for _ in [0:height] do
        for _ in [0:perBlock] do mask := mask ++ (← gather run sources maskBytes).getD 0 .empty
        color := color ++ (← gather run sources rowBytes).getD 0 .empty
    let maskSamples := { samples with height := maskHeight }
    let number ← newObject (deflated (pictureDict maskSamples 1 maskEntries) mask)
    let copy ← newString color
    paintSamples run { samples with sources := #[copy] } space (extra := #[("Mask", .ref number 0)])

def imageOperator (run : Run) : M Unit := do
  match ← peek with
  | .dict block =>
    drop
    match ← natParameter (some block) "ImageType" 1 with
    | 3 => maskedImage run block
    | 4 =>
      let samples ← samplesOf block
      let some (.array span _) ← entry? block "MaskColor" | fail "undefined"
      let key := (← items span).map fun value => match value with | .int value => value | _ => 0
      let space ← currentSpace
      let key := if key.size == (← componentsOf space) then key.flatMap fun value => #[value, value] else key
      paintSamples run samples space key
    | _ =>
      let samples ← samplesOf block
      if !isAllowed samples.bits then fail "rangecheck"
      paintSamples run samples (← currentSpace)
  | _ =>
    let source ← pop
    let matrix ← matrixOf (← popArray)
    let bits ← popNat
    let height ← popNat
    let width ← popNat
    if !isAllowed bits then fail "rangecheck"
    paintSamples run { width, height, bits, matrix, sources := #[source] } (.name (← intern "DeviceGray") false)

def imageMaskOperator (run : Run) : M Unit := do
  match ← peek with
  | .dict block =>
    drop
    let samples ← samplesOf block
    paintMask run samples (samples.decode == #[1, 0])
  | _ =>
    let source ← pop
    let matrix ← matrixOf (← popArray)
    let isOnePainted ← popBool
    let height ← popNat
    let width ← popNat
    paintMask run { width, height, bits := 1, matrix, sources := #[source] } isOnePainted

def colorImage (run : Run) : M Unit := do
  let count ← popNat
  let hasMany ← popBool
  if ![1, 3, 4].contains count then fail "rangecheck"
  let number := if hasMany then count else 1
  let sources ← top number
  drop number
  let matrix ← matrixOf (← popArray)
  let bits ← popNat
  let height ← popNat
  let width ← popNat
  if !isAllowed bits then fail "rangecheck"
  let space := match count with | 1 => "DeviceGray" | 3 => "DeviceRGB" | _ => "DeviceCMYK"
  paintSamples run { width, height, bits, matrix, sources } (.name (← intern space) false)

def picturing : Array Operator := #[
  calling "image" imageOperator,
  calling "imagemask" imageMaskOperator,
  calling "colorimage" colorImage]

end Ps
