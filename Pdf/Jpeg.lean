import Pdf.Cff

/-! JPEG files: their dimensions, and decoding for the images a browser cannot take as they stand. -/

namespace Pdf.Jpeg

open Syntax (byteAt)

structure Component where
  id : Nat
  /-- Sampling factors: how many blocks each unit holds across and down. -/
  across : Nat
  down : Nat
  quantizer : Nat
deriving Repr, Inhabited

structure Header where
  width : Nat
  height : Nat
  bits : Nat
  isProgressive : Bool
  components : Array Component
  /-- The colour transform an Adobe marker declares. -/
  adobe : Option Nat := none
  /-- Pixels per inch across and down, or per centimetre if `isMetric`, or 0 where the file does not say. -/
  density : Nat × Nat := (0, 0)
  isMetric : Bool := false
deriving Repr, Inhabited

namespace Header

def widest (header : Header) : Nat := header.components.foldl (max · ·.across) 1
def tallest (header : Header) : Nat := header.components.foldl (max · ·.down) 1

/-- How many units cover the image across and down. -/
def unitsAcross (header : Header) : Nat := (header.width + 8 * header.widest - 1) / (8 * header.widest)
def unitsDown (header : Header) : Nat := (header.height + 8 * header.tallest - 1) / (8 * header.tallest)

/-- How many blocks a component has in each row, and in how many rows. -/
def stride (header : Header) (component : Component) : Nat := header.unitsAcross * component.across
def rows (header : Header) (component : Component) : Nat := header.unitsDown * component.down

/-- How many blocks the components before one have. -/
def blocksBefore (header : Header) (index : Nat) : Nat :=
  (header.components.extract 0 index).foldl (init := 0) fun blocks component =>
    blocks + header.stride component * header.rows component

end Header

/-- A marker segment: its code, and where its content starts and stops. -/
structure Segment where
  marker : UInt8
  start : Nat
  stop : Nat
deriving Inhabited

/-- Finds the marker segments, all of them or those before the first scan. Coded data after a scan's header is skipped. -/
def segments (data : ByteArray) (areBeforeScan : Bool) : Array Segment := Id.run do
  let mut found := #[]
  let mut position := 0
  while position + 1 < data.size do
    if byteAt data position != 0xff then position := position + 1
    else
      let marker := byteAt data (position + 1)
      if marker == 0xff then position := position + 1
      else if marker == 0 || marker == 1 || (0xd0 ≤ marker && marker ≤ 0xd8) then position := position + 2
      else if marker == 0xd9 || (areBeforeScan && marker == 0xda) then return found
      else
        let start := position + 4
        let stop := position + 2 + max 2 (word16 data (position + 2))
        found := found.push { marker, start, stop }
        position := stop
  return found

def isFrame (marker : UInt8) : Bool :=
  0xc0 ≤ marker && marker ≤ 0xcf && marker != 0xc4 && marker != 0xc8 && marker != 0xcc

/-- Makes whole pixels per inch of whole pixels per centimetre. -/
def perInch (perCentimetre : Nat) : Nat := perCentimetre * 254 / 100

/-- The resolution in the Exif data that starts at a byte, and whether it's in pixels per centimetre. It is 0 if it makes no
sense. pdfTeX, whose sizes these have to give, takes one that is missing as 72. -/
def exifDensity (data : ByteArray) (start : Nat) : (Nat × Nat) × Bool :=
  let isLittle := byteAt data start == 'I'.toUInt8
  let number (position size : Nat) : Nat :=
    size.fold (init := 0) fun index _ value =>
      value * 256 + (byteAt data (start + position + if isLittle then size - 1 - index else index)).toNat
  let directory := number 4 4
  let entry? (tag kind : Nat) : Option Nat :=
    (List.range (number directory 2)).findSome? fun index =>
      let place := directory + 2 + 12 * index
      if number place 2 == tag && number (place + 2) 2 == kind then some (place + 8) else none
  let isMetric := (entry? 0x128 3).any (number · 2 == 3)
  let density (tag : Nat) : Nat :=
    let pair := (entry? tag 5).map fun place => (number (number place 4) 4, number (number place 4 + 4) 4)
    (pair.filter (·.2 != 0)).elim 72 fun (pixels, lengths) => pixels / lengths
  let across := density 0x11a
  let down := density 0x11b
  let highest := if isMetric then perInch (max across down) else max across down
  (if across == 0 || down == 0 || highest > 65535 then (0, 0) else (across, down), isMetric)

/-- The resolution of a picture, and whether it's in pixels per centimetre. It is 0 if the picture has none. pdfTeX looks for
it only in the first segment. -/
def density (data : ByteArray) (first : Segment) : (Nat × Nat) × Bool :=
  if first.marker == 0xe0 && Syntax.startsWith data first.start "JFIF" then
    let across := word16 data (first.start + 8)
    let down := word16 data (first.start + 10)
    let (across, down) := (if across == 0 then down else across, if down == 0 then across else down)
    match byteAt data (first.start + 7) with
    | 1 => ((across, down), false)
    | 2 => ((across, down), true)
    | _ => ((0, 0), false)
  else if first.marker == 0xe1 && Syntax.startsWith data first.start "Exif" then exifDensity data (first.start + 6)
  else ((0, 0), false)

def readHeader (data : ByteArray) : Except String Header := do
  if word16 data 0 != 0xffd8 then throw "not a JPEG file"
  let segments := segments data true
  let some frame := segments.find? (isFrame ·.marker) | throw "a JPEG file without a frame"
  let start := frame.start
  let (density, isMetric) := segments[0]?.elim ((0, 0), false) (density data)
  let header : Header := {
    bits := (byteAt data start).toNat
    height := word16 data (start + 1)
    width := word16 data (start + 3)
    isProgressive := frame.marker == 0xc2
    components := .ofFn (n := (byteAt data (start + 5)).toNat) fun i =>
      let entry := start + 6 + 3 * i
      { id := (byteAt data entry).toNat, across := (byteAt data (entry + 1) >>> 4).toNat
        down := (byteAt data (entry + 1) &&& 15).toNat, quantizer := (byteAt data (entry + 2)).toNat }
    adobe := do
      let segment ← segments.find? fun segment =>
        segment.marker == 0xee && Syntax.startsWith data segment.start "Adobe"
      return (byteAt data (segment.start + 11)).toNat
    density, isMetric }
  if header.width == 0 || header.height == 0 then throw "a JPEG file without a size"
  if header.components.isEmpty || header.components.any (fun c => c.across == 0 || c.down == 0
    || c.across > 4 || c.down > 4) then throw "a JPEG file with impossible components"
  return header

/-- The file as a browser should have it. Left to itself, a browser turns a picture the way that a camera noted in it, and
goes by the ICC profile inside, but a PDF's viewer must do neither. The PDF's own profile goes in instead. -/
def forBrowser (data : ByteArray) (profile : Option ByteArray) : ByteArray :=
  let segments := segments data true
  let start := ((segments[0]?.filter (·.marker == 0xe0)).map (·.stop)).getD 2
  let profile := profile.getD .empty
  let parts := (profile.size + 65518) / 65519
  let out := parts.fold (init := data.extract 0 start) fun index _ out =>
    let part := profile.extract (65519 * index) (65519 * (index + 1))
    let size := part.size + 16
    (out.push 0xff |>.push 0xe2 |>.push (size / 256).toUInt8 |>.push size.toUInt8) ++ "ICC_PROFILE\x00".toUTF8
      |>.push (index + 1).toUInt8 |>.push parts.toUInt8 |> (· ++ part)
  let (out, position) := segments.foldl (init := (out, start)) fun (out, position) segment =>
    if segment.marker == 0xe1 || segment.marker == 0xe2 then (out ++ data.extract position (segment.start - 4), segment.stop)
    else (out, position)
  out ++ data.extract position data.size

/-- A Huffman code read from its highest bit. `table` answers for codes of up to 9 bits as
`symbol * 16 + length`; `last` holds the first number past the codes of each length, padded to 16 bits. -/
structure Code where
  table : Array UInt16
  last : Array Nat
  /-- What to add to a code of each length to find its symbol. -/
  shift : Array Int
  symbols : ByteArray
deriving Inhabited

def Code.read (data : ByteArray) (start : Nat) : Code := Id.run do
  let symbols := data.extract (start + 16) (start + 16 +
    (List.range 16).foldl (fun total i => total + (byteAt data (start + i)).toNat) 0)
  let mut table := Array.replicate 512 (0 : UInt16)
  let mut last := #[0]
  let mut shift := #[(0 : Int)]
  let mut code : Nat := 0
  let mut index : Nat := 0
  for length in [1:17] do
    let count := (byteAt data (start + length - 1)).toNat
    shift := shift.push ((index : Int) - code)
    for _ in [0:count] do
      if length ≤ 9 then
        let entry := (byteAt symbols index).toUInt16 <<< 4 ||| length.toUInt16
        for fill in [0:2 ^ (9 - length)] do
          table := table.setIfInBounds (code <<< (9 - length) ||| fill) entry
      code := code + 1
      index := index + 1
    last := last.push (code <<< (16 - length))
    code := code * 2
  return { table, last, shift, symbols }

/-- 32 bits of `data` from bit `position` on, highest first, of which at least 25 count. -/
@[inline] def peek (data : ByteArray) (position : Nat) : UInt32 :=
  let index := position >>> 3
  let word :=
    if h : index + 3 < data.size then
      data[index].toUInt32 <<< 24 ||| data[index + 1].toUInt32 <<< 16 ||| data[index + 2].toUInt32 <<< 8
        ||| data[index + 3].toUInt32
    else
      (byteAt data index).toUInt32 <<< 24 ||| (byteAt data (index + 1)).toUInt32 <<< 16
        ||| (byteAt data (index + 2)).toUInt32 <<< 8
  word <<< (position &&& 7).toUInt32

/-- The symbol whose code comes first in `bits`, as `symbol * 16 + length`. A code may be 16 bits long,
which is stored as length 0. -/
def Code.find (code : Code) (bits : UInt32) : UInt16 :=
  let entry := code.table.getD (bits >>> 23).toNat 0
  if entry != 0 then entry
  else
    let value := (bits >>> 16).toNat
    let rec search (length : Nat) : Nat → UInt16
      | 0 => 0
      | left + 1 =>
        if value < code.last.getD length 0 then
          let index := ((value >>> (16 - length) : Nat) + code.shift.getD length 0).toNat
          (byteAt code.symbols index).toUInt16 <<< 4 ||| (length % 16).toUInt16
        else search (length + 1) left
    search 10 7

/-! Each component has 64 coefficients for each of its blocks, which come in rows. Those of all components are in one array,
two bytes for each. -/

@[inline] def getCoefficient (coefficients : ByteArray) (index : Nat) : Int16 :=
  ((coefficients.get! (2 * index)).toUInt16 ||| (coefficients.get! (2 * index + 1)).toUInt16 <<< 8).toInt16

@[inline] def setCoefficient (coefficients : ByteArray) (index : Nat) (value : Int16) : ByteArray :=
  coefficients.set! (2 * index) value.toUInt16.toUInt8 |>.set! (2 * index + 1) (value.toUInt16 >>> 8).toUInt8

/-- Where each coefficient goes, in the order the file gives them. -/
def zigzag : ByteArray := ⟨#[
  0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5, 12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6,
  7, 14, 21, 28, 35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51, 58, 59, 52, 45, 38, 31,
  39, 46, 53, 60, 61, 54, 47, 55, 62, 63]⟩

/-- A number of `size` bits taken from the top of `bits`, where the lower half of the range stands for
negative values. -/
@[inline] def signed (bits : UInt32) (size : Nat) : Int32 :=
  if size == 0 then 0
  else
    let value := bits >>> (32 - size.toUInt32)
    if bits < 0x80000000 then value.toInt32 - ((1 <<< size.toUInt32) - 1).toInt32 else value.toInt32

/-- The state of a scan between one block and the next. -/
structure Scan where
  position : Nat := 0
  /-- Blocks still to come that hold nothing more, in a progressive scan. -/
  empty : Nat := 0
deriving Inhabited

structure Pass where
  first : Nat
  last : Nat
  /-- How far values are shifted: `high` in the pass before this one, 0 if this is the first. -/
  high : Nat
  low : Nat
deriving Inhabited

@[inline] def codeLength (entry : UInt16) : Nat :=
  if entry &&& 15 == 0 then 16 else (entry &&& 15).toNat

/-- Reads one block's coefficients after the first, from `k` on. -/
partial def readTail (data : ByteArray) (code : Code) (pass : Pass) (base k position : Nat)
    (coefficients : ByteArray) : ByteArray × Scan :=
  if k > pass.last then (coefficients, { position })
  else
    let bits := peek data position
    let entry := code.find bits
    let length := codeLength entry
    let symbol := (entry >>> 4).toNat
    let run := symbol / 16
    let size := symbol % 16
    if size == 0 then
      if run == 15 then readTail data code pass base (k + 16) (position + length) coefficients
      else
        let extra := if run == 0 then 0 else (peek data (position + length) >>> (32 - run.toUInt32)).toNat
        (coefficients, { position := position + length + run, empty := 2 ^ run + extra - 1 })
    else
      let k := k + run
      let position := position + length
      let value := signed (peek data position) size
      let coefficients :=
        if k ≤ 63 then
          setCoefficient coefficients (base + (zigzag.get! k).toNat) (value <<< pass.low.toInt32).toInt16
        else coefficients
      readTail data code pass base (k + 1) (position + size) coefficients

/-- Adds one more bit of precision to a coefficient that is already not zero. -/
@[inline] def refine (data : ByteArray) (step : Int16) (index position : Nat) (coefficients : ByteArray) :
    ByteArray :=
  if peek data position < 0x80000000 then coefficients
  else
    let value := getCoefficient coefficients index
    setCoefficient coefficients index (if value < 0 then value - step else value + step)

/-- Refines the rest of a block to which this pass adds nothing new. -/
partial def refineRest (data : ByteArray) (pass : Pass) (base k position : Nat) (coefficients : ByteArray) :
    ByteArray × Nat :=
  if k > pass.last then (coefficients, position)
  else
    let index := base + (zigzag.get! k).toNat
    if getCoefficient coefficients index == 0 then refineRest data pass base (k + 1) position coefficients
    else
      refineRest data pass base (k + 1) (position + 1)
        (refine data (1 <<< pass.low.toInt16) index position coefficients)

/-- Refines one block, putting in new coefficients of size 1 between those it already has. -/
partial def refineTail (data : ByteArray) (code : Code) (pass : Pass) (base k position : Nat)
    (coefficients : ByteArray) : ByteArray × Scan :=
  if k > pass.last then (coefficients, { position })
  else
    let entry := code.find (peek data position)
    let position := position + codeLength entry
    let symbol := (entry >>> 4).toNat
    let run := symbol / 16
    let step : Int16 := 1 <<< pass.low.toInt16
    if symbol % 16 == 0 && run < 15 then
      let extra := if run == 0 then 0 else (peek data position >>> (32 - run.toUInt32)).toNat
      let (coefficients, position) := refineRest data pass base k (position + run) coefficients
      (coefficients, { position, empty := 2 ^ run + extra - 1 })
    else
      let isNew := symbol % 16 != 0
      let value : Int16 := if peek data position < 0x80000000 then -step else step
      let position := if isNew then position + 1 else position
      let rec skip (k left position : Nat) (coefficients : ByteArray) : Nat × Nat × ByteArray :=
        if k > pass.last then (k, position, coefficients)
        else
          let index := base + (zigzag.get! k).toNat
          if getCoefficient coefficients index != 0 then
            skip (k + 1) left (position + 1) (refine data step index position coefficients)
          else if left == 0 then
            (k + 1, position, if isNew then setCoefficient coefficients index value else coefficients)
          else skip (k + 1) (left - 1) position coefficients
      let (k, position, coefficients) := skip k run position coefficients
      refineTail data code pass base k position coefficients

/-- Coded data with its stuffing removed, one piece for each stretch between restarts. -/
def unstuff (data : ByteArray) (position : Nat) (piece : ByteArray := .empty) (pieces : Array ByteArray := #[]) :
    Array ByteArray :=
  if h : position < data.size then
    let byte := data[position]
    if byte != 0xff then unstuff data (position + 1) (piece.push byte) pieces
    else
      let next := byteAt data (position + 1)
      if next == 0 then unstuff data (position + 2) (piece.push byte) pieces
      else if next == 0xff then unstuff data (position + 1) piece pieces
      else if 0xd0 ≤ next && next ≤ 0xd7 then unstuff data (position + 2) .empty (pieces.push piece)
      else pieces.push piece
  else pieces.push piece
termination_by data.size - position

/-- One component of a scan: where its blocks start, and its codes for first and other coefficients. -/
structure Part where
  component : Component
  start : Nat
  first : Code
  other : Code
deriving Inhabited

/-- Reads one block. `prediction` is the first coefficient of the component's block before it. -/
def readBlock (data : ByteArray) (part : Part) (pass : Pass) (isProgressive : Bool) (base : Nat)
    (prediction : Int32) (scan : Scan) (coefficients : ByteArray) : ByteArray × Int32 × Scan :=
  let (coefficients, prediction, position) :=
    if pass.first != 0 then (coefficients, prediction, scan.position)
    else if pass.high != 0 then
      let coefficients := if peek data scan.position < 0x80000000 then coefficients
        else setCoefficient coefficients base (getCoefficient coefficients base ||| (1 <<< pass.low.toInt16))
      (coefficients, prediction, scan.position + 1)
    else
      let entry := part.first.find (peek data scan.position)
      let position := scan.position + codeLength entry
      let size := min 16 (entry >>> 4).toNat
      let prediction := prediction + signed (peek data position) size
      (setCoefficient coefficients base (prediction <<< pass.low.toInt32).toInt16, prediction, position + size)
  if pass.last == 0 then (coefficients, prediction, { scan with position })
  else
    let k := max 1 pass.first
    if !isProgressive then
      let (coefficients, scan) := readTail data part.other pass base k position coefficients
      (coefficients, prediction, { scan with empty := 0 })
    else if pass.high == 0 then
      if scan.empty > 0 then (coefficients, prediction, { position, empty := scan.empty - 1 })
      else
        let (coefficients, scan) := readTail data part.other pass base k position coefficients
        (coefficients, prediction, scan)
    else if scan.empty > 0 then
      let (coefficients, position) := refineRest data pass base k position coefficients
      (coefficients, prediction, { position, empty := scan.empty - 1 })
    else
      let (coefficients, scan) := refineTail data part.other pass base k position coefficients
      (coefficients, prediction, scan)

/-- What the segments so far say of the scans after them. -/
structure Tables where
  quantizers : Array FloatArray := .replicate 4 (.empty)
  firstCodes : Array Code := .replicate 4 default
  otherCodes : Array Code := .replicate 4 default
  restart : Nat := 0

/-- Adds what a scan says to the coefficients. -/
def readScan (header : Header) (tables : Tables) (data : ByteArray) (segment : Segment) (coefficients : ByteArray) :
    ByteArray := Id.run do
  let count := (byteAt data segment.start).toNat
  let mut parts : Array Part := #[]
  for i in [0:count] do
    let id := (byteAt data (segment.start + 1 + 2 * i)).toNat
    let codes := byteAt data (segment.start + 2 + 2 * i)
    let some index := header.components.findIdx? (·.id == id) | return coefficients
    parts := parts.push {
      component := header.components[index]!, start := header.blocksBefore index
      first := tables.firstCodes.getD (codes >>> 4).toNat default
      other := tables.otherCodes.getD (codes &&& 15).toNat default }
  let tail := segment.start + 1 + 2 * count
  let pass : Pass := {
    first := (byteAt data tail).toNat, last := min 63 (byteAt data (tail + 1)).toNat
    high := (byteAt data (tail + 2) >>> 4).toNat, low := (byteAt data (tail + 2) &&& 15).toNat }
  let isInterleaved := parts.size > 1
  let (across, down) :=
    if isInterleaved then (header.unitsAcross, header.unitsDown)
    else
      let { component, .. } := parts.getD 0 default
      ((header.width * component.across + 8 * header.widest - 1) / (8 * header.widest),
        (header.height * component.down + 8 * header.tallest - 1) / (8 * header.tallest))
  let units := across * down
  let interval := if tables.restart == 0 then units else tables.restart
  let mut coefficients := coefficients
  let mut unit := 0
  for piece in unstuff data segment.stop do
    let mut scan : Scan := {}
    let mut predictions := Array.replicate parts.size (0 : Int32)
    for _ in [0:interval] do
      if unit ≥ units || scan.position > piece.size * 8 then break
      for h : i in [0:parts.size] do
        let part := parts[i]
        let (wide, tall) := if isInterleaved then (part.component.across, part.component.down) else (1, 1)
        for row in [0:tall] do
          for column in [0:wide] do
            let block := part.start + (unit / across * tall + row) * header.stride part.component + unit % across * wide
              + column
            let (added, prediction, next) :=
              readBlock piece part pass header.isProgressive (64 * block) predictions[i]! scan coefficients
            coefficients := added
            predictions := predictions.set! i prediction
            scan := next
      unit := unit + 1
  return coefficients

def Tables.read (tables : Tables) (data : ByteArray) (segment : Segment) : Tables := Id.run do
  let mut tables := tables
  let mut position := segment.start
  match segment.marker with
  | 0xdb =>
    while position < segment.stop do
      let head := byteAt data position
      let wide := head >>> 4 != 0
      let mut table : FloatArray := ⟨.replicate 64 0⟩
      for k in [0:64] do
        let value := if wide then word16 data (position + 1 + 2 * k) else (byteAt data (position + 1 + k)).toNat
        table := table.set! (zigzag.get! k).toNat value.toFloat
      tables := { tables with quantizers := tables.quantizers.setIfInBounds (head &&& 15).toNat table }
      position := position + (if wide then 129 else 65)
  | 0xc4 =>
    while position < segment.stop do
      let head := byteAt data position
      let code := Code.read data (position + 1)
      let slot := (head &&& 15).toNat
      tables := if head >>> 4 == 0 then { tables with firstCodes := tables.firstCodes.setIfInBounds slot code }
        else { tables with otherCodes := tables.otherCodes.setIfInBounds slot code }
      position := position + 17 + code.symbols.size
  | 0xdd => tables := { tables with restart := word16 data position }
  | _ => pure ()
  return tables

/-! The inverse cosine transform follows Arai, Agui, and Nakajima, who leave a factor for each row and column to the
quantizers. The numbers that remain are √2, 2 cos (π/8), and 2 (cos (π/8) ∓ sin (π/8)). The steps are those of `jidctflt.c`: this
software is based in part on the work of the Independent JPEG Group. -/

def root : Float := 1.4142135623730951
def turn : Float := 1.8477590650225735
def turnBelow : Float := 1.0823922002923940
def turnAbove : Float := 2.6131259297527530

/-- The factors left to the quantizers, by row or column. -/
def factors : FloatArray :=
  ⟨.ofFn (n := 8) fun k => if k == 0 then 1 else root * (k.val.toFloat * 3.141592653589793 / 16).cos⟩

/-- Transforms the eight values that are `step` apart from `start` on. -/
@[inline] def transformLine (w : FloatArray) (start step : Nat) : FloatArray :=
  let v (i : Nat) := w.get! (start + i * step)
  let v₀ := v 0; let v₁ := v 1; let v₂ := v 2; let v₃ := v 3; let v₄ := v 4; let v₅ := v 5; let v₆ := v 6; let v₇ := v 7
  if v₁ == 0 && v₂ == 0 && v₃ == 0 && v₄ == 0 && v₅ == 0 && v₆ == 0 && v₇ == 0 then
    w.set! (start + step) v₀ |>.set! (start + 2 * step) v₀ |>.set! (start + 3 * step) v₀ |>.set! (start + 4 * step) v₀
      |>.set! (start + 5 * step) v₀ |>.set! (start + 6 * step) v₀ |>.set! (start + 7 * step) v₀
  else
    let a := v₂ + v₆
    let b := (v₂ - v₆) * root - a
    let e₀ := v₀ + v₄ + a
    let e₃ := v₀ + v₄ - a
    let e₁ := v₀ - v₄ + b
    let e₂ := v₀ - v₄ - b
    let c := v₁ + v₇
    let d := v₁ - v₇
    let f := v₅ + v₃
    let g := v₅ - v₃
    let z := (g + d) * turn
    let o₀ := c + f
    let o₁ := z - g * turnAbove - o₀
    let o₂ := (c - f) * root - o₁
    let o₃ := z - d * turnBelow - o₂
    w.set! start (e₀ + o₀) |>.set! (start + 7 * step) (e₀ - o₀)
      |>.set! (start + step) (e₁ + o₁) |>.set! (start + 6 * step) (e₁ - o₁)
      |>.set! (start + 2 * step) (e₂ + o₂) |>.set! (start + 5 * step) (e₂ - o₂)
      |>.set! (start + 3 * step) (e₃ + o₃) |>.set! (start + 4 * step) (e₃ - o₃)

/-- What to add to a value for the byte that it rounds to, since samples count from 128. -/
def middle : Float := 128.5

/-- Puts eight values into a row of samples. -/
@[inline] def putLine (w : FloatArray) (start target : Nat) (out : ByteArray) : ByteArray :=
  let byte (i : Nat) : UInt8 := (w.get! (start + i) + middle).toUInt8
  out.set! target (byte 0) |>.set! (target + 1) (byte 1) |>.set! (target + 2) (byte 2) |>.set! (target + 3) (byte 3)
    |>.set! (target + 4) (byte 4) |>.set! (target + 5) (byte 5) |>.set! (target + 6) (byte 6) |>.set! (target + 7) (byte 7)

/-- The samples of the component whose blocks start at a number, `8 * stride` to a row. -/
def samples (coefficients : ByteArray) (start stride rows : Nat) (quantizer : FloatArray) : ByteArray := Id.run do
  let quantizer := FloatArray.mk <| .ofFn (n := 64) fun i =>
    quantizer.get! i * factors.get! (i / 8) * factors.get! (i % 8) / 8
  let width := 8 * stride
  let mut out := zeros (width * 8 * rows)
  let mut work : FloatArray := ⟨.replicate 64 0⟩
  for row in [0:rows] do
    for column in [0:stride] do
      let base := 64 * (start + row * stride + column)
      for i in [0:64] do
        work := work.set! i ((getCoefficient coefficients (base + i)).toFloat * quantizer.get! i)
      for i in [0:8] do work := transformLine work i 8
      for i in [0:8] do work := transformLine work (8 * i) 1
      for i in [0:8] do
        out := putLine work (8 * i) ((row * 8 + i) * width + column * 8) out
  return out

/-- Puts `left` samples of a row into every `count`th byte from `target` on. A component with fewer samples than others, `across`
for each `widest` of theirs, has each of them count for several. -/
def spread (samples : ByteArray) (row across widest count left x target : Nat) (out : ByteArray) : ByteArray :=
  match left with
  | 0 => out
  | left + 1 =>
    let column := if across == widest then x else x * across / widest
    spread samples row across widest count left (x + 1) (target + count) (out.set! target (samples.get! (row + column)))

/-! How much red, green, and blue a colour difference adds. -/

def redOfRed : Float := 1.402
def greenOfBlue : Float := 0.344136286
def greenOfRed : Float := 0.714136286
def blueOfBlue : Float := 1.772

/-- Turns the luminance and colour differences that start each group of `count` bytes into red, green, and blue, or
into the amounts of ink that take these away. -/
def toPrimaries (count : Nat) (areInks : Bool) (left position : Nat) (data : ByteArray) : ByteArray :=
  match left with
  | 0 => data
  | left + 1 =>
    let luminance := (data.get! position).toFloat + 0.5
    let blue := (data.get! (position + 1)).toFloat - 128
    let red := (data.get! (position + 2)).toFloat - 128
    let turned (byte : UInt8) : UInt8 := if areInks then 255 - byte else byte
    toPrimaries count areInks left (position + count) <|
      data.set! position (turned (luminance + redOfRed * red).toUInt8)
        |>.set! (position + 1) (turned (luminance - greenOfBlue * blue - greenOfRed * red).toUInt8)
        |>.set! (position + 2) (turned (luminance + blueOfBlue * blue).toUInt8)

/-- Decoded samples, the components of each pixel together, rows from the top. -/
structure Samples where
  width : Nat
  height : Nat
  components : Nat
  data : ByteArray
deriving Inhabited

/-- Decodes a file. `transform` overrides whether the first three components are luminance and colour
differences, which otherwise follows from the file. -/
def decode (data : ByteArray) (transform : Option Nat := none) : Except String Samples := do
  let header ← readHeader data
  if header.bits != 8 then throw "a JPEG file whose samples are not 8 bits"
  let segments := segments data false
  if (segments.find? (isFrame ·.marker)).any (·.marker > 0xc2) then
    throw "a JPEG file coded in a way that is not supported"
  let count := header.components.size
  let blocks := header.blocksBefore count
  if blocks > 8 * data.size + 4096 then throw "a JPEG file that lacks most of its data"
  let (tables, coefficients) := segments.foldl (init := (({} : Tables), zeros (128 * blocks)))
    fun (tables, coefficients) segment =>
      if segment.marker == 0xda then (tables, readScan header tables data segment coefficients)
      else (tables.read data segment, coefficients)
  let mut out := zeros (header.width * header.height * count)
  for h : i in [0:count] do
    let component := header.components[i]
    let quantizer := tables.quantizers.getD component.quantizer .empty
    let quantizer := if quantizer.size == 64 then quantizer else ⟨.replicate 64 1⟩
    let stride := header.stride component
    let samples := samples coefficients (header.blocksBefore i) stride (header.rows component) quantizer
    for y in [0:header.height] do
      out := spread samples (y * component.down / header.tallest * (8 * stride)) component.across header.widest count
        header.width 0 (y * header.width * count + i) out
  let isTransformed : Bool := match transform.or header.adobe with
    | some transform => transform != 0
    | none => count == 3 && header.components.map (·.id) != #[82, 71, 66]
  return {
    width := header.width, height := header.height, components := count
    data := if isTransformed && count ≥ 3 then toPrimaries count (count == 4) (header.width * header.height) 0 out else out }

end Pdf.Jpeg
