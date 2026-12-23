import Std.Data.HashMap
import Pdf.Filter
import Pdf.WriteTrueType

/-! Files and fonts that tests put together by hand, and streams compressed in every way that PDF knows. -/

namespace Tests

open Pdf

/-- An object's number, and what stands between `obj` and `endobj`. -/
abbrev Part := Nat × ByteArray

def part (number : Nat) (body : String) : Part := (number, body.toUTF8)

def stream (number : Nat) (entries : String) (data : ByteArray) : Part :=
  (number, s!"<< /Length {data.size} {entries} >>\nstream\n".toUTF8 ++ data ++ "\nendstream".toUTF8)

def header : ByteArray := "%PDF-1.7\n".toUTF8

/-- Writes objects after what is already there, and returns where each of them starts. -/
def append (parts : Array Part) (out : ByteArray := header) : ByteArray × Array (Nat × Nat) :=
  parts.foldl (init := (out, #[])) fun (out, places) (number, body) =>
    (out ++ s!"{number} 0 obj\n".toUTF8 ++ body ++ "\nendobj\n".toUTF8, places.push (number, out.size))

/-- Ends a file with a cross-reference table of some objects. -/
def close (out : ByteArray) (places : Array (Nat × Nat)) (trailer : String := "") : ByteArray :=
  let row (number offset : Nat) : String := s!"{number} 1\n{"".pushn '0' (10 - (toString offset).length)}{offset} 00000 n \n"
  let rows := places.foldl (init := "") fun rows (number, offset) => rows ++ row number offset
  out ++ s!"xref\n0 1\n0000000000 65535 f \n{rows}trailer\n<< /Root 1 0 R /Size 1000 {trailer} >>\nstartxref\n{out.size}\n%%EOF\n".toUTF8

def fileOf (parts : Array Part) (trailer : String := "") : ByteArray :=
  let (out, places) := append parts
  close out places trailer

/-- The objects of a document whose pages are 300 points wide and high. Each has its content and the other entries of
its dictionary. -/
def book (pages : Array (String × String)) : Array Part :=
  let kids := (Array.range pages.size).foldl (init := "") fun kids index => s!"{kids} {10 + 2 * index} 0 R"
  #[part 1 "<< /Type /Catalog /Pages 2 0 R >>",
    part 2 s!"<< /Type /Pages /Kids [{kids}] /Count {pages.size} /MediaBox [0 0 300 300] >>"]
    ++ (pages.mapIdx fun index (content, entries) => #[
      part (10 + 2 * index) s!"<< /Type /Page /Parent 2 0 R /Contents {11 + 2 * index} 0 R {entries} >>",
      stream (11 + 2 * index) "" content.toUTF8]).flatten

/-- A TrueType font of straight lines, whose size is 1000 units. `letter` is the glyph for the letter A. -/
def lineFont (glyphs : Array (String × List (Int × Int))) (letter : Nat) : ByteArray :=
  let words (values : List Int) : ByteArray := values.foldl (init := .empty) fun out value => Builder.bigEndian (value % 65536).toNat 2 out
  let shape (points : List (Int × Int)) : ByteArray :=
    let steps (along : List Int) : List Int := (along.zip (0 :: along)).map fun (to, from_) => to - from_
    if points.isEmpty then .empty
    else words [1, 0, 0, 0, 0, points.length - 1, 0] ++ ⟨.replicate points.length 1⟩ ++ words (steps (points.map (·.1)) ++ steps (points.map (·.2)))
  let shapes := glyphs.map fun (_, points) => TrueType.padded (shape points)
  let places := (shapes.foldl (init := (#[0], 0)) fun (places, stop) shape => (places.push ((stop + shape.size : Nat) / 2 : Int), stop + shape.size)).1
  let names := glyphs.foldl (init := .empty) fun out (name, _) => out.push name.length.toUInt8 ++ name.toUTF8
  TrueType.assemble #[
    ("cmap", words [0, 1, 3, 1, 0, 12, 4, 32, 0, 4, 4, 1, 0, 65, -1, 0, 65, -1, letter - 65, 1, 0, 0]),
    ("glyf", shapes.foldl (· ++ ·) .empty),
    ("head", words [1, 0, 1, 0, 0, 0, 0x5F0F, 0x3CF5, 0, 1000] ++ zeros 16 ++ words [-10, -20, 900, 800, 0, 8, 2, 0, 0]),
    ("hhea", words [1, 0, 750, -250] ++ zeros 26 ++ words [1]),
    ("hmtx", words (1000 :: List.replicate glyphs.size 0)), ("loca", words places.toList),
    ("maxp", words [1, 0, glyphs.size] ++ zeros 26),
    ("name", words [0, 1, 18, 3, 1, 1033, 6, 14, 0] ++ "\x00L\x00i\x00n\x00e\x00 \x00U\x00p".toUTF8),
    ("post", words [2, 0, -12, 0] ++ zeros 24 ++ words (glyphs.size :: (List.range glyphs.size).map fun (index : Nat) => (258 + index : Int)) ++ names)]

/-! ## Compression -/

def hex (data : ByteArray) : ByteArray :=
  let digit (value : UInt8) : UInt8 := if value < 10 then 48 + value else 87 + value
  (data.foldl (init := ByteArray.empty) fun out byte => (out.push (digit (byte >>> 4))).push (digit (byte &&& 15))).push '>'.toUInt8

def ascii85 (data : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for start in [0:data.size:4] do
    let count := min 4 (data.size - start)
    let group := (List.range 4).foldl (init := 0) fun group index => group * 256 + (Syntax.byteAt data (start + index)).toNat
    if group == 0 && count == 4 then out := out.push 'z'.toUInt8
    else out := (List.range (count + 1)).foldl (init := out) fun out index => out.push (33 + group / 85 ^ (4 - index) % 85).toUInt8
  return out ++ "~>".toUTF8

/-- Runs of one byte, and stretches of bytes as they are. -/
def runLength (data : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut position := 0
  while position < data.size do
    let byte := data.get! position
    let stop := min data.size (position + 128)
    let run := Syntax.skipWhile (· == byte) (data.extract 0 stop) position - position
    if 2 < run then
      out := (out.push (257 - run).toUInt8).push byte
      position := position + run
    else
      let count := min 5 (data.size - position)
      out := out.push (count - 1).toUInt8 ++ data.extract position (position + count)
      position := position + count
  return out.push 128

/-- Puts numbers of so many bits one after another. -/
def packBits (values : Array (Nat × Nat)) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut held := 0
  let mut count := 0
  for (value, bits) in values do
    held := held * 2 ^ bits + value
    count := count + bits
    while 8 ≤ count do
      count := count - 8
      out := out.push (held / 2 ^ count).toUInt8
      held := held % 2 ^ count
  return if count == 0 then out else out.push (held * 2 ^ (8 - count)).toUInt8

/-- Compresses with LZW, starting a new table once the old one is full. Codes grow `early` entries before they
have to. -/
def lzw (data : ByteArray) (early : Nat) : ByteArray := Id.run do
  let mut table : Std.HashMap (Nat × UInt8) Nat := {}
  let mut codes := #[(256, 9)]
  let mut prior : Option Nat := none
  for byte in data.data do
    match prior with
    | none => prior := some byte.toNat
    | some code =>
      if let some longer := table[(code, byte)]? then prior := some longer
      else
        codes := codes.push (code, width table.size)
        table := table.insert (code, byte) (258 + table.size)
        prior := some byte.toNat
        if 4093 < 258 + table.size then
          codes := codes.push (256, width table.size)
          table := {}
  if let some code := prior then
    codes := codes.push (code, width table.size)
    codes := codes.push (257, width (table.size + 1))
  return packBits codes
where
  width (entries : Nat) : Nat := Filter.lzwWidth (257 + entries + early)

/-- Applies PNG's row filters in turn. -/
def pngFilters (data : ByteArray) (rowSize step : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for row in [0:data.size / rowSize] do
    let at_ (row index : Nat) (isThere : Bool) : UInt8 := if isThere then data.get! (row * rowSize + index) else 0
    let kind := row % 5
    out := out.push kind.toUInt8
    for index in [0:rowSize] do
      let left := at_ row (index - step) (step ≤ index)
      let up := at_ (row - 1) index (0 < row)
      let guess := match kind with
        | 0 => 0
        | 1 => left
        | 2 => up
        | 3 => ((left.toNat + up.toNat) / 2).toUInt8
        | _ => paeth left up (at_ (row - 1) (index - step) (0 < row && step ≤ index))
      out := out.push (data.get! (row * rowSize + index) - guess)
  return out

/-- Stores each sample of a row as its difference from the one a pixel before. -/
def tiffDifferences (samples : Array Nat) (columns colors bits : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let rowSize := columns * colors
  for row in [0:samples.size / rowSize] do
    let values := (Array.range rowSize).map fun index =>
      let sample := samples[row * rowSize + index]!
      let before := if index < colors then 0 else samples[row * rowSize + index - colors]!
      ((sample + 2 ^ bits - before) % 2 ^ bits, bits)
    out := out ++ packBits values
  return out

end Tests
