import Pdf.Fax
import Pdf.Inflate
import Pdf.Predict
import Pdf.Syntax

namespace Pdf.Filter

/-- Where the first block of a zlib stream starts. Some lack the header. -/
def flateStart (data : ByteArray) : Nat :=
  let first := Syntax.byteAt data 0
  let second := Syntax.byteAt data 1
  if first &&& 15 == 8 && (first.toNat * 256 + second.toNat) % 31 == 0 then 2 else 0

/-- Undoes `FlateDecode`, keeping whatever comes before any damage. -/
def flate (data : ByteArray) : ByteArray := (Flate.inflateFrom data (flateStart data)).out

def asciiHex (data : ByteArray) : ByteArray :=
  (Syntax.hexString data 0).1

/-- What a decoder made of some data, and where it stopped reading. -/
structure Decoded where
  out : ByteArray
  next : Nat
deriving Inhabited

/-- Undoes `ASCII85Decode`, starting at a byte of the data. -/
def ascii85From (data : ByteArray) (start : Nat) : Decoded :=
  go start 0 0 .empty
where
  /-- `group` holds the value of the `count` digits read since the last whole group. -/
  go (position : Nat) (group : UInt32) (count : Nat) (out : ByteArray) : Decoded :=
    if h : position < data.size then
      let byte := data[position]
      if byte == '~'.toUInt8 then
        { out := finish group count out, next := if Syntax.byteAt data (position + 1) == '>'.toUInt8 then position + 2 else position + 1 }
      else if byte == 'z'.toUInt8 && count == 0 then
        go (position + 1) 0 0 (out.push 0 |>.push 0 |>.push 0 |>.push 0)
      else if '!'.toUInt8 ≤ byte && byte ≤ 'u'.toUInt8 then
        let group := group * 85 + (byte - '!'.toUInt8).toUInt32
        if count == 4 then go (position + 1) 0 0 (bytesOf group 4 out)
        else go (position + 1) group (count + 1) out
      else go (position + 1) group count out
    else { out := finish group count out, next := position }
  termination_by data.size - position
  bytesOf (group : UInt32) (count : Nat) (out : ByteArray) : ByteArray :=
    count.fold (init := out) fun index _ out => out.push (group >>> (24 - 8 * index.toUInt32)).toUInt8
  finish (group : UInt32) (count : Nat) (out : ByteArray) : ByteArray :=
    if count < 2 then out
    else bytesOf ((5 - count).fold (init := group) fun _ _ group => group * 85 + 84) (count - 1) out

def ascii85 (data : ByteArray) : ByteArray := (ascii85From data 0).out

def runLengthFrom (data : ByteArray) (position : Nat) (out : ByteArray := .empty) : Decoded :=
  if h : position < data.size ∧ out.size ≤ Flate.mostOutput then
    let length := data[position].toNat
    if length < 128 then
      runLengthFrom data (position + length + 2) (out ++ data.extract (position + 1) (position + length + 2))
    else if length == 128 then { out, next := position + 1 }
    else
      runLengthFrom data (position + 2)
        (out ++ ⟨.replicate (257 - length) (Syntax.byteAt data (position + 1))⟩)
  else { out, next := position }
termination_by data.size - position

def runLength (data : ByteArray) : ByteArray := (runLengthFrom data 0).out

def lzwWidth (entries : Nat) : Nat :=
  if entries < 512 then 9 else if entries < 1024 then 10 else if entries < 2048 then 11 else 12

/-- Undoes `LZWDecode`. Each code stands for a stretch of what is already in `out`, so the table keeps
where each stretch starts and how long it is. `early` is 1 when codes grow one entry early. -/
def lzwFrom (data : ByteArray) (start : Nat) (early : Nat := 1) : Decoded :=
  go (8 * start) #[] none .empty
where
  /-- Positions are counted in bits. -/
  stop (position : Nat) (out : ByteArray) : Decoded := { out, next := (position + 7) / 8 }
  go (position : Nat) (table : Array (Nat × Nat)) (previous : Option (Nat × Nat)) (out : ByteArray) : Decoded :=
    let width := lzwWidth (258 + table.size + early)
    let next := position + width
    if position < next ∧ next ≤ data.size * 8 then
      let index := position / 8
      let word := (Syntax.byteAt data index).toNat <<< 16 ||| (Syntax.byteAt data (index + 1)).toNat <<< 8
        ||| (Syntax.byteAt data (index + 2)).toNat
      let code := (word >>> (24 - width - position % 8)) % 2 ^ width
      if code == 257 then stop next out
      else if code == 256 then go next #[] none out
      else
        let grown := match previous with
          | some (start, length) => if table.size < 3838 then table.push (start, length + 1) else table
          | none => table
        if code < 256 then go next grown (some (out.size, 1)) (out.push code.toUInt8)
        else match grown[code - 258]? with
          | some (start, length) =>
            if out.size > Flate.mostOutput then stop next out
            else go next grown (some (out.size, length)) (Flate.copyBack out start length)
          | none => stop next out
    else stop position out
  termination_by data.size * 8 - position
  decreasing_by
    all_goals
      have advances := ‹position < _ ∧ _›
      exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advances.1 advances.2) advances.1

def lzw (data : ByteArray) (early : Nat := 1) : ByteArray := (lzwFrom data 0 early).out

structure Parameters where
  predictor : Nat := 1
  colors : Nat := 1
  bits : Nat := 8
  columns : Nat := 1
  early : Nat := 1
  fax : Fax.Parameters := {}
deriving Inhabited

namespace Parameters

/-- Bytes in each of the rows that a predictor has gone through. -/
def rowSize (parameters : Parameters) : Nat := (parameters.columns * parameters.colors * parameters.bits + 7) / 8

/-- Bytes in a whole pixel, for PNG's filters. -/
def step (parameters : Parameters) : Nat := max 1 (parameters.colors * parameters.bits / 8)

def undo (parameters : Parameters) (data : ByteArray) : ByteArray :=
  let { predictor, colors, bits, columns, .. } := parameters
  if predictor < 2 then data
  else if predictor == 2 then undoTiff data columns colors bits
  else unfilter data (min data.size parameters.rowSize) parameters.step

end Parameters

/-- Undoes the filter called `name`, if it is one that gives plain bytes. -/
def undo? (name : String) (parameters : Parameters) (data : ByteArray) : Option ByteArray :=
  match name with
  | "FlateDecode" | "Fl" => some (parameters.undo (flate data))
  | "LZWDecode" | "LZW" => some (parameters.undo (lzw data parameters.early))
  | "ASCIIHexDecode" | "AHx" => some (asciiHex data)
  | "ASCII85Decode" | "A85" => some (ascii85 data)
  | "RunLengthDecode" | "RL" => some (runLength data)
  | "CCITTFaxDecode" | "CCF" => some (Fax.decode data 0 parameters.fax Flate.mostOutput).1
  | "Crypt" => some data
  | _ => none

end Pdf.Filter
