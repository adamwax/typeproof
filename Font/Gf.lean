import Font.Tfm.Metrics
import Pdf.Bytes

/-! Fonts made of pixels, in the GF files that Metafont writes. `mf.web` describes them in §1142–§1149. -/

namespace Font

open Pdf (word32)
open Pdf.Syntax (byteAt)

/-- The picture of a character, without white edges. It has no pixels if the character is blank. -/
structure Bitmap where
  /-- How many pixels the left edge is to the right of the character's reference point, and the lower edge above it. -/
  left : Int := 0
  bottom : Int := 0
  width : Nat := 0
  height : Nat := 0
  /-- The rows from the top. Each one starts with a new byte, and 1 stands for black. -/
  rows : ByteArray := .empty
deriving BEq, Inhabited

/-- The pictures of a font at one resolution. -/
structure Gf where
  file : ByteArray
  /-- Where in the file the picture of each character starts, by their codes. -/
  places : Array (Option Nat)
deriving Inhabited

/-- Black pixels side by side. -/
private structure Run where
  row : Int
  column : Int
  length : Nat

/-- A number of so many bytes, the high one first. -/
private def natural (data : ByteArray) (position count : Nat) : Nat :=
  count.fold (init := 0) fun index _ value => 256 * value + (byteAt data (position + index)).toNat

private def signed32 (data : ByteArray) (position : Nat) : Int :=
  let value := word32 data position
  if value < 2 ^ 31 then value else (value : Int) - 2 ^ 32

namespace Gf

/-- Reads the end of a GF file, which says where everything is. -/
def parse (file : ByteArray) : Except String Gf := do
  let byte (position : Nat) : Nat := (byteAt file position).toNat
  let mut last := file.size - 1
  while last > 0 && byte last == 223 do last := last - 1
  if last < 5 || byte last != 131 || byte (last - 5) != 249 then throw "the file of pictures has no end"
  let mut position := word32 file (last - 4) + 37
  let mut places := Array.replicate 256 none
  repeat
    let size ← match byte position with
      | 245 => pure 18
      | 246 => pure 11
      | 249 => break
      | _ => throw "the file of pictures is damaged"
    places := places.set! (byte (position + 1)) (some (word32 file (position + size - 4)))
    position := position + size
  return { file, places }

/-- The black pixels of the picture that starts at a place in the file. -/
private def runs (file : ByteArray) (start : Nat) : Array Run := Id.run do
  let number (offset : Nat) : Int := (byteAt file (start + offset)).toNat
  let (left, top, size) := if number 0 == 68 then (number 3 - number 2, number 5, 6)
    else (signed32 file (start + 9), signed32 file (start + 21), 25)
  let mut position := start + size
  let mut (row, column, isBlack) := (top, left, false)
  let mut found := #[]
  while position < file.size do
    let command := (byteAt file position).toNat
    position := position + 1
    if command < 67 then
      let size := command - 63
      let length := if command < 64 then command else natural file position size
      if isBlack && length > 0 then found := found.push { row, column, length }
      (column, isBlack, position) := (column + length, !isBlack, position + size)
    else if command < 70 then break
    else if command < 74 then
      let size := command - 70
      (row, column, isBlack, position) := (row - natural file position size - 1, left, false, position + size)
    else if command < 239 then (row, column, isBlack) := (row - 1, left + (command - 74 : Nat), true)
    else if command < 243 then
      let size := command - 238
      position := position + size + natural file position size
    else if command < 244 then position := position + 4
  return found

/-- Makes pixels black, in a row whose first byte is at `start`. -/
private def blacken (rows : ByteArray) (start column length : Nat) : ByteArray := Id.run do
  let stop := column + length
  let mut rows := rows
  for index in [column / 8:(stop + 7) / 8] do
    let first := (column - 8 * index).toUInt8
    let after := (8 * (index + 1) - stop).toUInt8
    rows := rows.set! (start + index) (rows.get! (start + index) ||| (0xff >>> first &&& 0xff <<< after))
  return rows

/-- The picture of a character. It is blank if the font has none for it. -/
def picture (font : Gf) (code : Nat) : Bitmap := Id.run do
  let some start := font.places.getD code none | return {}
  let runs := runs font.file start
  let some first := runs[0]? | return {}
  let bottom := (runs.back?.getD first).row
  let left := runs.foldl (min · ·.column) first.column
  let right := runs.foldl (fun (right : Int) { column, length, .. } => max right (column + length)) left
  let (width, height) := ((right - left).toNat, (first.row - bottom).toNat + 1)
  let rowSize := (width + 7) / 8
  let rows := runs.foldl (init := Pdf.zeros (height * rowSize)) fun rows { row, column, length } =>
    blacken rows ((first.row - row).toNat * rowSize) (column - left).toNat length
  return { left, bottom, width, height, rows }

end Gf

/-- A font made of pixels, for text of a single size. -/
structure BitmapFont where
  metrics : Metrics
  /-- In TeX's scaled points. -/
  size : Int
  /-- How many pixels an inch has. -/
  resolution : Nat
  pictures : Gf
  /-- What is wrong with them, if anything. -/
  complaint? : Option String := none
deriving Inhabited

end Font
