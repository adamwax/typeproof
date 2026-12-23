import Pdf.Builder
import Pdf.Checksum
import Pdf.Png

/-! BMP images, which XeTeX takes, too. PDF has no filter for them, so they become PNG images first. Numbers have their low byte
first, and rows start at the bottom. -/

namespace Pdf.Bmp

open Syntax (byteAt)

structure Header where
  width : Nat
  height : Nat
  /-- Whether the first row is that at the top. -/
  isTopDown : Bool := false
  /-- Bits for each pixel. -/
  bits : Nat
  /-- Whether the pixels come in runs. -/
  isPacked : Bool := false
  /-- Pixels per metre, across and down, or 0 where the file does not say. -/
  density : Nat × Nat := (0, 0)
  /-- Red, green and blue for each entry. -/
  palette : ByteArray
  /-- Where the pixels start. -/
  start : Nat
deriving Inhabited

/-- Reads the start of a file, if it is a BMP image of a kind that is in use. -/
def header? (data : ByteArray) : Option Header := do
  let number (position size : Nat) : Nat :=
    size.fold (init := 0) fun index _ value => value + (byteAt data (position + index)).toNat * 256 ^ index
  guard (data.extract 0 2 == "BM".toUTF8)
  let size := number 14 4
  /- The oldest header is shorter, and so are the entries of its palette. -/
  let isOld := size == 12
  let bits := if isOld then number 24 2 else number 28 2
  let packing := if isOld then 0 else number 30 4
  guard ((isOld || size ≥ 40) && [1, 4, 8, 24].contains bits)
  guard (packing == 0 || packing == 1 && bits == 8 || packing == 2 && bits == 4)
  let entrySize := if isOld then 3 else 4
  let used := if isOld then 0 else number 46 4
  let count := if bits == 24 then 0 else if used == 0 then 2 ^ bits else min used (2 ^ bits)
  let palette := count.fold (init := ByteArray.empty) fun index _ out =>
    let entry := 14 + size + entrySize * index
    ((out.push (byteAt data (entry + 2))).push (byteAt data (entry + 1))).push (byteAt data entry)
  let isTopDown := !isOld && number 22 4 ≥ 2 ^ 31
  let header : Header := {
    width := if isOld then number 18 2 else number 18 4
    height := if isOld then number 20 2 else if isTopDown then 2 ^ 32 - number 22 4 else number 22 4
    isTopDown, bits, isPacked := packing != 0
    density := if isOld then (0, 0) else (number 38 4, number 42 4)
    palette, start := number 10 4 }
  guard (header.width > 0 && header.height > 0)
  return header

/-- Unpacks runs of pixels to one byte for each pixel. A run has a count and a color, and 0 comes before all else. -/
private def unpacked (data : ByteArray) (header : Header) : ByteArray := Id.run do
  let { width, height, bits, start, .. } := header
  let mut pixels := zeros (width * height)
  let mut position := start
  let mut column := 0
  let mut row := 0
  while position + 1 < data.size do
    let count := (byteAt data position).toNat
    let code := (byteAt data (position + 1)).toNat
    let isRun := count > 0
    position := position + 2
    if !isRun && code == 0 then (column, row) := (0, row + 1)
    else if !isRun && code == 1 then return pixels
    else if !isRun && code == 2 then
      column := column + (byteAt data position).toNat
      row := row + (byteAt data (position + 1)).toNat
      position := position + 2
    else
      let count := if isRun then count else code
      for k in [0:count] do
        let byte := if isRun then code.toUInt8 else byteAt data (position + k * bits / 8)
        let color := if bits == 8 then byte else if k % 2 == 0 then byte >>> 4 else byte &&& 15
        if column + k < width && row < height then pixels := pixels.set! (row * width + column + k) color
      column := column + count
      if !isRun then position := position + (count * bits + 15) / 16 * 2
  return pixels

private def chunk (type : String) (content : ByteArray) : ByteArray :=
  let named := type.toUTF8 ++ content
  Builder.bigEndian (crc32 named).toNat 4 (Builder.bigEndian content.size 4 .empty ++ named)

/-- Turns a BMP image into a PNG image. -/
def toPng? (data : ByteArray) : Option ByteArray := do
  let header ← header? data
  let { width, height, isTopDown, isPacked, density, palette, .. } := header
  guard (width * height ≤ 256 * data.size + 2 ^ 20)
  let (data, start, bits, stride) := if isPacked then (unpacked data header, 0, 8, width)
    else (data, header.start, header.bits, (width * header.bits + 31) / 32 * 4)
  let rows := height.fold (init := ByteArray.empty) fun index _ out =>
    let start := start + stride * if isTopDown then index else height - 1 - index
    let out := out.push 0
    if bits == 24 then
      width.fold (init := out) fun column _ out =>
        let pixel := start + 3 * column
        ((out.push (byteAt data (pixel + 2))).push (byteAt data (pixel + 1))).push (byteAt data pixel)
    else out ++ data.extract start (start + (width * bits + 7) / 8)
  let kind : ByteArray := if bits == 24 then ⟨#[8, 2, 0, 0, 0]⟩ else ⟨#[bits.toUInt8, 3, 0, 0, 0]⟩
  let pair (first second : Nat) : ByteArray := Builder.bigEndian second 4 (Builder.bigEndian first 4 .empty)
  return Png.signature ++ chunk "IHDR" (pair width height ++ kind)
    ++ chunk "pHYs" ((pair density.1 density.2).push 1)
    ++ (if bits == 24 then .empty else chunk "PLTE" palette)
    ++ chunk "IDAT" (compress rows) ++ chunk "IEND" .empty

end Pdf.Bmp
