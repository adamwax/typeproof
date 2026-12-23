import Pdf.Bytes

/-! Making pictures smaller: each pixel of the small one is the average of a box of pixels. -/

namespace Pdf.Shrink

/-- The most pixels across or down that can become one. The sums below have room for twice as many in a box. -/
def mostAcross : Nat := 64

/-- Adds up a number for each of some pixels that stand side by side. -/
@[specialize] def addRow (value : USize → UInt64) (pixel : USize) (sum : UInt64) : (count : Nat) → UInt64
  | 0 => sum
  | count + 1 => addRow value (pixel + 1) (sum + value pixel) count

/-- Adds up a number for each pixel of a box, given how many pixels each row has. -/
@[specialize] def addBox (value : USize → UInt64) (width pixel : USize) (across : Nat) (sum : UInt64) : (down : Nat) → UInt64
  | 0 => sum
  | down + 1 => addBox value width (pixel + width) across (addRow value pixel sum across) down

/-- Makes a pixel for each box in a row of them. The last box is narrower if `left` pixels do not fill all. -/
@[specialize] def shrinkRow (make : (pixel : USize) → (across : Nat) → ByteArray → ByteArray) (across left : Nat) (pixel : USize)
    (out : ByteArray) : (boxes : Nat) → ByteArray
  | 0 => out
  | boxes + 1 => shrinkRow make across (left - across) (pixel + across.toUSize) (make pixel (min across left) out) boxes

/-- Goes through rows of pixels in boxes, whose pixels `make` appends. It is given the first pixel of a box and its size. -/
@[specialize] def shrink (width rows across down : Nat)
    (make : (pixel : USize) → (across down : Nat) → ByteArray → ByteArray) (out : ByteArray) : ByteArray :=
  ((rows + down - 1) / down).fold (init := out) fun row _ out =>
    let tall := min down (rows - row * down)
    shrinkRow (fun pixel across out => make pixel across tall out) across width (row * down * width).toUSize out
      ((width + across - 1) / across)

/-- Red, green, and blue of a pixel, with 21 bits for each. -/
@[inline] private def color (colors : ByteArray) (pixel : USize) : UInt64 :=
  let place := 3 * pixel
  (quickGet colors place).toUInt64 <<< 42 ||| (quickGet colors (place + 1)).toUInt64 <<< 21 ||| (quickGet colors (place + 2)).toUInt64

/-- Appends opaque pixels, given the red, green, and blue of some rows. -/
def colors (colors : ByteArray) (width rows across down : Nat) (out : ByteArray) : ByteArray :=
  if across * down == 1 then plain 0 out (width * rows)
  else shrink width rows across down (out := out) fun pixel across down out =>
    let area := (across * down).toUInt64
    let half := area / 2
    let sum := addBox (color colors) width.toUSize pixel across (half <<< 42 ||| half <<< 21 ||| half) down
    out.push ((sum >>> 42) / area).toUInt8 |>.push ((sum >>> 21 &&& 0x1fffff) / area).toUInt8
      |>.push ((sum &&& 0x1fffff) / area).toUInt8 |>.push 255
where
  plain (place : USize) (out : ByteArray) : (pixels : Nat) → ByteArray
    | 0 => out
    | pixels + 1 =>
      plain (place + 3) (out.push (quickGet colors place) |>.push (quickGet colors (place + 1))
        |>.push (quickGet colors (place + 2)) |>.push 255) pixels

/-- Appends pixels, given red, green, and blue of some rows, and how opaque each pixel is. The color of a clear one does not count. -/
def withOpacity (colors opacity : ByteArray) (width rows across down : Nat) (out : ByteArray) : ByteArray :=
  if across * down == 1 then plain 0 out (width * rows)
  else shrink width rows across down (out := out) fun pixel across down out =>
    let redGreen (pixel : USize) : UInt64 :=
      ((quickGet colors (3 * pixel)).toUInt64 <<< 32 ||| (quickGet colors (3 * pixel + 1)).toUInt64) * (quickGet opacity pixel).toUInt64
    let blueOpacity (pixel : USize) : UInt64 :=
      ((quickGet colors (3 * pixel + 2)).toUInt64 <<< 32 ||| 1) * (quickGet opacity pixel).toUInt64
    let sum := addBox blueOpacity width.toUSize pixel across 0 down
    let total := sum &&& 0xffffffff
    if total == 0 then out.push 0 |>.push 0 |>.push 0 |>.push 0
    else
      let half := total / 2
      let sum' := addBox redGreen width.toUSize pixel across 0 down
      let area := (across * down).toUInt64
      out.push (((sum' >>> 32) + half) / total).toUInt8 |>.push (((sum' &&& 0xffffffff) + half) / total).toUInt8
        |>.push (((sum >>> 32) + half) / total).toUInt8 |>.push ((total + area / 2) / area).toUInt8
where
  plain (pixel : USize) (out : ByteArray) : (pixels : Nat) → ByteArray
    | 0 => out
    | pixels + 1 =>
      let place := 3 * pixel
      plain (pixel + 1) (out.push (quickGet colors place) |>.push (quickGet colors (place + 1))
        |>.push (quickGet colors (place + 2)) |>.push (quickGet opacity pixel)) pixels

/-- Appends one byte for each box, given one for each pixel. -/
def levels (data : ByteArray) (width rows across down : Nat) (out : ByteArray) : ByteArray :=
  if across * down == 1 then out ++ data
  else shrink width rows across down (out := out) fun pixel across down out =>
    let area := (across * down).toUInt64
    out.push (addBox (fun pixel => (quickGet data pixel).toUInt64) width.toUSize pixel across (area / 2) down / area).toUInt8

end Pdf.Shrink
