import Pdf.Bytes

namespace Pdf

/-- PNG's Paeth predictor: whichever neighbour is closest to `left + up - corner`. -/
@[inline] def paeth (left up corner : UInt8) : UInt8 :=
  let distance (a b : UInt16) : UInt16 := if a < b then b - a else a - b
  let toLeft := distance up.toUInt16 corner.toUInt16
  let toUp := distance left.toUInt16 corner.toUInt16
  let toCorner := distance (left.toUInt16 + up.toUInt16) (2 * corner.toUInt16)
  if toLeft ≤ toUp && toLeft ≤ toCorner then left else if toUp ≤ toCorner then up else corner

/-- Adds a guess to each of `count` bytes. Guesses are made from the bytes before, which have theirs already. -/
@[specialize] def addGuesses (guess : ByteArray → USize → UInt8) (rows : ByteArray) (index : USize) : (count : Nat) → ByteArray
  | 0 => rows
  | count + 1 =>
    let byte := quickGet rows index + guess rows index
    addGuesses guess (quickSet rows index byte) (index + 1) count

/-- Undoes one of PNG's filters on a row, below which there may be others. `step` is the number of bytes in a whole pixel. -/
def unfilterRow (kind : UInt8) (rows : ByteArray) (start rowSize step : Nat) : ByteArray :=
  let first := min step rowSize
  let next := (start + first).toUSize
  let rest := rowSize - first
  let start := start.toUSize
  let rowSize_ := rowSize.toUSize
  let step := step.toUSize
  let left (rows : ByteArray) (index : USize) : UInt8 := quickGet rows (index - step)
  let up (rows : ByteArray) (index : USize) : UInt8 := quickGet rows (index - rowSize_)
  match kind with
  | 1 => addGuesses left rows next rest
  | 2 => addGuesses up rows start rowSize
  | 3 =>
    let rows := addGuesses (fun rows index => up rows index >>> 1) rows start first
    addGuesses (fun rows index => (((left rows index).toUInt16 + (up rows index).toUInt16) >>> 1).toUInt8) rows next rest
  | 4 =>
    let rows := addGuesses up rows start first
    addGuesses (fun rows index => paeth (left rows index) (up rows index) (left rows (index - rowSize_))) rows next rest
  | _ => rows

/-- Undoes PNG's filters on rows of a filter byte and `rowSize` bytes, and appends them to `above`, which has the row before
them if there is one. A last row that is cut short is filled with zeros. -/
def unfilter (data : ByteArray) (rowSize step : Nat) (above : ByteArray := .empty) : ByteArray := Id.run do
  let rows := (data.size + rowSize) / (rowSize + 1)
  let missing := rows * (rowSize + 1) - data.size
  let data := if missing == 0 then data else data ++ zeros missing
  let mut out := ByteArray.emptyWithCapacity (above.size + rows * rowSize) ++ above
  for row in [0:rows] do
    let start := row * (rowSize + 1)
    let place := out.size
    out := unfilterRow (data.get! start) (data.copySlice (start + 1) out place rowSize false) place rowSize step
  return out

/-- Undoes TIFF's predictor, which stores each sample as its difference from the one to its left. -/
def undoTiff (data : ByteArray) (columns colors bits : Nat) : ByteArray := Id.run do
  let rowSize := (columns * colors * bits + 7) / 8
  if rowSize == 0 then return data
  let mut out := data
  for row in [0:data.size / rowSize] do
    let start := row * rowSize
    if bits == 8 then
      out := addGuesses (fun rows index => quickGet rows (index - colors.toUSize)) out (start + colors).toUSize (rowSize - colors)
    else if bits == 16 then
      for index in [2 * colors:rowSize:2] do
        let read (at_ : Nat) : UInt16 := (out.get! at_).toUInt16 <<< 8 ||| (out.get! (at_ + 1)).toUInt16
        let sum := read (start + index) + read (start + index - 2 * colors)
        out := out.set! (start + index) (sum >>> 8).toUInt8 |>.set! (start + index + 1) sum.toUInt8
    else
      let mask : UInt8 := (1 <<< bits.toUInt8) - 1
      let place (sample : Nat) : Nat × UInt8 :=
        (start + sample * bits / 8, (8 - bits - sample * bits % 8).toUInt8)
      for sample in [colors:columns * colors] do
        let (index, shift) := place sample
        let (before, beforeShift) := place (sample - colors)
        let sum := (out.get! index >>> shift) + (out.get! before >>> beforeShift)
        out := out.set! index ((out.get! index &&& ~~~(mask <<< shift)) ||| (sum &&& mask) <<< shift)
  return out

end Pdf
