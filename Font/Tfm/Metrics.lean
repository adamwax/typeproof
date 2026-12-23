import Pdf.Syntax

/-! The metrics in a TFM file, for those who only read them. -/

namespace Font

/-- Dimensions of a character. They are multiples of the design size, counted in units of 2⁻²⁰. -/
structure CharMetrics where
  width : Int
  height : Int
  depth : Int
  italic : Int
deriving Repr, BEq, Inhabited

structure Metrics where
  checkSum : Nat
  /-- In points, counted in units of 2⁻²⁰. -/
  designSize : Int
  /-- The characters by their codes. -/
  characters : Array (Option CharMetrics)
  /-- What TeX calls `\fontdimen1` and so on, in the same units as the characters. -/
  parameters : Array Int
deriving Inhabited

def Metrics.parse (tfm : ByteArray) : Except String Metrics := do
  let byte (position : Nat) : Nat := (Pdf.Syntax.byteAt tfm position).toNat
  let half (position : Nat) : Nat := 256 * byte position + byte (position + 1)
  let unsigned (index : Nat) : Nat := 65536 * half (4 * index) + half (4 * index + 2)
  let signed (index : Nat) : Int :=
    let value := unsigned index
    if value < 2 ^ 31 then value else (value : Int) - 2 ^ 32
  let size (i : Nat) : Nat := half (2 * i)
  let first := size 2
  let last := size 3
  let info := 6 + size 1
  let widths := info + (last + 1 - first)
  let heights := widths + size 4
  let depths := heights + size 5
  let italics := depths + size 6
  let parameters := italics + size 7 + size 8 + size 9 + size 10
  if size 1 < 2 || last > 255 || size 0 != parameters + size 11 || tfm.size < 4 * size 0 then
    throw "the TFM file is damaged"
  let character (code : Nat) : Option CharMetrics :=
    let position := 4 * (info + (code - first))
    if code < first || last < code || byte position == 0 then none
    else some {
      width := signed (widths + byte position)
      height := signed (heights + byte (position + 1) / 16)
      depth := signed (depths + byte (position + 1) % 16)
      italic := signed (italics + byte (position + 2) / 4) }
  return {
    checkSum := unsigned 6
    designSize := signed 7
    characters := (Array.range 256).map character
    parameters := (Array.range (size 11)).map fun i => signed (parameters + i) }

end Font
