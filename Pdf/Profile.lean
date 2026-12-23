import Pdf.Bytes

/-! ICC profiles that describe colours by curves and a matrix, as those of screens and cameras do. -/

namespace Pdf

/-- What a profile says of its colours. -/
structure Profile where
  /-- How much light each component stands for, at 256 places from none of it to all. -/
  curves : Array FloatArray
  /-- The X, Y, and Z that each component adds in full, beside the white of D50. -/
  matrix : Array Float

namespace Profile

def fixed (data : ByteArray) (position : Nat) : Float :=
  (Float.ofInt (signed16 data position)) + (word16 data (position + 2)).toFloat / 65536

/-- Samples a curve at 256 places. -/
def sample (curve : Float → Float) : FloatArray :=
  Nat.fold 256 (init := .emptyWithCapacity 256) fun index _ out => out.push (max 0 (min 1 (curve (index.toFloat / 255))))

def curve? (data : ByteArray) (start : Nat) : Option FloatArray :=
  if Syntax.startsWith data start "curv" then
    match word32 data (start + 8) with
    | 0 => some (sample id)
    | 1 => some (sample (·.pow ((word16 data (start + 12)).toFloat / 256)))
    | count => some <| sample fun x =>
      let place := x * (count - 1).toFloat
      let index := place.floor.toUInt64.toNat
      let value (index : Nat) : Float := (word16 data (start + 12 + 2 * min index (count - 1))).toFloat / 65535
      value index + (place - place.floor) * (value (index + 1) - value index)
  else if Syntax.startsWith data start "para" then
    let part (index : Nat) : Float := fixed data (start + 12 + 4 * index)
    let (gamma, a, b) := (part 0, part 1, part 2)
    let power (x : Float) : Float := (max 0 (a * x + b)).pow gamma
    match word16 data (start + 8) with
    | 0 => some (sample (·.pow gamma))
    | 1 => some (sample power)
    | 2 => some (sample fun x => power x + part 3)
    | 3 => some (sample fun x => if x < part 4 then part 3 * x else power x)
    | 4 => some (sample fun x => if x < part 4 then part 3 * x + part 6 else power x + part 5)
    | _ => none
  else none

/-- Reads a profile of grey or of red, green, and blue, unless it is one that needs tables in several dimensions. -/
def ofBytes? (data : ByteArray) : Option Profile := do
  let tag? (name : String) : Option Nat :=
    (List.range (min 100 (word32 data 128))).findSome? fun index =>
      if Syntax.startsWith data (132 + 12 * index) name then some (word32 data (136 + 12 * index)) else none
  if !Syntax.startsWith data 20 "XYZ " then none
  else if Syntax.startsWith data 16 "GRAY" then
    return { curves := #[← curve? data (← tag? "kTRC")], matrix := #[0.9642, 1, 0.8249] }
  else if Syntax.startsWith data 16 "RGB " then
    let curves ← #["rTRC", "gTRC", "bTRC"].mapM fun name => do curve? data (← tag? name)
    let columns ← #["rXYZ", "gXYZ", "bXYZ"].mapM fun name => do
      let start ← tag? name
      return #[fixed data (start + 8), fixed data (start + 12), fixed data (start + 16)]
    return { curves, matrix := columns.flatten }
  else none

end Profile

end Pdf
