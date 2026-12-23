/-!
Pascal's conversions between reals, integers, and text, as Knuth's programs use them.
-/

namespace Font.Pascal

/-- `round(x)`: the nearest integer, halves going away from zero. -/
def round (x : Float) : Int :=
  x.round.toInt64.toInt

/-- `trunc(x)` -/
def trunc (x : Float) : Int :=
  x.toInt64.toInt

/-- The magnitude of a finite `x` times `10 ^ decimals`, rounded to an integer, halves going to even. -/
private def scaledMagnitude (x : Float) (decimals : Nat) : Nat :=
  let bits := x.toBits.toNat
  let biased := bits / 2 ^ 52 % 2 ^ 11
  let fraction := bits % 2 ^ 52
  let mantissa := if biased == 0 then fraction else fraction + 2 ^ 52
  let exponent := max biased 1
  let numerator := mantissa * 10 ^ decimals * 2 ^ (exponent - 1075)
  let denominator := 2 ^ (1075 - exponent)
  let quotient := numerator / denominator
  let doubled := 2 * (numerator % denominator)
  if doubled > denominator || (doubled == denominator && quotient % 2 == 1) then quotient + 1 else quotient

/-- What `write(x:width:decimals)` prints. -/
def showReal (x : Float) (width decimals : Nat) : String :=
  let digits := toString (scaledMagnitude x decimals)
  let digits := "".pushn '0' (decimals + 1 - digits.length) ++ digits
  let split := digits.length - decimals
  let point := if decimals == 0 then "" else "."
  let sign := if x < 0 then "-" else ""
  let text := sign ++ (digits.take split).toString ++ point ++ (digits.drop split).toString
  "".pushn ' ' (width - text.length) ++ text

end Font.Pascal
