import Mf.Errors

/-!
# Arithmetic with scaled numbers and fractions (§95–§119)

`mf.web` multiplies and divides bit by bit, because not every computer of its time had integers of 64 bits. The results
here are the same.
-/

namespace Mf

open Tex

/-- §96. Half of `x`, rounded towards zero. -/
@[inline] def half (x : Int32) : Int32 := x / 2

/-- §129. 2ᵏ -/
@[inline] def twoToThe (k : Int32) : Int32 := ⟨1 <<< k.toUInt32⟩

/-- §99. Reports that an arithmetic error has occurred since the last call, if there was one. -/
def checkArith : Proc Unit := proc do
  if ← arithError.get then
    printErr "Arithmetic overflow"
    help #["Uh, oh. A little while ago one of the quantities that I was",
      "computing got too large, so I'm afraid your answers will be",
      "somewhat askew. You'll probably have to adopt different",
      "tactics next time. But I shall try to carry on anyway."]
    error
    arithError.set false

/-- The number that is nearest to a result, and `arithError` if it is another one. -/
@[inline] private def fit (x : Int64) : MfM Int32 := do
  if x > elGordo.toInt64 then
    arithError.set true
    return elGordo
  else if x < -elGordo.toInt64 then
    arithError.set true
    return -elGordo
  else return x.toInt32

/-- §100. `x + y`, unless that is too large. -/
def slowAdd (x y : Int32) : Proc Int32 := proc do fit (x.toInt64 + y.toInt64)

/-- §102. The number whose first `k` decimals are in `dig`. -/
def roundDecimals (k : Int32) : Proc Scaled := proc do
  let mut a := 0
  for j in downTo (k - 1) 0 do a := (a + (← dig.get j) * two) / 10
  return half (a + 1)

/-- `p / q` in units of 2⁻ᵏ, rounded to the nearest integer. Half units go away from zero. -/
@[inline] private def divide (p q : Int32) (k : Int64) : MfM Int32 := do
  let (p', q') := (p.toInt64.abs, q.toInt64.abs)
  let size := (2 * (p' <<< k) + q') / (2 * q')
  fit (if xor (p < 0) (q <= 0) then -size else size)

/-- `q * f` for an `f` in units of 2⁻ᵏ, rounded to the nearest integer. Half units go away from zero. -/
@[inline] private def multiply (q f : Int32) (k : Int64) : MfM Int32 := do
  let product := q.toInt64 * f.toInt64
  let size := (product.abs + (1 <<< (k - 1))) >>> k
  fit (if product < 0 then -size else size)

/-- §107. `p / q` as a fraction. -/
def makeFraction (p q : Int32) : Proc Fraction := proc do divide p q 28
/-- §109. `q` times the fraction `f`. -/
def takeFraction (q : Int32) (f : Fraction) : Proc Int32 := proc do multiply q f 28
/-- §112. `q` times the scaled number `f`. -/
def takeScaled (q : Int32) (f : Scaled) : Proc Int32 := proc do multiply q f 16
/-- §114. `p / q` as a scaled number. -/
def makeScaled (p q : Int32) : Proc Scaled := proc do divide p q 16

/-- §116. The velocity function of John Hobby, over three times the tension `t`, for angles with the given sines and
cosines. -/
def velocity (st ct sf cf : Fraction) (t : Scaled) : Proc Fraction := proc do
  let acc ← takeFraction (st - sf / 16) (sf - st / 16)
  let acc ← takeFraction acc (ct - cf)
  let num := fractionTwo + (← takeFraction acc 379625062)
  let denom := fractionThree + (← takeFraction ct 497706707) + (← takeFraction cf 307599661)
  let num ← if t != unity then makeScaled num t else pure num
  if num / 4 >= denom then return fractionFour
  makeFraction num denom

/-- §117. 1, 0 or -1 as `a * b` is greater than `c * d`, equal to it, or less. -/
def abVsCd (a b c d : Int32) : Int32 :=
  let (x, y) := (a.toInt64 * b.toInt64, c.toInt64 * d.toInt64)
  if x > y then 1 else if x == y then 0 else -1

/-- §119. The largest whole number that is not above `x`, as a scaled number. -/
@[inline] def floorScaled (x : Scaled) : Scaled := ⟨x.toUInt32 &&& 0xFFFF0000⟩
/-- §119. The largest integer that is not above the scaled `x`. -/
@[inline] def floorUnscaled (x : Scaled) : Int32 := x >>> 16
/-- §119. The integer nearest to the scaled `x`. -/
@[inline] def roundUnscaled (x : Scaled) : Int32 := ((x.toInt64 + 0x8000) >>> 16).toInt32
/-- §119. The scaled number nearest to the fraction `x`. -/
@[inline] def roundFraction (x : Fraction) : Scaled := ((x.toInt64 + 2048) >>> 12).toInt32

end Mf
