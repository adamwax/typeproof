import Tex.Engine.Printing

/-!
# Arithmetic with scaled dimensions (§99–§109)
-/

namespace Tex.Engine

/-- §100. Half of `x`, rounded up if it is odd. -/
@[inline] def half (x : Int32) : Int32 := if odd x then (x + 1) / 2 else x / 2

/-- §102. The fraction whose first `k` decimals are in `dig`. -/
def roundDecimals (k : Int32) : Proc Scaled := proc do
  let mut a := 0
  for j in downTo (k - 1) 0 do a := (a + (← dig.get j) * two) / 10
  return (a + 1) / 2

/-- §103. Prints a dimension in points, with just enough decimals to recover it. -/
partial def printScaled (s : Scaled) : Proc Unit := proc do
  if s < 0 then printChar '-'
  let s := abs s
  printInt (s / unity)
  printChar '.'
  decimals (10 * (s % unity) + 5) 10
where
  decimals (s delta : Scaled) : Proc Unit := proc do
    let s := if delta > unity then s + 0x8000 - 50000 else s
    printChar ('0' + s / unity)
    let s := 10 * (s % unity)
    if s > delta * 10 then decimals s (delta * 10)

/-- §105. `n * x + y`, or 0 and `arithError` if that exceeds `maxAnswer`. -/
def multAndAdd (n x y maxAnswer : Int32) : Proc Int32 := proc do
  let (n, x) := if n < 0 then (-n, -x) else (n, x)
  if n == 0 then return y
  if x <= (maxAnswer - y) / n && -x <= (maxAnswer + y) / n then return n * x + y
  arithError.set true
  return 0
def nxPlusY (n x y : Int32) : Proc Scaled := multAndAdd n x y maxDimen
def multIntegers (n x : Int32) : Proc Int32 := multAndAdd n x 0 infinity

/-- §106. `x / n`, with the rest in `remainder`. -/
def xOverN (x : Scaled) (n : Int32) : Proc Scaled := proc do
  if n == 0 then
    arithError.set true
    remainder.set x
    return 0
  remainder.set (x % n)
  return x / n

/-- §107. `x * n / d` for `n` and `d` of at most 2¹⁶, with the rest in `remainder`. -/
def xnOverD (x : Scaled) (n d : Int32) : Proc Scaled := proc do
  let size := abs x
  let t := size % 0x8000 * n
  let u := size / 0x8000 * n + t / 0x8000
  let v := u % d * 0x8000 + t % 0x8000
  let quotient ← if u / d >= 0x8000 then
      arithError.set true
      pure u
    else pure (0x8000 * (u / d) + v / d)
  if x >= 0 then
    remainder.set (v % d)
    return quotient
  remainder.set (-(v % d))
  return -quotient

/-- pdfTeX's `x * n / d`. It is rounded to the nearest integer if `n` is positive, and towards zero if not. -/
def roundXnOverD (x : Scaled) (n d : Int32) : Scaled :=
  let product := (abs x).toInt64 * n.toInt64
  let quotient := product / d.toInt64
  let size := (if 2 * (product % d.toInt64) >= d.toInt64 then quotient + 1 else quotient).toInt32
  if x < 0 then -size else size

/-- §108. How bad it is to stretch or shrink by `t` when `s` is available, about `100 (t / s)³`. -/
def badness (t s : Scaled) : Int32 :=
  if t == 0 then 0
  else if s <= 0 then infBad
  else
    let r := if t <= 7230584 then t * 297 / s else if s >= 1663497 then t / (s / 297) else t
    if r > 1290 then infBad else (r * r * r + 0x20000) / 0x40000

/-- §109. The integer nearest to `r`, or the largest there is. -/
def round (r : Float) : Int32 :=
  if r > 2147483647.0 then infinity
  else if r < -2147483647.0 then -infinity
  else if r >= 0.0 then (r + 0.5).toInt32
  else (r - 0.5).toInt32

end Tex.Engine
