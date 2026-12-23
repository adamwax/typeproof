import Mf.Arithmetic

/-!
# Algebraic and transcendental functions (§120–§152)

Every Metafont computes these in the same way with integers, so that a font looks the same everywhere.
-/

namespace Mf

open Tex

/-- Reports that a function had to give 0. -/
private def zeroError (reason : String) : Proc Unit := proc do
  help #[reason, "I'm zeroing this one. Proceed, with fingers crossed."]
  error

/-! ## Roots (§121–§128) -/

/-- §123. Finds one more bit of a square root, whose first bits are half of `q`, `k` times. -/
private def rootBits : Nat → Int32 → Int32 → Int32 → Int32
  | 0, _, _, q => half q
  | k + 1, x, y, q =>
    let (x, y) := takeBit x (y + y)
    let (x, y) := takeBit x (y + y - q)
    let q := q + q
    if y > q then rootBits k x (y - q) (q + 2)
    else if y <= 0 then rootBits k x (y + (q - 2)) (q - 2)
    else rootBits k x y q
where
  /-- Doubles `x`, and moves what goes beyond `fractionFour` to `y`. -/
  @[inline] takeBit (x y : Int32) : Int32 × Int32 :=
    if x + x >= fractionFour then (x + x - fractionFour, y + 1) else (x + x, y)

/-- §121. The square root of a scaled number. -/
def squareRt (x : Scaled) : Proc Scaled := proc do
  if x <= 0 then
    if x < 0 then
      printErr "Square root of "
      printScaled x
      print " has been replaced by 0"
      zeroError "Since I don't take square roots of negative numbers,"
    return 0
  let (k, x) := normalize 23 x
  return if x < fractionFour then rootBits k x 0 2 else rootBits k (x - fractionFour) 1 2
where
  normalize : Nat → Int32 → Nat × Int32
    | k + 1, x => if x < fractionTwo then normalize k (x + x + x + x) else (k + 1, x)
    | 0, x => (0, x)

/-- §125. Moves the vector `(a, b)` to the axis without changing its length much, until its length is `a`. -/
private partial def addSquares (a b : Int32) : Proc Int32 := proc do
  let r ← makeFraction b a
  let r ← takeFraction r r
  if r == 0 then return a
  let r ← makeFraction r (fractionFour + r)
  addSquares (a + (← takeFraction (a + a) r)) (← takeFraction b r)

/-- §124. The square root of `a² + b²`. -/
def pythAdd (a b : Int32) : Proc Int32 := proc do
  let (a, b) := (max (abs a) (abs b), min (abs a) (abs b))
  if b == 0 then return a
  if a < fractionTwo then return ← addSquares a b
  let a ← addSquares (a / 4) (b / 4)
  if a < fractionTwo then return a + a + a + a
  arithError.set true
  return elGordo

/-- §127 -/
private partial def subtractSquares (a b : Int32) : Proc Int32 := proc do
  let r ← makeFraction b a
  let r ← takeFraction r r
  if r == 0 then return a
  let r ← makeFraction r (fractionFour - r)
  subtractSquares (a - (← takeFraction (a + a) r)) (← takeFraction b r)

/-- §126. The square root of `a² - b²`. -/
def pythSub (a b : Int32) : Proc Int32 := proc do
  let a := abs a
  let b := abs b
  if a <= b then
    if a < b then
      printErr "Pythagorean subtraction "
      printScaled a
      print "+-+"
      printScaled b
      print " has been replaced by 0"
      zeroError "Since I don't take square roots of negative numbers,"
    return 0
  if a < fractionFour then subtractSquares a b
  else
    let a ← subtractSquares (half a) (half b)
    return a + a

/-! ## Logarithms and exponentials (§129–§136) -/

/-- §131. 2²⁷ · ln (1 / (1 - 2⁻ᵏ)) for `k` up to 13. -/
private def specialLogs : Array Int32 :=
  #[0, 93032640, 38612034, 17922280, 8662214, 4261238, 2113709, 1052693, 525315, 262400, 131136, 65552, 32772, 16385]

/-- §129 -/
private def specLog (k : Int32) : Int32 :=
  if k <= 13 then specialLogs.getD k.toNatClampNeg 0 else if k <= 27 then twoToThe (27 - k) else 1

/-- §132. 2⁸ times the natural logarithm of a scaled number. -/
partial def mLog (x : Scaled) : Proc Scaled := proc do
  if x <= 0 then
    printErr "Logarithm of "
    printScaled x
    print " has been replaced by 0"
    zeroError "Since I don't take logs of non-positive numbers,"
    return 0
  return double x (1302456956 + 4 - 100) (27595 + 6553600)
where
  double (x y z : Int32) : Int32 :=
    if x < fractionFour then double (x + x) (y - 93032639) (z - 48782) else reduce x (y + z / unity) 2
  /-- §133 -/
  reduce (x y k : Int32) : Int32 :=
    if x <= fractionFour + 4 then y / 8 else subtract x y ((x - 1) / twoToThe k + 1) k
  subtract (x y z k : Int32) : Int32 :=
    if x < fractionFour + z then subtract x y (half (z + 1)) (k + 1) else reduce (x - z) (y + specLog k) k

/-- §136. `y * exp (-z / 2²⁷)` -/
private partial def multiplyExp (y z k : Int32) : Int32 :=
  if z <= 0 then y
  else if z >= specLog k then multiplyExp (y - 1 - (y - twoToThe (k - 1)) / twoToThe k) (z - specLog k) k
  else multiplyExp y z (k + 1)

/-- §135. The exponential of 2⁻⁸ times a scaled number. -/
def mExp (x : Scaled) : Proc Scaled := proc do
  if x > 174436200 then
    arithError.set true
    return elGordo
  if x < -197694359 then return 0
  if x <= 0 then return (multiplyExp 0x100000 (-8 * x) 1 + 8) / 16
  if x <= 127919879 then return (multiplyExp elGordo (1023359037 - 8 * x) 1 + 8) / 16
  return multiplyExp elGordo (8 * (174436200 - x)) 1

/-! ## Angles (§137–§147) -/

/-- §138. The angles whose tangent is 2⁻ᵏ, for `k` from 1 on. -/
private def specialAngles : Array Int32 :=
  #[0, 27855475, 14718068, 7471121, 3750058, 1876857, 938658, 469357, 234682, 117342, 58671, 29335, 14668, 7334, 3667, 1833,
    917, 458, 229, 115, 57, 29, 14, 7, 4, 2, 1]

@[inline] private def specAtan (k : Int32) : Angle := specialAngles.getD k.toNatClampNeg 0

/-- §142, §143. The angle of the direction `(x, y)` in the first octant. -/
private partial def angleInOctant (x y : Int32) : Angle :=
  if x >= fractionTwo then angleInOctant (half x) (half y)
  else if y == 0 then 0
  else if x < fractionOne then angleInOctant (x + x) (y + y)
  else turn x y 0 1
where
  turn (x y z k : Int32) : Angle :=
    if k > 26 then z
    else
      let y := y + y
      if y <= x then turn x y z (k + 1)
      else turn (if k <= 15 then x + y / twoToThe (k + k) else x) (y - x) (z + specAtan k) (k + 1)

/-- §139. The angle of the direction `(x, y)`. -/
def nArg (x y : Int32) : Proc Angle := proc do
  let width := abs x
  let height := abs y
  if width == 0 && height == 0 then
    printErr "angle(0,0) is taken as zero"
    zeroError "The `angle' between two identical points is undefined."
    return 0
  let z := if width < height then ninetyDeg - angleInOctant height width else angleInOctant width height
  let z := if x < 0 then oneEightyDeg - z else z
  return if y < 0 then -z else z

/-- §147. Turns the vector `(x, y)` by the angle `z` towards the axis. -/
private partial def turnBack (x y z k : Int32) : Int32 × Int32 :=
  if z <= 0 then (x, max y 0)
  else if z >= specAtan k then turnBack (x + y / twoToThe k) (y - x / twoToThe k) (z - specAtan k) (k + 1)
  else turnBack x y z (k + 1)

/-- §145. Computes the sine and the cosine of an angle, in `nSin` and `nCos`. -/
def nSinCos (z : Angle) : Proc Unit := proc do
  let z := z % threeSixtyDeg
  let z := if z < 0 then z + threeSixtyDeg else z
  let q := z / fortyFiveDeg
  let z := z % fortyFiveDeg
  let (x, y) := turnBack fractionOne fractionOne (if odd q then z else fortyFiveDeg - z) 1
  let (x, y) := toOctant q x y
  let r ← pythAdd x y
  nCos.set (← makeFraction x r)
  nSin.set (← makeFraction y r)
where
  /-- §146. The octants are numbered from 0 here, in their order around the circle. -/
  @[inline] toOctant (q x y : Int32) : Int32 × Int32 :=
    if q < 4 then if q < 2 then if q == 0 then (x, y) else (y, x) else if q == 2 then (-y, x) else (-x, y)
    else if q < 6 then if q == 4 then (-x, -y) else (-y, -x) else if q == 6 then (y, -x) else (x, -y)

/-! ## Random numbers (§148–§152) -/

/-- §149. Replaces the 55 random numbers by the next ones. -/
private def newRandoms : Proc Unit := proc do
  for k in upTo 0 54 do
    let x := (← randoms.get k) - (← randoms.get (if k < 24 then k + 31 else k - 24))
    randoms.set k (if x < 0 then x + fractionOne else x)
  jRandom.set 54

/-- §149. The next random fraction. -/
private def nextRandom : Proc Fraction := proc do
  if (← jRandom.get) == 0 then newRandoms else jRandom.decr
  randoms.get (← jRandom.get)

/-- §150. Starts the sequence of random numbers that belongs to a seed. -/
partial def initRandoms (seed : Scaled) : Proc Unit := proc do
  fill 0 (reduce (abs seed)) 1
  newRandoms
  newRandoms
  newRandoms
where
  reduce (j : Int32) : Int32 := if j >= fractionOne then reduce (half j) else j
  fill (i j k : Int32) : Proc Unit := proc do
    if i <= 54 then
      randoms.set (i * 21 % 55) k
      fill (i + 1) k (if j < k then j - k + fractionOne else j - k)

/-- §151. A random number between 0 and `x`, but not `x`. -/
def unifRand (x : Scaled) : Proc Scaled := proc do
  let y ← takeFraction (abs x) (← nextRandom)
  return if y == abs x then 0 else if x > 0 then y else -y

/-- §152. A random number from the normal distribution with mean 0 and standard deviation 1. -/
partial def normRand : Proc Scaled := proc do
  let x ← takeFraction 112429 ((← nextRandom) - fractionHalf)
  let u ← nextRandom
  if abs x >= u then return ← normRand
  let x ← makeFraction x u
  if abVsCd 1024 (139548960 - (← mLog u)) x x >= 0 then return x else normRand

end Mf
