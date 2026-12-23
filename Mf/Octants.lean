import Mf.Edges
import Mf.Paths

/-!
# Octants (§386–§401)

Curves are digitized in pieces that go in directions between east and north-east, in skewed coordinates: the point `(x, y)`
is stored as `(x - y, y)`. For the other seven octants, the coordinates are negated or exchanged first.
-/

namespace Mf

open Tex

/-! ## Changing coordinates (§387–§390) -/

@[inline] def isXNegated (octant : Int32) : Bool := !odd octant
@[inline] def isYNegated (octant : Int32) : Bool := (octant - 1) &&& negateY != 0
@[inline] def isSwitched (octant : Int32) : Bool := octant > switchXAndY

/-- §387. A point in the coordinates of an octant. -/
def skew (x y octant : Int32) : Int32 × Int32 :=
  let x := if isXNegated octant then -x else x
  let y := if isYNegated octant then -y else y
  if isSwitched octant then (y - x, x) else (x - y, y)

/-- §388. The point that has the coordinates `(x, y)` in an octant. -/
def unskew (x y octant : Int32) : Int32 × Int32 :=
  let (x, y) := if isSwitched octant then (y, x + y) else (x + y, y)
  (if isXNegated octant then -x else x, if isYNegated octant then -y else y)

/-- A point given in the coordinates of octant `before`, in those of octant `after`. -/
def reskew (x y before after : Int32) : Int32 × Int32 :=
  let (x, y) := unskew x y before
  skew x y after

/-- §395, §396. The octants in the order of `firstOctant` to `eighthOctant`, with their names. -/
private def octantCodes : Array Int32 :=
  #[firstOctant, secondOctant, thirdOctant, fourthOctant, fifthOctant, sixthOctant, seventhOctant, eighthOctant]
private def octantNames : Array String := #["ENE", "NNE", "NNW", "WNW", "WSW", "SSW", "SSE", "ESE"]

/-- §449. The octant after `k` others, counterclockwise from the first. -/
def octantCode (k : Int32) : Int32 := octantCodes.getD k.toNatClampNeg firstOctant
/-- §449. How many octants come before this one, counterclockwise from the first. -/
def octantNumber (octant : Int32) : Int32 := Int32.ofNat (octantCodes.idxOf octant)

/-! ## Finding where a derivative vanishes (§391, §392) -/

/-- §391. The first time from 0 to 1 when the quadratic polynomial with the Bernstein coefficients `a`, `b` and `c` goes from
positive to negative. If it never does, this is more than 1. -/
partial def crossingPoint (a b c : Int32) : Fraction :=
  if a < 0 then 0
  else if c >= 0 then
    if b >= 0 then if c > 0 || a == 0 && b == 0 then none else fractionOne
    else if a == 0 then 0
    else bisect 1 a (a - b) (b - c)
  else if a == 0 && b <= 0 then 0
  else bisect 1 a (a - b) (b - c)
where
  none : Fraction := fractionOne + 1
  bisect (d x0 x1 x2 : Int32) : Fraction :=
    if d >= fractionOne then d - fractionOne
    else
      let x := half (x1 + x2)
      if x1 - x0 > x0 then bisect (d + d) (x0 + x0) x1 x
      else
        let xx := x1 + x - x0
        if xx > x0 then bisect (d + d) (x0 + x0) x1 x
        else
          let x0 := x0 - xx
          if x <= x0 && x + x2 <= x0 then none else bisect (d + d + 1) x0 x x2

/-! ## Printing (§394–§401) -/

/-- §394. Prints a point that is in the coordinates of an octant. -/
def printTwoTrue (x y octant : Int32) : Proc Unit := proc do
  let (x, y) := unskew x y octant
  printTwo x y

def printOctant (octant : Int32) : Proc Unit := print (octantNames.getD (octantNumber octant).toNatClampNeg "")

/-- §394. Prints the cycle specification `curSpec`. -/
partial def printSpec (comment : String) : Proc Unit := proc do
  printDiagnostic "Cycle spec" comment true
  let start ← curSpec.get
  printLn
  let octant ← leftOctant start
  printTwoTrue (← xCoord start) (← yCoord start) octant
  print " % beginning in octant `"
  pieces start start octant
  printNl " & cycle"
  endDiagnostic true
where
  pieces (start p octant : Int32) : Proc Unit := proc do
    printOctant octant
    printChar '\''
    let q ← cubics octant p
    if q != start then
      printNl "% entering octant `"
      pieces start q (← leftOctant q)
  /-- §397. Prints the curves of one octant, and returns the first knot of the next one. -/
  cubics (octant p : Int32) : Proc Pointer := proc do
    let q ← link p
    if (← rightType p) == endpoint then return q
    printNl "   ..controls "
    printTwoTrue (← rightX p) (← rightY p) octant
    print " and "
    printTwoTrue (← leftX q) (← leftY q) octant
    printNl " .."
    printTwoTrue (← xCoord q) (← yCoord q) octant
    print " % segment "
    printInt ((← leftType q) - 1)
    cubics octant q

/-- §401. Prints the octants in which the path turns at the boundary `q` without moving, and returns the boundary after them. -/
private partial def printTurns (q : Pointer) : Proc Pointer := proc do
  if (← leftType (← link q)) != endpoint then return q
  print " ("
  let q ← octants q
  printChar ')'
  return q
where
  octants (q : Pointer) : Proc Pointer := proc do
    printOctant (← leftOctant q)
    let next ← link q
    if (← leftType (← link next)) != endpoint then return next
    printChar ' '
    octants next

/-- §398. Reports an error in a path, after showing the numbers of its segments and the octants that they are in. -/
partial def printStrange (message : String) : Proc Unit := proc do
  printNl ">"
  let start ← curSpec.get
  let f ← startOf start start 256 start
  let last ← pieces f f 0 (← boundaryBefore start f start)
  printChar ' '
  printInt ((← leftType f) - 1)
  if last != null then discard (printTurns last)
  printErr message
where
  /-- §399. The knot where the numbers of the segments start again. -/
  startOf (start p t f : Int32) : Proc Pointer := proc do
    let p ← link p
    let k ← leftType p
    let f := if k != endpoint && k < t then p else f
    let t := if k != endpoint then k else t
    if p == start then return f else startOf start p t f
  /-- §400. The last boundary before the knot `f`. -/
  boundaryBefore (p f q : Int32) : Proc Pointer := proc do
    let p ← link p
    let q ← if (← leftType p) == endpoint then pure p else pure q
    if p == f then return q else boundaryBefore p f q
  /-- Prints everything from `p` on, where `t` was the last number, and `q` is a boundary that has not been printed or null. -/
  pieces (f p t q : Int32) : Proc Pointer := proc do
    let k ← leftType p
    let mut t := t
    let mut q := q
    if k != endpoint then
      if k != t then
        t := k
        printChar ' '
        printInt (k - 1)
      if q != null then
        q := ← printTurns q
        printChar ' '
        printOctant (← leftOctant q)
        q := null
    else if q == null then q := p
    let next ← link p
    if next == f then return q else pieces f next t q

/-! ## Splitting curves (§405, §410) -/

/-- §410. The point at the time `t` on the way from `a` to `b`. -/
@[inline] def between (t : Fraction) (a b : Scaled) : MfM Scaled := return a - (← takeFraction (a - b) t)

/-- §410. Splits the curve from `p` to the next knot, which is at `(xq, yq)`, at the time `t`. The new knot comes after `p`. -/
def splitCubic (p : Pointer) (t : Fraction) (xq yq : Scaled) : Proc Unit := proc do
  let q ← link p
  let r ← getNode knotNodeSize
  setLink p r
  setLink r q
  setLeftType r (← leftType q)
  setRightType r (← rightType p)
  split 0 q r xq
  split 1 q r yq
where
  split (axis : Int32) (q r : Pointer) (end_ : Scaled) : Proc Unit := proc do
    let v ← between t (← rightCoord axis p) (← leftCoord axis q)
    setRightCoord axis p (← between t (← coord axis p) (← rightCoord axis p))
    setLeftCoord axis q (← between t (← leftCoord axis q) end_)
    setLeftCoord axis r (← between t (← rightCoord axis p) v)
    setRightCoord axis r (← between t v (← leftCoord axis q))
    setCoord axis r (← between t (← leftCoord axis r) (← rightCoord axis r))

/-- §405. Removes the knot after `p`. It is where `p` is, and so is the curve between them. -/
def removeCubic (p : Pointer) : Proc Unit := proc do
  let q ← link p
  setRightType p (← rightType q)
  setLink p (← link q)
  setXCoord p (← xCoord q)
  setYCoord p (← yCoord q)
  setRightX p (← rightX q)
  setRightY p (← rightY q)
  freeNode q knotNodeSize

end Mf
