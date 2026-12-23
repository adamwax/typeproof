import Mf.Pens

/-!
# Direction times (§538–§549)
-/

namespace Mf

open Tex

/-- §547. A fraction as a scaled number. -/
@[inline] private def toScaled (t : Fraction) : Scaled := (t + 2048) / 4096

/-- §545–§549. The time when a curve with this derivative, turned so that the direction looked for is east, first goes there. If
it never does, this is negative. -/
private def eastwardTime (x1 x2 x3 y1 y2 y3 : Int32) : Proc Scaled := proc do
  if x1 < 0 && x2 < 0 && x3 < 0 then return -1
  if abVsCd y1 y3 y2 y2 == 0 then return ← doubleRoot
  let sign := if y1 != 0 then y1 else -y2
  let (y1, y2, y3) := if sign < 0 then (-y1, -y2, -y3) else (y1, y2, y3)
  let t := crossingPoint y1 y2 y3
  if t > fractionOne then return -1
  let y2 := min (← between t y2 y3) 0
  let x1 ← between t (← between t x1 x2) (← between t x2 x3)
  if x1 >= 0 then return toScaled t
  let first := t
  let x2 ← between t x2 x3
  let t := crossingPoint 0 (-y2) (-y3)
  if t > fractionOne then return -1
  if (← between t (← between t x1 x2) (← between t x2 x3)) >= 0 then return toScaled (← between t first fractionOne)
  return -1
where
  /-- §548. The curve is horizontal at one time only, at its end, or all the time. -/
  doubleRoot : Proc Scaled := proc do
    if abVsCd y1 y2 0 0 < 0 then
      let t ← makeFraction y1 (y1 - y2)
      if (← between t (← between t x1 x2) (← between t x2 x3)) >= 0 then return toScaled t
    else if y3 == 0 then
      if y1 != 0 then return if x3 >= 0 then unity else -1
      -- §549
      let t := crossingPoint (-x1) (-x2) (-x3)
      if t <= fractionOne then return toScaled t
      if abVsCd x1 x3 x2 x2 <= 0 then return toScaled (← makeFraction x1 (x1 - x2))
    return -1

/-- §539. The first time when the path `h` goes in the direction `(x, y)`, or -1 if it never does. -/
partial def findDirectionTime (x y : Scaled) (h : Pointer) : Proc Scaled := proc do
  if abs x < abs y then curves (← makeFraction x (abs y)) (if y > 0 then fractionOne else -fractionOne) h 0 0
  else if x == 0 then return 0
  else curves (if x > 0 then fractionOne else -fractionOne) (← makeFraction y (abs x)) h 0 0
where
  /-- The knot `p` is reached at the time `n`, in a direction at the angle `phi` from the one looked for. -/
  curves (x y p n phi : Int32) : Proc Scaled := proc do
    if (← rightType p) == endpoint then return -unity
    let q ← link p
    let x1 := (← rightX p) - (← xCoord p)
    let x2 := (← leftX q) - (← rightX p)
    let x3 := (← xCoord q) - (← leftX q)
    let y1 := (← rightY p) - (← yCoord p)
    let y2 := (← leftY q) - (← rightY p)
    let y3 := (← yCoord q) - (← leftY q)
    let largest := max (max (max (abs x1) (abs x2)) (abs x3)) (max (max (abs y1) (abs y2)) (abs y3))
    if largest == 0 then return n
    let k := shift largest 0
    let turnedX (u v : Int32) : MfM Int32 := return (← takeFraction (u <<< k) x) + (← takeFraction (v <<< k) y)
    let turnedY (u v : Int32) : MfM Int32 := return (← takeFraction (v <<< k) x) - (← takeFraction (u <<< k) y)
    let x1' ← turnedX x1 y1
    let y1' ← turnedY x1 y1
    let x2' ← turnedX x2 y2
    let y2' ← turnedY x2 y2
    let x3' ← turnedX x3 y3
    let y3' ← turnedY x3 y3
    if y1' == 0 && x1' >= 0 then return n
    if n > 0 then
      -- §544
      let theta ← nArg x1' y1'
      if theta >= 0 && phi <= 0 && phi >= theta - oneEightyDeg then return n
      if theta <= 0 && phi >= 0 && phi <= theta + oneEightyDeg then return n
      if p == h then return -unity
    let phi ← if x3' != 0 || y3' != 0 then nArg x3' y3' else pure phi
    let t ← eastwardTime x1' x2' x3' y1' y2' y3'
    if t >= 0 then return n + t
    curves x y q (n + unity) phi
  shift (d k : Int32) : Int32 := if d < fractionHalf then shift (d + d) (k + 1) else k

end Mf
