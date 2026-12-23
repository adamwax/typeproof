import Mf.Rounding

/-!
# Subdividing a path into octants (§402–§425, §447–§459)

Before a path is digitized, its curves are split where they become horizontal, vertical or diagonal. After that, the
coordinates of each curve are those of its octant, and boundary nodes stand between curves of different octants. Such a
path is called a cycle specification.
-/

namespace Mf

open Tex

/-- §408, §457. How often a positive number has to be doubled to reach `limit`. -/
private partial def headroom (limit d k : Int32) : Int32 := if d < limit then headroom limit (d + d) (k + 1) else k

/-- §408. The differences between the control points of a curve in one coordinate, as large as possible. -/
@[inline] private def scaleUp (d1 d2 d3 : Int32) : Int32 × Int32 × Int32 :=
  let k := headroom fractionHalf (max (abs d1) (max (abs d2) (abs d3))) 0
  (d1 <<< k, d2 <<< k, d3 <<< k)

/-- The first of three numbers that is not zero. -/
@[inline] private def leading (d1 d2 d3 : Int32) : Int32 := if d1 != 0 then d1 else if d2 != 0 then d2 else d3

/-- Changes the sign of the coordinates of a curve from `p` to `q`, except for the one at `q`. -/
@[inline] private def negateCurve (axis p q : Int32) : MfM Unit := do
  setCoord axis p (-(← coord axis p))
  setRightCoord axis p (-(← rightCoord axis p))
  setLeftCoord axis q (-(← leftCoord axis q))

/-- §415, §416. Moves the new knot `r` between `p` and `q`, and the control points around it, so that x still increases up to
`last`. -/
private def keepIncreasing (axis p r q last : Int32) : Proc Unit := proc do
  let x ← coord axis r
  let first ← coord axis p
  let x := if x < first then first else min x last
  setCoord axis r x
  if (← leftCoord axis r) > x then
    setLeftCoord axis r x
    if (← rightCoord axis p) > x then setRightCoord axis p x
  if (← rightCoord axis r) < x then
    setRightCoord axis r x
    if (← leftCoord axis q) < x then setLeftCoord axis q x

/-! ## Quadrants (§406–§418) -/

/-- §411, §412, §415, §416. The derivative of a coordinate changes its sign at the time `t` between `p` and `q`, where the
coordinates are `destX` and `destY`. Splits the curve there, and once more if the derivative, which is given by `d2` and `d3`,
changes its sign again. When y is split, x is increasing already. -/
private def splitQuadrant (axis p q t destX destY d2 d3 : Int32) : Proc Unit := proc do
  let flag := axis + 1
  let isSplitInX := axis == 0
  splitCubic p t destX destY
  let r ← link p
  let octant ← rightType r
  setRightType r (if octant > flag then octant - flag else octant + flag)
  let x := max (← coord axis r) (← coord axis p)
  setLeftCoord axis r x
  if (← rightCoord axis p) > x then setRightCoord axis p x
  setCoord axis r (-x)
  setRightCoord axis r (-x)
  setLeftCoord axis q (-(← leftCoord axis q))
  if !isSplitInX then keepIncreasing 0 p r q destX
  let dest := -(if isSplitInX then destX else destY)
  let d2 := min (← between t d2 d3) 0
  let t := crossingPoint 0 (-d2) (-d3)
  if t < fractionOne then
    splitCubic r t (if isSplitInX then dest else destX) (if isSplitInX then destY else dest)
    let s ← link r
    let x := max (max (← coord axis s) dest) (← coord axis r)
    setRightType s (← rightType p)
    setLeftCoord axis s x
    let last ← leftCoord axis q
    setLeftCoord axis q (if last < dest then -dest else if last > x then -x else -last)
    setCoord axis s (-x)
    setRightCoord axis s (-x)
    if !isSplitInX then keepIncreasing 0 r s q destX
  else
    if (← coord axis r) > dest then
      setCoord axis r dest
      setLeftCoord axis r (-dest)
      setRightCoord axis r dest
    let last ← leftCoord axis q
    if last > dest then setLeftCoord axis q dest
    else if last < (← coord axis r) then setLeftCoord axis q (← coord axis r)

/-- §407, §413. Splits the curve from `p` to `q`, which is at `(destX, destY)`, so that a coordinate is increasing after a change
of sign. Returns `false` if it is constant. -/
private def subdivide (axis p q destX destY : Int32) : Proc Bool := proc do
  let start ← coord axis p
  let a ← rightCoord axis p
  let b ← leftCoord axis q
  let d1 := a - start
  let d2 := b - a
  let d3 := (if axis == 0 then destX else destY) - b
  let sign := leading d1 d2 d3
  if sign == 0 then return false
  let (d1, d2, d3) := scaleUp d1 d2 d3
  let isDecreasing := sign < 0
  if isDecreasing then
    negateCurve axis p q
    setRightType p ((← rightType p) + axis + 1)
  let turn (d : Int32) := if isDecreasing then -d else d
  let t := crossingPoint (turn d1) (turn d2) (turn d3)
  if t < fractionOne then
    splitQuadrant axis p q t (if axis == 0 then turn destX else destX) (if axis == 0 then destY else turn destY) (turn d2) (turn d3)
  return true

/-- §406. Splits all curves so that each one stays in one quadrant. -/
private partial def quadrantSubdivide : Proc Unit := proc do
  let p ← curSpec.get
  curves (← xCoord p) (← yCoord p) p
where
  /-- The coordinates are those of the first knot, which may have been negated since. -/
  curves (firstX firstY p : Int32) : Proc Unit := proc do
    let q ← link p
    let isLast := q == (← curSpec.get)
    let changesX ← subdivide 0 p q (← if isLast then pure firstX else xCoord q) (← if isLast then pure firstY else yCoord q)
    let isDead ← rows changesX p q
    if isDead && q != p then
      removeCubic p
      if !isLast then return ← curves firstX firstY p
      return ← curSpec.set p
    if !changesX then turnDownwards p q
    if !isLast then curves firstX firstY q
  /-- §413, §417. Splits the curves from `p` to `q` in y. Returns `true` if there is only one, and it stays in one place. -/
  rows (changesX : Bool) (p q : Pointer) : Proc Bool := proc do
    let r ← link p
    let octant ← rightType p
    let before ← rightType r
    let x ← xCoord r
    let y ← yCoord r
    let changesY ← subdivide 1 p r (if isXNegated before == isXNegated octant then x else -x)
      (if isYNegated before == isYNegated octant then y else -y)
    if !changesY then
      if !changesX then return true
      if isXNegated octant then
        negateCurve 1 p r
        setRightType p (octant + negateY)
    if r != q then rows changesX r q else return false
  /-- §418. The octants of vertical curves that go down. -/
  turnDownwards (p q : Pointer) : Proc Unit := proc do
    let r ← link p
    let octant ← rightType p
    if octant > negateY then
      setRightType p (octant + negateX)
      negateCurve 0 p r
    if r != q then turnDownwards r q

/-! ## Octants (§419–§425) -/

/-- §424, §425. Like `keepIncreasing` for y in skewed coordinates, where also x + y has to increase up to `sum`. -/
private def keepSumIncreasing (p r q destY sum : Int32) : Proc Unit := proc do
  let y ← yCoord r
  let first ← yCoord p
  let y := min (if y < first then first else min y destY) (sum - (← xCoord p))
  setYCoord r y
  if (← leftY r) > y then
    setLeftY r y
    if (← rightY p) > y then setRightY p y
  if (← rightY r) < y then
    setRightY r y
    if (← leftY q) < y then setLeftY q y

/-- Makes sure that y increases after the knot `r`. -/
private def keepStart (r q : Pointer) : Proc Unit := proc do
  let y ← yCoord r
  if (← rightY r) < y then
    setRightY r y
    if (← leftY q) < y then setLeftY q y

/-- §424, §425. The curve from `p` to `q` is diagonal at the time `t`. Splits it there, and once more if it is diagonal again. -/
private def splitOctant (p q t destX destY d2 d3 : Int32) : Proc Unit := proc do
  let sum := destX + destY
  splitCubic p t destX destY
  let r ← link p
  let octant ← rightType r
  setRightType r (if isSwitched octant then octant - switchXAndY else octant + switchXAndY)
  keepSumIncreasing p r q destY sum
  let y ← yCoord r
  let x ← xCoord r
  let first ← xCoord p
  let x := if x < first then first else min x (sum - y)
  setLeftX r x
  if (← rightX p) > x then setRightX p x
  setYCoord r (y + x)
  setRightY r ((← rightY r) + x)
  setXCoord r (-x)
  setRightX r (-x)
  setLeftY q ((← leftY q) + (← leftX q))
  setLeftX q (-(← leftX q))
  keepStart r q
  let destY := sum
  let destX := -destX
  let d2 := min (← between t d2 d3) 0
  let t := crossingPoint 0 (-d2) (-d3)
  if t < fractionOne then
    splitCubic r t destX destY
    let s ← link r
    keepSumIncreasing r s q destY (destX + destY)
    let y ← yCoord s
    let x ← xCoord s
    let first ← xCoord r
    let x := if x + y > destX + destY then destX + destY - y else max (max x destX) first
    setRightType s (← rightType p)
    setLeftX s x
    let last ← leftX q
    let last := if last < destX then destX else if last > x then x else last
    setLeftY q ((← leftY q) + last)
    setLeftX q (-last)
    setYCoord s (y + x)
    setRightY s ((← rightY s) + x)
    setXCoord s (-x)
    setRightX s (-x)
    keepStart s q
  else
    if (← xCoord r) > destX then
      setXCoord r destX
      setLeftX r (-destX)
      setRightX r destX
    let last ← leftX q
    if last > destX then setLeftX q destX
    else if last < (← xCoord r) then setLeftX q (← xCoord r)

/-- §419. Splits all curves so that each one stays in one octant, and changes to skewed coordinates. -/
private partial def octantSubdivide : Proc Unit := proc do
  let start ← curSpec.get
  curves start start
where
  curves (start p : Pointer) : Proc Unit := proc do
    let q ← link p
    setXCoord p ((← xCoord p) - (← yCoord p))
    setRightX p ((← rightX p) - (← rightY p))
    setLeftX q ((← leftX q) - (← leftY q))
    let octant ← rightType p
    let before ← rightType q
    let x ← xCoord q
    let y ← yCoord q
    let (destX, destY) := if q == start then reskew x y before octant else
      let y' := if isYNegated before == isYNegated octant then y else -y
      ((if isXNegated before == isXNegated octant then x else -x) - y', y')
    split p q destX destY
    if q != start then curves start q
  /-- §420, §421, §423 -/
  split (p q destX destY : Int32) : Proc Unit := proc do
    let start ← xCoord p
    let a ← rightX p
    let b ← leftX q
    let sign := leading (a - start) (b - a) (destX - b)
    if sign == 0 then return
    let (d1, d2, d3) := scaleUp (a - start) (b - a) (destX - b)
    if sign > 0 then
      let t := crossingPoint d1 d2 d3
      if t < fractionOne then splitOctant p q t destX destY d2 d3
    else
      setYCoord p (start + (← yCoord p))
      setRightY p (a + (← rightY p))
      setLeftY q (b + (← leftY q))
      negateCurve 0 p q
      setRightType p ((← rightType p) + switchXAndY)
      let t := crossingPoint (-d1) (-d2) (-d3)
      if t < fractionOne then splitOctant p q t (-destX) (destX + destY) (-d2) (-d3)

/-! ## Boundaries (§447–§459) -/

/-- §447. Removes curves that stay in one place. -/
private partial def removeDeadCubics (p : Pointer) : Proc Unit := proc do
  let q ← link p
  let x ← xCoord p
  let y ← yCoord p
  if p != q && x == (← rightX p) && y == (← rightY p) && x == (← leftX q) && y == (← leftY q) then
    let (x', y') := reskew (← xCoord q) (← yCoord q) (← rightType q) (← rightType p)
    if x == x' && y == y' then
      removeCubic p
      if q != (← curSpec.get) then return ← removeDeadCubics p
      return ← curSpec.set p
  if q != (← curSpec.get) then removeDeadCubics q

/-- §451. Inserts a boundary after `p`, where the curves so far are in the given octant. -/
private def newBoundary (p octant : Int32) : Proc Unit := proc do
  let q ← link p
  let r ← getNode knotNodeSize
  setLink r q
  setLink p r
  setLeftType r (← leftType q)
  setLeftX r (← leftX q)
  setLeftY r (← leftY q)
  setRightType r endpoint
  setLeftType q endpoint
  setRightOctant r octant
  setLeftOctant q (← rightType q)
  let (x, y) := reskew (← xCoord q) (← yCoord q) (← rightType q) octant
  setXCoord r x
  setYCoord r y

/-- §454, §457. The unit vector for a direction in the coordinates of an octant. -/
private def direction (dx dy octant : Int32) : MfM (Fraction × Fraction) := do
  let k := headroom fractionOne (max (abs dx) (abs dy)) 0
  let (x, y) := unskew (dx <<< k) (dy <<< k) octant
  let length ← pythAdd x y
  return (← makeFraction x length, ← makeFraction y length)

/-- §454, §457. Whether a path that turns by about 180° at the boundary `s` between `p` and `q` turns clockwise. -/
private def turnsClockwise (p s q r : Pointer) : Proc Bool := proc do
  let x ← xCoord s
  let y ← yCoord s
  let incoming ← firstNonzero (x - (← leftX s)) (y - (← leftY s)) (x - (← rightX p)) (y - (← rightY p))
    (x - (← xCoord p)) (y - (← yCoord p))
  let (dx1, dy1) ← direction incoming.1 incoming.2 (← rightType p)
  let octant ← rightType q
  let x ← xCoord q
  let y ← yCoord q
  let next ← rightType r
  let end_ := (← xCoord r, ← yCoord r)
  let (nextX, nextY) := if next == endpoint then end_ else reskew end_.1 end_.2 next octant
  let outgoing ← firstNonzero ((← rightX q) - x) ((← rightY q) - y) ((← leftX r) - x) ((← leftY r) - y) (nextX - x) (nextY - y)
  let (dx2, dy2) ← direction outgoing.1 outgoing.2 octant
  let sine := (← takeFraction dx1 dy2) - (← takeFraction dx2 dy1)
  -- This is the sine of one degree.
  if sine > 4684844 then return false else if sine < -4684844 then return true else revTurns.get
where
  firstNonzero (x1 y1 x2 y2 x3 y3 : Int32) : MfM (Int32 × Int32) :=
    return if x1 != 0 || y1 != 0 then (x1, y1) else if x2 != 0 || y2 != 0 then (x2, y2) else (x3, y3)

/-- §458. Inserts boundaries after `s` until the octant number `o2` is reached, and returns the last one. -/
private partial def turnTo (s o1 o2 : Int32) (clockwise : Bool) : Proc Pointer := proc do
  let o1 := if clockwise then (o1 + 7) % 8 else (o1 + 1) % 8
  if o1 == o2 then return s
  newBoundary s (octantCode o1)
  let s ← link s
  setLeftOctant s (← rightOctant s)
  turnTo s o1 o2 clockwise

/-- §459. Says at each boundary from `p` to `q` whether it is at an axis or a diagonal, and counts the turns of the path. -/
private partial def markTransitions (p q : Pointer) : Proc Unit := proc do
  let s ← link p
  let o1 := octantNumber (← rightOctant p)
  let o2 := octantNumber (← leftOctant s)
  let isAdjacent := abs (o1 - o2) == 1
  if !isAdjacent then turningNumber.modify (· + if o1 == 7 then 1 else -1)
  let transition := if isAdjacent && odd (max o1 o2) then diagonalTransition else axisTransition
  setRightTransition p transition
  setLeftTransition s transition
  if s != q then markTransitions s q

/-- §450, §452. Inserts boundaries between curves of different octants, from the three knots `p`, `q` and `r` on. -/
private partial def insertBoundaries (p q r : Pointer) : Proc Unit := proc do
  let before ← rightType p
  let after ← rightType q
  let mut p := p
  let mut q := q
  let mut r := r
  if before != after || q == r then
    newBoundary p before
    let s ← link p
    let o1 := octantNumber before
    let o2 := octantNumber after
    let steps := (o2 - o1 + 8) % 8
    let mut last := s
    if steps != 1 && steps != 7 then
      let clockwise ← if steps == 0 then revTurns.get else if steps == 2 then pure false else if steps == 6 then pure true
        else turnsClockwise p s q r
      last := ← turnTo s o1 o2 clockwise
    if q == r then
      -- The path is a single point, which turns once around itself.
      q := ← link q
      r := q
      p := last
      setLink last q
      setLeftOctant q (← rightOctant q)
      setLeftType q endpoint
      freeNode (← curSpec.get) knotNodeSize
      curSpec.set q
    markTransitions (← link p) q
  if q != (← curSpec.get) then insertBoundaries q r (← link r)

/-! ## The whole path (§402–§404) -/

/-- §404. Cuts coordinates that are too large, and puts the number of each segment into the `leftType` of the knot where it ends.
Returns a positive number if something was cut, and a negative one if it is close to that. -/
private partial def cutCoordinates (p k chopped limit : Int32) : Proc Int32 := proc do
  let mut chopped := chopped
  for word in [3, 4, 1, 2, 5, 6] do
    let v ← right (p + word)
    if abs v >= half limit then
      if abs v > limit then
        chopped := 1
        setRight (p + word) (if v > 0 then limit else -limit)
      else if chopped == 0 then chopped := -1
  let q ← link p
  setLeftType q k
  if q == (← curSpec.get) then return chopped
  cutCoordinates q (if k < 255 then k + 1 else 1) chopped limit

/-- §402. Turns the cycle `h` into a cycle specification, which it returns. Points that a pen moves away from the path by up to
`safetyMargin` have to stay in range. -/
partial def makeSpec (h : Pointer) (safetyMargin : Scaled) (tracing : Int32) : Proc Pointer := proc do
  curSpec.set h
  if tracing > 0 then printPath h ", before subdivision into octants" true
  let limit := fractionOne - halfUnit - 1 - safetyMargin
  maxAllowed.set limit
  let chopped ← cutCoordinates h 1 0 limit
  if chopped > 0 then
    printErr "Curve out of range"
    help #["At least one of the coordinates in the path I'm about to",
      "digitize was really huge (potentially bigger than 4095).",
      "So I've cut it back to the maximum size.",
      "The results will probably be pretty wild."]
    putGetError
  quadrantSubdivide
  let rounding ← autoRounding.get
  let rounds := rounding > 0 && chopped == 0
  if rounds then xyRound
  octantSubdivide
  if rounding > unity && chopped == 0 then diagRound
  removeDeadCubics (← curSpec.get)
  turningNumber.set 0
  let p ← curSpec.get
  let q ← link p
  insertBoundaries p q (← link q)
  curSpec.set (← firstBoundary (← curSpec.get))
  if tracing > 0 then
    printSpec <| if !rounds then ", after subdivision"
      else if rounding > unity then ", after subdivision and double autorounding" else ", after subdivision and autorounding"
  curSpec.get
where
  firstBoundary (p : Pointer) : Proc Pointer := proc do
    if (← leftType p) != endpoint then firstBoundary (← link p) else return p

end Mf
