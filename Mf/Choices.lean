import Mf.Paths

/-!
# Choosing control points (§269–§302)

Where the user gave only knots, or only some directions, John Hobby's method finds directions that make the curvature almost
continuous, which takes a system of linear equations for each part of a path between knots with known directions. The
variables here have the names of `mf.web`: the unknown `theta k` is the angle by which the curve turns away from the straight
line at knot `k`, and `psi k` is the angle between the straight lines there.
-/

namespace Mf

open Tex

/-- §300. A velocity that keeps the curve inside its bounding triangle: at most `side / sine`. -/
private def limitVelocity (velocity side sine : Fraction) : Proc Fraction := proc do
  if abVsCd side fractionOne velocity sine < 0 then makeFraction side sine else return velocity

/-- §299. Puts in the control points between knots number `k` and `k + 1`, which are `p` and `q`. The sine and cosine of the angle
between the curve and the straight line are `st` and `ct` at `p`, and `sf` and `cf` at `q`. -/
private def setControls (p q k : Int32) (st ct sf cf : Fraction) : Proc Unit := proc do
  let after ← rightTension p
  let before ← leftTension q
  let mut rr ← velocity st ct sf cf (abs after)
  let mut ss ← velocity sf cf st ct (abs before)
  if (after < 0 || before < 0) && (st >= 0 && sf >= 0 || st <= 0 && sf <= 0) then
    let sine := (← takeFraction (abs st) cf) + (← takeFraction (abs sf) ct)
    if sine > 0 then
      -- A little more, so that rounding does no harm.
      let sine ← takeFraction sine (fractionOne + unity)
      if after < 0 then rr := ← limitVelocity rr (abs sf) sine
      if before < 0 then ss := ← limitVelocity ss (abs st) sine
  let dx ← deltaX.get k
  let dy ← deltaY.get k
  setRightX p ((← xCoord p) + (← takeFraction ((← takeFraction dx ct) - (← takeFraction dy st)) rr))
  setRightY p ((← yCoord p) + (← takeFraction ((← takeFraction dy ct) + (← takeFraction dx st)) rr))
  setLeftX q ((← xCoord q) - (← takeFraction ((← takeFraction dx cf) + (← takeFraction dy sf)) ss))
  setLeftY q ((← yCoord q) - (← takeFraction ((← takeFraction dy cf) - (← takeFraction dx sf)) ss))
  setRightType p explicitKnot
  setLeftType q explicitKnot

/-- §302. Joins two knots by a straight line. -/
private def joinStraight (p q : Pointer) : Proc Unit := proc do
  setRightType p explicitKnot
  setLeftType q explicitKnot
  let dx ← deltaX.get 0
  let dy ← deltaY.get 0
  let after := abs (← rightTension p)
  let before := abs (← leftTension q)
  setRightX p ((← xCoord p) + (← third dx after))
  setRightY p ((← yCoord p) + (← third dy after))
  setLeftX q ((← xCoord q) - (← third dx before))
  setLeftY q ((← yCoord q) - (← third dy before))
where
  /-- A third of `d`, divided by the tension. -/
  third (d tension : Scaled) : Proc Scaled := proc do
    if tension == unity then return (if d >= 0 then d + 1 else d - 1) / 3
    takeFraction d (← makeFraction unity (3 * tension))

/-! ## The equations (§284–§297) -/

/-- §292. The same direction as an angle between -180° and 180°. -/
@[inline] private def reduceAngle (a : Angle) : Angle :=
  if abs a > oneEightyDeg then if a > 0 then a - threeSixtyDeg else a + threeSixtyDeg else a

/-- §294–§296. The ratio of the coefficients in the equation for a knot with a given curl, where `own` is the tension at this
knot and `other` the one at the other end of the curve. -/
private def curlRatio (curl own other : Scaled) : Proc Fraction := proc do
  if own == unity && other == unity then return ← makeFraction (curl + curl + unity) (curl + two)
  let alpha ← makeFraction unity own
  let beta ← makeFraction unity other
  let mut gamma := curl
  let mut fromBeta := 0
  let mut denom := 0
  if alpha <= beta then
    let ff ← makeFraction alpha beta
    gamma := ← takeFraction curl (← takeFraction ff ff)
    fromBeta := beta / 0x1000
    denom := (← takeFraction gamma alpha) + three - fromBeta
  else
    let ff ← makeFraction beta alpha
    let ff ← takeFraction ff ff
    fromBeta := (← takeFraction beta ff) / 0x1000
    denom := (← takeFraction gamma alpha) + ff / 1365 - fromBeta
  let num := (← takeFraction gamma (fractionThree - alpha)) + fromBeta
  if num >= denom + denom + denom + denom then return fractionFour
  makeFraction num denom

/-- §288. For a curve of length `d` with this tension at its other end: 1 / (3 · tension - 1), and (3 - 1 / tension) · d. -/
@[inline] private def curvatureTerms (tension d : Scaled) : MfM (Fraction × Scaled) := do
  if tension == unity then return (fractionHalf, 2 * d)
  return (← makeFraction unity (3 * tension - unity),
    ← takeFraction d (fractionThree - (← makeFraction unity tension)))

/-- §287–§290. The equation for knot `k`, which is `s` between `r` and `t`: the curvature is the same on both sides. -/
private def matchCurvatures (k : Int32) (r s t : Pointer) : Proc Unit := proc do
  let (aa, dd) ← curvatureTerms (abs (← rightTension r)) (← delta.get k)
  let (bb, ee) ← curvatureTerms (abs (← leftTension t)) (← delta.get (k - 1))
  let cc := fractionOne - (← takeFraction (← uu.get (k - 1)) aa)
  let mut dd ← takeFraction dd cc
  let mut ee := ee
  let before := abs (← leftTension s)
  let after := abs (← rightTension s)
  if before < after then
    let ff ← makeFraction before after
    dd := ← takeFraction dd (← takeFraction ff ff)
  else if before > after then
    let ff ← makeFraction after before
    ee := ← takeFraction ee (← takeFraction ff ff)
  let ff ← makeFraction ee (ee + dd)
  uu.set k (← takeFraction ff bb)
  let acc := -(← takeFraction (← psi.get (k + 1)) (← uu.get k))
  if (← rightType r) == curlKnot then
    ww.set k 0
    vv.set k (acc - (← takeFraction (← psi.get 1) (fractionOne - ff)))
  else
    let ff ← makeFraction (fractionOne - ff) cc
    let acc := acc - (← takeFraction (← psi.get k) ff)
    let ff ← takeFraction ff aa
    vv.set k (acc - (← takeFraction (← vv.get (k - 1)) ff))
    let previous ← ww.get (k - 1)
    ww.set k (-(← takeFraction previous ff))

/-- §291. Finds the angle at knot `n` of a cycle, which is also knot 0. -/
private def closeCycle (n : Int32) : Proc Unit := proc do
  let mut aa := 0
  let mut bb := fractionOne
  for i in downTo (n - 1) 0 do
    let k := if i == 0 then n else i
    aa := (← vv.get k) - (← takeFraction aa (← uu.get k))
    bb := (← ww.get k) - (← takeFraction bb (← uu.get k))
  aa := ← makeFraction aa (fractionOne - bb)
  theta.set n aa
  vv.set 0 aa
  for k in upTo 1 (n - 1) do vv.set k ((← vv.get k) + (← takeFraction aa (← ww.get k)))

/-- The angle `a`, measured from the straight line between knots `k` and `k + 1`. -/
private def fromStraight (a : Angle) (k : Int32) : Proc Angle := proc do
  return reduceAngle (a - (← nArg (← deltaX.get k) (← deltaY.get k)))

/-- §284. Chooses the directions at the knots from `p` to `q`, which are `n` curves apart, and then the control points. -/
private partial def solveChoices (p q n : Int32) : Proc Unit := proc do
  let t ← link p
  let start ← rightType p
  let stop ← leftType t
  if start == givenKnot && stop == givenKnot then
    let straight ← nArg (← deltaX.get 0) (← deltaY.get 0)
    nSinCos ((← rightGiven p) - straight)
    let st ← nSin.get
    let ct ← nCos.get
    nSinCos ((← leftGiven q) - straight)
    return ← setControls p q 0 st ct (-(← nSin.get)) (← nCos.get)
  if start == curlKnot && stop == curlKnot then return ← joinStraight p q
  ww.set 0 0
  if start == givenKnot then
    vv.set 0 (← fromStraight (← rightGiven p) 0)
    uu.set 0 0
  else if start == curlKnot then
    let ratio ← curlRatio (← rightCurl p) (abs (← rightTension p)) (abs (← leftTension t))
    uu.set 0 ratio
    vv.set 0 (-(← takeFraction (← psi.get 1) ratio))
  else
    uu.set 0 0
    vv.set 0 0
    ww.set 0 fractionOne
  equations 1 p t
  for k in downTo (n - 1) 0 do theta.set k ((← vv.get k) - (← takeFraction (← theta.get (k + 1)) (← uu.get k)))
  curves 0 p
where
  /-- Sets up the equations from knot `k` on, which is `s` after `r`, and finds `theta n`. -/
  equations (k : Int32) (r s : Pointer) : Proc Unit := proc do
    let kind ← leftType s
    if kind == curlKnot then
      let ratio ← curlRatio (← leftCurl s) (abs (← leftTension s)) (abs (← rightTension r))
      theta.set n (-(← makeFraction (← takeFraction (← vv.get (n - 1)) ratio)
        (fractionOne - (← takeFraction ratio (← uu.get (n - 1))))))
    else if kind == givenKnot then theta.set n (← fromStraight (← leftGiven s) (n - 1))
    else
      let t ← link s
      matchCurvatures k r s t
      if kind == endCycle then closeCycle n else equations (k + 1) s t
  curves (k : Int32) (s : Pointer) : Proc Unit := proc do
    let t ← link s
    nSinCos (← theta.get k)
    let st ← nSin.get
    let ct ← nCos.get
    nSinCos (-(← psi.get (k + 1)) - (← theta.get (k + 1)))
    setControls s t k st ct (← nSin.get) (← nCos.get)
    if k + 1 != n then curves (k + 1) t

/-! ## Whole paths (§269–§282) -/

/-- §271. Joins knots in the same place explicitly. -/
private partial def joinEqualKnots (knots p : Pointer) : Proc Unit := proc do
  let q ← link p
  let x ← xCoord p
  let y ← yCoord p
  if x == (← xCoord q) && y == (← yCoord q) && (← rightType p) > explicitKnot then
    setRightType p explicitKnot
    if (← leftType p) == openKnot then
      setLeftType p curlKnot
      setLeftCurl p unity
    setLeftType q explicitKnot
    if (← rightType q) == openKnot then
      setRightType q curlKnot
      setRightCurl q unity
    setRightX p x
    setLeftX q x
    setRightY p y
    setLeftY q y
  if q != knots then joinEqualKnots knots q

/-- §272. The first knot from `h` on that has a direction. A cycle without one gets an artificial break at its first knot. -/
private partial def firstBreakpoint (knots h : Pointer) : Proc Pointer := proc do
  if (← leftType h) != openKnot || (← rightType h) != openKnot then return h
  let next ← link h
  if next != knots then return ← firstBreakpoint knots next
  setLeftType next endCycle
  return next

/-- §281. Computes the lengths of the straight lines between the knots from `p` to `q`, and the angles between them. Returns the
number of curves. -/
private partial def measure (p q : Pointer) : Proc Int32 := proc do go 0 p (← config (·.pathSize)) (← config (·.pathSize))
where
  go (k : Int32) (s : Pointer) (n size : Int32) : Proc Int32 := proc do
    let t ← link s
    let dx := (← xCoord t) - (← xCoord s)
    let dy := (← yCoord t) - (← yCoord s)
    deltaX.set k dx
    deltaY.set k dy
    delta.set k (← pythAdd dx dy)
    if k > 0 then
      let sine ← makeFraction (← deltaY.get (k - 1)) (← delta.get (k - 1))
      let cosine ← makeFraction (← deltaX.get (k - 1)) (← delta.get (k - 1))
      psi.set k (← nArg ((← takeFraction dx cosine) + (← takeFraction dy sine))
        ((← takeFraction dy cosine) - (← takeFraction dx sine)))
    let k := k + 1
    if k == size then overflow "path size" size
    let n := if t == q then k else n
    if k < n || (← leftType t) == endCycle then return ← go k t n size
    psi.set k 0
    if k != n then psi.set k (← psi.get 1)
    return n

/-- §282. Gives a direction to open ends at knots whose other side has control points. -/
private def closeOpenEnds (p q : Pointer) : Proc Unit := proc do
  if (← leftType q) == openKnot then
    let dx := (← rightX q) - (← xCoord q)
    let dy := (← rightY q) - (← yCoord q)
    if dx == 0 && dy == 0 then
      setLeftType q curlKnot
      setLeftCurl q unity
    else
      setLeftType q givenKnot
      setLeftGiven q (← nArg dx dy)
  if (← rightType p) == openKnot && (← leftType p) == explicitKnot then
    let dx := (← xCoord p) - (← leftX p)
    let dy := (← yCoord p) - (← leftY p)
    if dx == 0 && dy == 0 then
      setRightType p curlKnot
      setRightCurl p unity
    else
      setRightType p givenKnot
      setRightGiven p (← nArg dx dy)

/-- §273. Puts in the control points from the knot `p` with a direction to the next such knot, and so on around the path. -/
private partial def fillIn (h p : Pointer) : Proc Unit := proc do
  let mut q ← link p
  if (← rightType p) >= givenKnot then
    q := ← nextBreakpoint q
    let n ← measure p q
    closeOpenEnds p q
    solveChoices p q n
  if q != h then fillIn h q
where
  nextBreakpoint (q : Pointer) : Proc Pointer := proc do
    if (← leftType q) == openKnot && (← rightType q) == openKnot then nextBreakpoint (← link q) else return q

/-- §269. Chooses the control points of a path wherever they are not known. -/
def makeChoices (knots : Pointer) : Proc Unit := proc do
  checkArith
  if (← tracingChoices.get) > 0 then printPath knots ", before choices" true
  joinEqualKnots knots knots
  let h ← firstBreakpoint knots knots
  fillIn h h
  if (← tracingChoices.get) > 0 then printPath knots ", after choices" true
  if ← arithError.get then
    printErr "Some number got too big"
    help #["The path that I just computed is out of range.",
      "So it will probably look funny. Proceed, for a laugh."]
    putGetError
    arithError.set false

end Mf
