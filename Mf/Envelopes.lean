import Mf.Pens

/-!
# Filling an envelope (§490–§523)

The envelope of a path is what a pen covers while its centre follows the path. In each octant, only some corners of the pen
touch it, one after the other. So the curves are split where the next corner takes over, and each piece is moved by its
corner.
-/

namespace Mf

open Tex

/-! ## Assigning corners to curves (§491–§505) -/

/-- §492. Removes curves between `p` and `q` that stay in one place, and returns the knot that took the place of `q`. -/
private partial def removeDeadBetween (p q : Pointer) : Proc Pointer := proc do
  let r ← link p
  let x ← xCoord p
  let y ← yCoord p
  if x == (← rightX p) && y == (← rightY p) && x == (← leftX r) && y == (← leftY r) && x == (← xCoord r) && y == (← yCoord r) then
    removeCubic p
    if r == q then return p else removeDeadBetween p q
  else if r == q then return q
  else removeDeadBetween r q

/-- §493. Splits the curve after `p` at the time `t`, so that the new knot is certainly between both ends. -/
private def splitForOffset (p : Pointer) (t : Fraction) : Proc Unit := proc do
  let q ← link p
  splitCubic p t (← xCoord q) (← yCoord q)
  let r ← link p
  let within (v first last : Scaled) := if v < first then first else min v last
  setYCoord r (within (← yCoord r) (← yCoord p) (← yCoord q))
  setXCoord r (within (← xCoord r) (← xCoord p) (← xCoord q))

/-- §495. The derivative of a curve: the Bernstein coefficients of its x and y coordinates, all multiplied by the same number. -/
private structure Derivative where
  (x0 x1 x2 y0 y1 y2 : Int32)

/-- §498. The coefficients of a polynomial that is positive where the curve is less steep than the side of the pen from `w` to
`ww`. -/
@[inline] private def compareSlopes (w ww : Pointer) (d : Derivative) : MfM (Int32 × Int32 × Int32) := do
  let du := (← xCoord ww) - (← xCoord w)
  let dv := (← yCoord ww) - (← yCoord w)
  if abs du >= abs dv then
    let s ← makeFraction dv du
    return ((← takeFraction d.x0 s) - d.y0, (← takeFraction d.x1 s) - d.y1, (← takeFraction d.x2 s) - d.y2)
  let s ← makeFraction du dv
  return (d.x0 - (← takeFraction d.y0 s), d.x1 - (← takeFraction d.y1 s), d.x2 - (← takeFraction d.y2 s))

/-- §497. Splits the curve after `p`, which starts with offset number `k` out of `n`, the node `w`. The offsets that it needs only
increase if it is `rising`, or only decrease. -/
private partial def assignOffsets (p k w : Int32) (d : Derivative) (rising : Bool) (n : Int32) : Proc Unit := proc do
  setRightType p k
  if k == (if rising then n else 1) then return
  let ww ← if rising then link w else knil w
  let (t0, t1, t2) ← compareSlopes w ww d
  let t := crossingPoint t0 t1 t2
  if t >= fractionOne then return
  -- §499
  splitForOffset p t
  let p ← link p
  let x1 ← between t d.x1 d.x2
  let x0 ← between t (← between t d.x0 d.x1) x1
  let y1 ← between t d.y1 d.y2
  let y0 ← between t (← between t d.y0 d.y1) y1
  let mut d := { d with x0, x1, y0, y1 }
  let t := crossingPoint 0 (-(min (← between t t1 t2) 0)) (-t2)
  if t < fractionOne then
    splitForOffset p t
    setRightType (← link p) k
    let x1 ← between t d.x0 d.x1
    let x2 ← between t x1 (← between t d.x1 d.x2)
    let y1 ← between t d.y0 d.y1
    let y2 ← between t y1 (← between t d.y1 d.y2)
    d := { d with x1, x2, y1, y2 }
  assignOffsets p (if rising then k + 1 else k - 1) ww d rising n

/-- §502. The number and the node of the offset at the beginning of a curve that starts in the direction `(dx, dy)`. -/
private partial def firstOffset (dx dy n k w : Int32) : MfM (Int32 × Pointer) := do
  let next ← following
  if next == null then return (k, w)
  firstOffset dx dy n (k + 1) next
where
  following : Proc Pointer := proc do
    if k == n then return null
    let ww ← link w
    if abVsCd dy (abs ((← xCoord ww) - (← xCoord w))) dx (abs ((← yCoord ww) - (← yCoord w))) >= 0 then return ww
    return null

/-- §496. The derivative of the curve from `p` to `q`, or `none` if it stays in one place. -/
private partial def derivative? (p q : Pointer) : MfM (Option Derivative) := do
  let x0 := (← rightX p) - (← xCoord p)
  let x1 := (← leftX q) - (← rightX p)
  let x2 := (← xCoord q) - (← leftX q)
  let y0 := (← rightY p) - (← yCoord p)
  let y1 := (← leftY q) - (← rightY p)
  let y2 := (← yCoord q) - (← leftY q)
  let largest := [x1, x2, y0, y1, y2].foldl (fun size d => max size (abs d)) (abs x0)
  if largest == 0 then return none
  let k := shift largest 0
  return some { x0 := x0 <<< k, x1 := x1 <<< k, x2 := x2 <<< k, y0 := y0 <<< k, y1 := y1 <<< k, y2 := y2 <<< k }
where
  shift (d k : Int32) : Int32 := if d < fractionHalf then shift (d + d) (k + 1) else k

private def Derivative.negate (d : Derivative) : Derivative :=
  { x0 := -d.x0, x1 := -d.x1, x2 := -d.x2, y0 := -d.y0, y1 := -d.y1, y2 := -d.y2 }

/-- §494. Splits the curve from `p` to `q` into curves for single offsets out of the `n` in the list `first`, and puts the number of
its offset into the `rightType` of each. -/
private def splitForOffsets (n first p q : Int32) : Proc Unit := proc do
  if n <= 1 then return ← setRightType p 1
  let some d ← derivative? p q | return
  let dx := if d.x0 != 0 || d.y0 != 0 then d.x0 else if d.x1 != 0 || d.y1 != 0 then d.x1 else d.x2
  let dy := if d.x0 != 0 || d.y0 != 0 then d.y0 else if d.x1 != 0 || d.y1 != 0 then d.y1 else d.y2
  if dx == 0 then return ← assignOffsets p n (← knil (← knil first)) d.negate false n
  let (k, w) ← firstOffset dx dy n 1 (← link first)
  if k == 1 then return ← assignOffsets p k w d true n
  -- §503
  let ww ← knil w
  let (t0, t1, t2) ← compareSlopes w ww d
  let t := crossingPoint (-t0) (-t1) (-t2)
  if t >= fractionOne then return ← assignOffsets p k w d true n
  splitForOffset p t
  let r ← link p
  let x1a ← between t d.x0 d.x1
  let x1 ← between t d.x1 d.x2
  let x2a ← between t x1a x1
  let y1a ← between t d.y0 d.y1
  let y1 ← between t d.y1 d.y2
  let y2a ← between t y1a y1
  assignOffsets p k w { d with x1 := x1a, x2 := x2a, y1 := y1a, y2 := y2a } true n
  let mut d := { d with x0 := x2a, x1, y0 := y2a, y1 }
  let t := crossingPoint 0 (max (← between t t1 t2) 0) t2
  if t < fractionOne then
    -- §504
    splitForOffset r t
    let x1a ← between t d.x1 d.x2
    let x1 ← between t d.x0 d.x1
    let x0a ← between t x1 x1a
    let y1a ← between t d.y1 d.y2
    let y1 ← between t d.y0 d.y1
    let y0a ← between t y1 y1a
    assignOffsets (← link r) k w { d with x0 := x0a, x1 := x1a, y0 := y0a, y1 := y1a } true n
    d := { d with x1, x2 := x0a, y1, y2 := y0a }
  assignOffsets r (k - 1) ww d.negate false n

/-- §491. Splits the curves from `p` to the end of the octant so that each one has a single offset from the list `h`. -/
private partial def offsetPrep (h p : Pointer) : Proc Unit := proc do
  if (← rightType p) != endpoint then
    let q ← link p
    splitForOffsets (← info h) (← link h) p q
    offsetPrep h (← removeDeadBetween p q)

/-! ## Straight lines (§510) -/

/-- §510. Adds the edges of the line along which the pen's corner `w` goes to `ww` while its centre is at `p`. -/
private def skewLineEdges (octant p w ww : Int32) : Proc Unit := proc do
  if (← xCoord w) == (← xCoord ww) && (← yCoord w) == (← yCoord ww) then return
  let x ← xCoord p
  let y ← yCoord p
  let (x0, y0) := unskew (x + (← xCoord w)) (y + (← yCoord w)) octant
  let (x1, y1) := unskew (x + (← xCoord ww)) (y + (← yCoord ww)) octant
  if (← tracingEdges.get) > unity then
    printNl "@ retrograde line from "
    printTwo x0 y0
    print " to "
    printTwo x1 y1
    printNl ""
  lineEdges x0 y0 x1 y1

/-! ## The moves of an octant (§511–§523)

In every second octant, the coordinates have been exchanged once more than they have been negated, or the other way round. There
the envelope is on the left instead of on the right, and everything goes backwards: such an octant is `dual`.
-/

/-- §515, §520. Remembers that the envelope reaches column `m` in row `n`. -/
@[inline] private def recordColumn (dual : Bool) (n m : Int32) : MfM Unit := do
  let known ← envMove.get n
  if if dual then m < known else m > known then envMove.set n m

/-- §516, §522. Records the line from `(xx, yy)` to `(xp, yp)`, which is at column `m` when it leaves the first row. -/
private partial def recordLine (dual : Bool) (octant xx yy xp yp m : Int32) : Proc Unit := proc do
  let bottom := floorScaled (yy - yCorr octant)
  let rest := yp - yCorr octant - bottom
  if rest >= unity then rows m (unity - (yy - bottom)) rest
where
  rows (m y rest : Int32) : Proc Unit := proc do
    if dual then recordColumn dual (← movePtr.get) m
    let tx ← takeFraction (xp - xx) (← makeFraction y (yp - yy))
    let tx := if abVsCd tx (yp - yy) (xp - xx) y + xyCorr octant > 0 then tx - 1 else tx
    let m := floorUnscaled (xx + tx)
    if !dual then recordColumn dual (← movePtr.get) m
    let rest := rest - unity
    if dual then movePtr.incr
    if rest >= unity then
      if !dual then movePtr.incr
      rows m (y + unity) rest
    else if dual then recordColumn dual (← movePtr.get) m

/-- §512, §518. Makes the moves of the envelope from the knot `p` to `q`, and adds their edges to `curEdges`. The list `h` has the
offsets, and the envelope goes from one corner of the grid to another. -/
private partial def envelopeMoves (dual : Bool) (octant h p q : Int32) (start stop : Corner) : Proc Unit := proc do
  let count ← info h
  let outer ← link h
  let w ← if dual then knil outer else pure outer
  let ww ← if dual then pure outer else knil outer
  -- §513, §519
  let mm0 := floorUnscaled ((← xCoord p) + (← xCoord w) - xyCorr octant)
  let mm1 := floorUnscaled ((← xCoord q) + (← xCoord ww) - xyCorr octant)
  let height := stop.n - start.n
  if dual then
    for n in upTo 1 (height + 1) do envMove.set n mm1
    envMove.set 0 mm0
  else
    for n in upTo 0 (height - 1) do envMove.set n mm0
    envMove.set height mm1
  movePtr.set 0
  walk (if dual then 0 else count + 1) mm0 p (if dual then count + 1 else 0) w mm0 0 0
where
  /-- The curve from `r` on comes next. The corner of the pen is at `w`, which is offset number `k`, and `m` is the current column.
  At the end of the octant, the number of the offset is `final`. -/
  walk (final mm0 r k w m bottom top : Int32) : Proc Unit := proc do
    let kind ← if r == q then pure final else rightType r
    if kind != k then return ← turn final mm0 r k w m bottom top (kind > k)
    let bottom ← if r == p then movePtr.get else pure bottom
    if r == q then return ← insert mm0 bottom top
    let n ← movePtr.get
    move.set n 1
    curveMoves octant r (← xCoord w) (← yCoord w)
    let last ← movePtr.get
    let m ← transfer n last m
    let s ← link r
    walk final mm0 s k w m bottom (if s == q then last else top)
  /-- §514, §520. Records the moves of a curve, and returns the column where it ends. -/
  transfer (n last m : Int32) : Proc Int32 := proc do
    if dual then recordColumn dual n m
    let m := m + (← move.get n) - 1
    if !dual then recordColumn dual n m
    if n == last then return m else transfer (n + 1) last m
  /-- §515, §521. Goes to the next offset, or if not `up` to the previous one, while the path stays at `r`. -/
  turn (final mm0 r k w m bottom top : Int32) (up : Bool) : Proc Unit := proc do
    let x ← xCoord r
    let y := (← yCoord r) + halfUnit
    let xx := x + (← xCoord w)
    let yy := y + (← yCoord w)
    let isTraced := (← tracingEdges.get) > unity
    if isTraced then
      printNl "@ transition line "
      printInt k
      print ", from "
      printTwoTrue xx (yy - halfUnit) octant
    let k := if up then k + 1 else k - 1
    let w ← if up then link w else knil w
    let xp := x + (← xCoord w)
    let yp := y + (← yCoord w)
    if up != dual && yp != yy then recordLine dual octant xx yy xp yp m
    if isTraced then
      print " to "
      printTwoTrue xp (yp - halfUnit) octant
      printNl ""
    let m := floorUnscaled (xp - xyCorr octant)
    let n := floorUnscaled (yp - yCorr octant) - start.n
    movePtr.set n
    recordColumn dual n m
    walk final mm0 r k w m bottom top
  /-- §517, §523. -/
  insert (mm0 bottom top : Int32) : Proc Unit := proc do
    let shift := if dual then 1 else 0
    move.set 0 (start.d + (← envMove.get shift) - mm0)
    let last ← movePtr.get
    for n in upTo 1 last do move.set n ((← envMove.get (n + shift)) - (← envMove.get (n + shift - 1)) + 1)
    move.modify last (· - stop.d)
    if (← smoothing.get) > 0 then smoothMoves bottom top
    moveToEdges octant start.m start.n stop.m stop.n
    let transition ← rightTransition q
    let outer ← link h
    if dual then
      if transition == diagonalTransition then skewLineEdges octant q outer (← knil outer)
    else if transition == axisTransition then skewLineEdges octant q (← knil outer) outer

/-! ## The whole envelope (§506–§509) -/

/-- §509 -/
private def traceOctant (octant h p q w : Int32) : Proc Unit := proc do
  printNl "@ Octant "
  printOctant octant
  print " ("
  let count ← info h
  printInt count
  print " offset"
  if count != 1 then printChar 's'
  print "), from "
  printTwoTrue ((← xCoord p) + (← xCoord w)) ((← yCoord p) + (← yCoord w)) octant
  let outer ← link h
  let ww ← if (← rightTransition q) == diagonalTransition then knil outer else pure outer
  print " to "
  printTwoTrue ((← xCoord q) + (← xCoord ww)) ((← yCoord q) + (← yCoord ww)) octant

/-- §506. Fills the envelope of the cycle specification `spec` for the pen `curPen` in `curEdges`, and frees `spec`. -/
partial def fillEnvelope (spec : Pointer) : Proc Unit := proc do
  if (← tracingEdges.get) > 0 then beginEdgeTracing
  octants spec
  if (← tracingEdges.get) > 0 then endEdgeTracing
  tossKnotList spec
where
  octants (p : Pointer) : Proc Unit := proc do
    let octant ← leftOctant p
    let h := (← curPen.get) + octant
    let q ← endOfOctant p
    let outer ← link h
    let inner ← knil outer
    -- §508
    let w := if (← leftTransition p) == diagonalTransition then inner else outer
    if (← tracingEdges.get) > unity then traceOctant octant h p q w
    let dual := odd (octantNumber octant)
    let first := if dual then inner else outer
    let last := if dual then outer else inner
    if w != first then skewLineEdges octant p w first
    let start := endRound ((← xCoord p) + (← xCoord first)) ((← yCoord p) + (← yCoord first)) octant
    let stop := endRound ((← xCoord q) + (← xCoord last)) ((← yCoord q) + (← yCoord last)) octant
    if stop.n - start.n >= (← config (·.moveSize)) then overflow "move table size" (← config (·.moveSize))
    offsetPrep h p
    let q ← endOfOctant p
    envelopeMoves dual octant h p q start stop
    let next ← link q
    if next != spec then octants next

end Mf
