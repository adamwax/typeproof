import Mf.Octants

/-!
# Autorounding (§426–§446)

A curve looks best if it is horizontal, vertical or diagonal where the grid of pixels has a line. So the places where it is get
moved to such a line, and everything between them is stretched. The tables `before` and `after` have the coordinate of each such
place, and `nodeToRound` the knot.
-/

namespace Mf

open Tex

/-! ## The tables (§426–§432) -/

/-- §429 -/
private def beforeAndAfter (b a : Scaled) (p : Pointer) : Proc Unit := proc do
  let k ← curRoundingPtr.get
  if k == (← maxRoundingPtr.get) then
    if k < (← config (·.maxWiggle)) then maxRoundingPtr.incr
    else overflow "rounding table size" (← config (·.maxWiggle))
  after.set k a
  before.set k b
  nodeToRound.set k p
  curRoundingPtr.set (k + 1)

/-- Makes the entry after the last one the same as the first. -/
private def wrapAround (n : Int32) : MfM Unit := do
  before.set n (← before.get 0)
  nodeToRound.set n (← nodeToRound.get 0)

/-- Takes back the rounding of places number `k` and `k + 1` out of `n`. -/
private def takeBack (n k : Int32) : Proc Unit := proc do
  after.set k (← before.get k)
  let next := if k == n - 1 then 0 else k + 1
  after.set next (← before.get next)

/-- §426. Takes back what would change the order of two places or stretch the distance between them to more than twice. -/
private partial def makeSafe (n : Int32) : Proc Unit := proc do
  wrapAround n
  iterate
where
  iterate : Proc Unit := proc do
    after.set n (← after.get 0)
    let mut allSafe := true
    let mut nextA ← after.get 0
    for k in upTo 0 (n - 1) do
      let deltaB := (← before.get (k + 1)) - (← before.get k)
      let a ← after.get (k + 1)
      let deltaA := if deltaB >= 0 then a - nextA else nextA - a
      nextA := a
      if deltaA < 0 || deltaA > abs (deltaB + deltaB) then
        allSafe := false
        takeBack n k
    if !allSafe then iterate

/-- §431. The number `a` closest to `b` for which `a + o` is a multiple of `curGran`. -/
private def goodVal (b o : Scaled) : Proc Scaled := proc do
  let gran ← curGran.get
  let a := b + o
  let a := if a >= 0 then a - a % gran - o else a + (-(a + 1)) % gran - gran + 1 - o
  return if b - a < a + gran - b then a else a + gran

/-- §432. A good place for both edges of a pen that are at `u` and `v` from its centre. -/
private def compromise (u v : Scaled) : Proc Scaled := proc do return half (← goodVal (u + u) (-u - v))

/-! ## Horizontal and vertical tangents (§433–§439) -/

/-- §435. How far the current pen reaches in the direction of the first corner of an octant. -/
private def penEdge (octant : Int32) : Proc Scaled := proc do yCoord (← link ((← curPen.get) + octant))

/-- §434, §437. Whether the coordinate has been negated in this octant. -/
@[inline] private def isNegated (axis octant : Int32) : Bool := if axis == 0 then isXNegated octant else isYNegated octant

/-- §434, §437. Finds a good place for the knot `q` after `p`, if the curve turns back there. -/
private def roundTurn (axis p q : Int32) : Proc Unit := proc do
  let isBack := isNegated axis (← rightType q)
  if isNegated axis (← rightType p) == isBack then return
  let v ← coord axis q
  let b := if isBack then -v else v
  let mut a := b
  if abs (v - (← rightCoord axis q)) < 655 || abs (v + (← leftCoord axis q)) < 655 then
    let far := if axis == 0 then secondOctant else fourthOctant
    let near := if axis == 0 then seventhOctant else firstOctant
    let edge ← if (← curPen.get) == nullPen then pure 0
      else if (← curPathType.get) == doublePathCode then compromise (← penEdge far) (← penEdge near)
      else penEdge (if isBack then far else near)
    a := ← goodVal b edge
  let limit ← maxAllowed.get
  beforeAndAfter b (if a > limit then limit else if a < -limit then -limit else a) q

/-- §433. Rounds the coordinates of one axis. -/
private partial def roundAxis (axis : Int32) : Proc Unit := proc do
  let start ← curSpec.get
  curRoundingPtr.set 0
  findTurns start start
  let n ← curRoundingPtr.get
  if n > 0 then
    makeSafe n
    for k in downTo (n - 1) 0 do stretch k
where
  findTurns (start p : Pointer) : Proc Unit := proc do
    let q ← link p
    roundTurn axis p q
    if q != start then findTurns start q
  /-- §436, §439. Stretches everything between the places `k` and `k + 1`. -/
  stretch (k : Int32) : Proc Unit := proc do
    let b ← before.get k
    let a ← after.get k
    let bb ← before.get (k + 1)
    let aa ← after.get (k + 1)
    if a != b || aa != bb then
      let p ← nodeToRound.get k
      let isBack := isNegated axis (← rightType p)
      let alpha ← if b == bb then pure fractionOne else makeFraction (aa - a) (bb - b)
      curves alpha (if isBack then -b else b) (if isBack then -a else a) (← nodeToRound.get (k + 1)) p
  curves (alpha b a stop p : Int32) : Proc Unit := proc do
    setCoord axis p ((← takeFraction alpha ((← coord axis p) - b)) + a)
    setRightCoord axis p ((← takeFraction alpha ((← rightCoord axis p) - b)) + a)
    let q ← link p
    setLeftCoord axis q ((← takeFraction alpha ((← leftCoord axis q) - b)) + a)
    if q != stop then curves alpha b a stop q

/-- §430, §433. Rounds where the curve is horizontal or vertical. -/
def xyRound : Proc Unit := proc do
  let g := abs (← granularity.get)
  curGran.set (if g == 0 then unity else g)
  roundAxis 0
  roundAxis 1

/-! ## Diagonal tangents (§440–§446) -/

/-- §442. How far the current pen reaches in the direction of the diagonal of an octant. -/
private def diagOffset (octant : Int32) : Proc Scaled := proc do xCoord (← knil (← link ((← curPen.get) + octant)))

/-- §443. The compromise for both sides of the curve. -/
private def diagCompromise (octant : Int32) : Proc Scaled := proc do
  if octant == firstOctant || octant == secondOctant then sides firstOctant fifthOctant
  else if octant == fifthOctant || octant == sixthOctant then return -(← sides firstOctant fifthOctant)
  else if octant == thirdOctant || octant == fourthOctant then sides fourthOctant eighthOctant
  else return -(← sides fourthOctant eighthOctant)
where
  sides (one other : Int32) : Proc Scaled := proc do compromise (← diagOffset one) (-(← diagOffset other))

/-- §441, §442. Finds a good place for the knot `q` after `p`, if it is in another octant. -/
private def roundDiagonal (p q : Pointer) : Proc Unit := proc do
  let octant ← rightType q
  let previous ← rightType p
  if previous == octant then return
  let x ← xCoord q
  let b := if isSwitched octant then -x else x
  let mut a := b
  if abs (octant - previous) == switchXAndY && (abs (x - (← rightX q)) < 655 || abs (x + (← leftX q)) < 655) then
    let edge ← if (← curPen.get) == nullPen then pure 0
      else if (← curPathType.get) == doublePathCode then diagCompromise octant
      else
        let offset ← diagOffset octant
        pure (if isSwitched octant then -offset else offset)
    a := ← goodVal (if odd octant then b else b - 1) (edge + half (← curGran.get))
  beforeAndAfter b a q

/-- §445. The skewed coordinates of two places that follow each other, before and after rounding: x goes from `b` to `a` at the
first one and from `bb` to `aa` at the second one, and y from `d` to `c` and from `dd` to `cc`. -/
private structure Diagonal where
  (a b c d aa bb cc dd : Scaled)

/-- §445. Both coordinates of the places `k` and `k + 1`, where x goes to `a` and `aa`. Before rounding, the first place was at
`(firstX, firstY)`. -/
private def bothCoordinates (firstX firstY k a aa : Int32) : MfM Diagonal := do
  let p ← nodeToRound.get k
  let pp ← nodeToRound.get (k + 1)
  let isFirst := pp == (← nodeToRound.get 0)
  let octant ← rightType p
  let isBack := isSwitched octant
  let turn (x : Scaled) := if isBack then -x else x
  let b := turn (← before.get k)
  let a := turn a
  let bb ← before.get (k + 1)
  let d ← yCoord p
  let c := d - half (if odd (a - b) then if isBack then a - b - 1 else a - b + 1 else a - b)
  if aa == bb then
    let x ← if isFirst then pure firstX else xCoord pp
    let y ← if isFirst then pure firstY else yCoord pp
    let (bb, dd) := reskew x y (← rightType pp) octant
    return { a, b, c, d, aa := bb, bb, cc := dd, dd }
  let bb := turn bb
  let aa := turn aa
  let dd := (← if isFirst then pure firstY else yCoord pp) - bb
  let change := aa - bb
  let cc := dd - half (if odd change then if isBack then change + 1 else change - 1 else change)
  return { a, b, c, d, aa, bb, cc, dd }

/-- §440. Rounds where the curve goes in a diagonal direction. -/
partial def diagRound : Proc Unit := proc do
  let start ← curSpec.get
  curRoundingPtr.set 0
  findTurns start start
  let n ← curRoundingPtr.get
  if n > 0 then
    let first ← nodeToRound.get 0
    let x ← xCoord first
    let y ← yCoord first
    wrapAround n
    makeDiagonalsSafe x y n
    -- §444
    for k in upTo 0 (n - 1) do
      let a ← after.get k
      let aa ← after.get (k + 1)
      if a != (← before.get k) || aa != (← before.get (k + 1)) then
        let r ← bothCoordinates x y k a aa
        let alpha ← if r.b == r.bb then pure fractionOne else makeFraction (r.aa - r.a) (r.bb - r.b)
        let beta ← if r.d == r.dd then pure fractionOne else makeFraction (r.cc - r.c) (r.dd - r.d)
        stretch alpha beta r.a r.b r.c r.d (← nodeToRound.get (k + 1)) (← nodeToRound.get k)
where
  findTurns (start p : Pointer) : Proc Unit := proc do
    let q ← link p
    roundDiagonal p q
    if q != start then findTurns start q
  /-- §446. Takes back what would change the order of two places or stretch the distance between them too much. -/
  makeDiagonalsSafe (x y n : Int32) : Proc Unit := proc do
    after.set n (← after.get 0)
    let mut allSafe := true
    let mut nextA ← after.get 0
    for k in upTo 0 (n - 1) do
      let a := nextA
      nextA := ← after.get (k + 1)
      if a != (← before.get k) || nextA != (← before.get (k + 1)) then
        let r ← bothCoordinates x y k a nextA
        if r.aa < r.a || r.cc < r.c || r.aa - r.a > 2 * (r.bb - r.b) || r.cc - r.c > 2 * (r.dd - r.d) then
          allSafe := false
          takeBack n k
    if !allSafe then makeDiagonalsSafe x y n
  stretch (alpha beta a b c d stop p : Int32) : Proc Unit := proc do
    setXCoord p ((← takeFraction alpha ((← xCoord p) - b)) + a)
    setYCoord p ((← takeFraction beta ((← yCoord p) - d)) + c)
    setRightX p ((← takeFraction alpha ((← rightX p) - b)) + a)
    setRightY p ((← takeFraction beta ((← rightY p) - d)) + c)
    let q ← link p
    setLeftX q ((← takeFraction alpha ((← leftX q) - b)) + a)
    setLeftY q ((← takeFraction beta ((← leftY q) - d)) + c)
    if q != stop then stretch alpha beta a b c d stop q

end Mf
