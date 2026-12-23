import Mf.Contours

/-!
# Pens (§469–§489)

A pen is a convex polygon. For each octant, it has the list of the corners that touch an envelope while the path goes in
that octant, in the coordinates of the octant.
-/

namespace Mf

open Tex

/-- §475. The pen that is a single point. -/
def initializeNullPen : Proc Unit := proc do
  setRefCount nullPen null
  setLink nullPen null
  for octant in upTo 1 8 do
    setInfo (nullPen + octant) 1
    setLink (nullPen + octant) nullCoords
  setMaxOffset nullPen 0
  setLink nullCoords nullCoords
  setKnil nullCoords nullCoords
  setXCoord nullCoords 0
  setYCoord nullCoords 0

/-- §473, §484. The corners of the pen `p`, counterclockwise. -/
private def corners (p : Pointer) : MfM (Array (Scaled × Scaled)) := do
  let mut corners := #[]
  for k in upTo 0 7 do
    let octant := octantCode k
    let isBackwards := odd k
    let mut w ← link (p + octant)
    if isBackwards then w := ← knil w
    for _ in upTo 0 (← info (p + octant)) do
      let next ← if isBackwards then knil w else link w
      let x ← xCoord next
      let y ← yCoord next
      if x != (← xCoord w) || y != (← yCoord w) then corners := corners.push (unskew x y octant)
      w := next
  if corners.isEmpty then
    let w ← link (p + firstOctant)
    return #[unskew (← xCoord w) (← yCoord w) firstOctant]
  return corners

/-- §473 -/
def printPen (p : Pointer) (comment : String) (startsLine : Bool) : Proc Unit := proc do
  printDiagnostic "Pen polygon" comment startsLine
  printLn
  let mut isFirst := true
  for (x, y) in ← corners p do
    if !isFirst then printNl " .. "
    isFirst := false
    printTwo x y
  printNl " .. cycle"
  endDiagnostic true

/-! ## Making pens (§476–§483) -/

/-- §476. Inserts a copy of the offset `w` after it. -/
private def dupOffset (w : Pointer) : Proc Unit := proc do
  let r ← getNode coordNodeSize
  let next ← link w
  setXCoord r (← xCoord w)
  setYCoord r (← yCoord w)
  setLink r next
  setKnil next r
  setKnil r w
  setLink w r

/-- §480. The octant of a direction. Opposite directions have opposite octants. -/
private def octantOf (dx dy : Scaled) : Int32 :=
  let octant := if dx > 0 || dx == 0 && dy > 0 then firstOctant else firstOctant + negateX
  let octant := if dy < 0 then octant + negateY else if dy == 0 && octant > firstOctant then octant + negateY else octant
  if abs dx < abs dy then octant + switchXAndY else octant

/-- §478. Reports that a path cannot become a pen. Its largest coordinate so far is `size`. -/
private def rejectPen (size : Scaled) : Proc Pointer := proc do
  if size >= fractionOne - halfUnit then
    printErr "Pen too large"
    help #["The cycle you specified has a coordinate of 4095.5 or more.",
      "So I've replaced it by the trivial path `(0,0)..cycle'."]
  else
    printErr "Pen cycle must be convex"
    help #["The cycle you specified either has consecutive equal points",
      "or turns right or turns through more than 360 degrees.",
      "So I've replaced it by the trivial path `(0,0)..cycle'."]
  putGetError
  return nullPen

/-- §481–§483. Makes the list of offsets for octant number `k` of the pen `p`. The first one is the knot `q`, and the last one,
which is also the first of the next octant, is returned. -/
private partial def offsetsOf (p k q : Int32) : Proc Pointer := proc do
  let first ← offset q
  setLink (p + octant) first
  collect q first 0
where
  octant : Int32 := octantCode k
  offset (q : Pointer) : Proc Pointer := proc do
    let r ← getNode coordNodeSize
    let (x, y) := skew (← xCoord q) (← yCoord q) octant
    setXCoord r x
    setYCoord r y
    return r
  join (w r : Pointer) : Proc Unit := proc do
    setLink w r
    setKnil r w
  collect (q w n : Int32) : Proc Pointer := proc do
    if (← rightType q) != octant then
      finish w n
      return q
    let q ← link q
    let r ← offset q
    if odd k then join r w else join w r
    collect q r (n + 1)
  /-- §483. Closes the ring of `n` + 1 offsets, whose last one is `w`, and doubles those at the ends if the pen has no horizontal
  or vertical line there. -/
  finish (w n : Int32) : Proc Unit := proc do
    let h := p + octant
    let first ← link h
    if odd k then
      join first w
      setLink h w
    else join w first
    let r ← link h
    let mut n := n
    if n == 0 || (← yCoord r) != (← yCoord (← link r)) then
      dupOffset r
      n := n + 1
    let r ← knil r
    if (← xCoord r) != (← xCoord (← knil r)) then dupOffset r else n := n - 1
    if n >= 255 then overflow "pen polygon size" 255
    setInfo h n

/-- §477. Makes a pen from the knots of the cycle `h`. -/
partial def makePen (h : Pointer) : Proc Pointer := proc do
  let q ← link h
  let size := abs (← xCoord h)
  let p ← if q == h then do
      setRightType h 0
      construct h (max size (abs (← yCoord h)))
    else stamp h q 0 null size
  if (← tracingPens.get) > 0 then printPen p " (newly created)" true
  return p
where
  /-- §479. Puts the octant of each line of the polygon, from the one between `q` and `r` on, into its first knot. The line before
  had octant number `o`, and the first octant began at `start`, unless that is null. -/
  stamp (q r o start size : Int32) : Proc Pointer := proc do
    let s ← link r
    let size := max size (max (abs (← xCoord r)) (abs (← yCoord r)))
    let dx := (← xCoord r) - (← xCoord q)
    let dy := (← yCoord r) - (← yCoord q)
    if dx == 0 && dy == 0 then return ← rejectPen size
    if abVsCd dx ((← yCoord s) - (← yCoord r)) dy ((← xCoord s) - (← xCoord r)) < 0 then return ← rejectPen size
    let octant := octantOf dx dy
    setRightType q octant
    let number := octantNumber octant + 1
    if o > number && start != null then return ← rejectPen size
    let start := if o > number then q else start
    if q == h && start != null then construct start size else stamp r s number start size
  construct (start size : Int32) : Proc Pointer := proc do
    if size >= fractionOne - halfUnit then return ← rejectPen size
    let p ← getNode penNodeSize
    setMaxOffset p size
    setRefCount p null
    if (← link start) != start then setLink p (null + 1)
    let mut q := start
    for k in upTo 0 7 do q := ← offsetsOf p k q
    return p

/-! ## Using pens (§484–§489) -/

/-- §486. A knot that has its control points in the same place. -/
def trivialKnot (x y : Scaled) : Proc Pointer := proc do
  let p ← getNode knotNodeSize
  setLeftType p explicitKnot
  setRightType p explicitKnot
  setXCoord p x
  setLeftX p x
  setRightX p x
  setYCoord p y
  setLeftY p y
  setRightY p y
  return p

/-- §484. The polygon of a pen as a path. -/
def makePath (pen : Pointer) : Proc Pointer := proc do
  let head ← tempHead
  let mut p := head
  for (x, y) in ← corners pen do
    let q ← trivialKnot x y
    setLink p q
    p := q
  let first ← link head
  setLink p first
  return first

/-- §487. Frees a pen. -/
partial def tossPen (p : Pointer) : Proc Unit := proc do
  if p != nullPen then
    for k in upTo 1 8 do
      let first ← link (p + k)
      offsets first first
    freeNode p penNodeSize
where
  offsets (first w : Pointer) : Proc Unit := proc do
    let next ← link w
    freeNode w coordNodeSize
    if next != first then offsets first next

/-- §487 -/
@[inline] def addPenRef (p : Pointer) : MfM Unit := do setRefCount p ((← refCount p) + 1)
/-- §487. Forgets one of the references to the pen `p`. -/
def deletePenRef (p : Pointer) : Proc Unit := proc do
  let count ← refCount p
  if count == null then tossPen p else setRefCount p (count - 1)

/-- §488. The point of the pen `p` that touches an envelope where the path goes in the direction `(x, y)`. -/
partial def findOffset (x y : Scaled) (p : Pointer) : MfM (Scaled × Scaled) := do
  if x == 0 && y == 0 then return (0, 0)
  let isXNegated := x < 0 || x == 0 && y < 0
  let octant := if isXNegated then firstOctant + negateX else firstOctant
  let octant := if y < 0 || x < 0 && y == 0 then octant + negateY else octant
  let x := abs x
  let y := abs y
  let octant := if x >= y then octant else octant + switchXAndY
  let h := p + octant
  let sign := if odd (octantNumber octant) then 1 else -1
  let w ← search (if x >= y then x - y else y - x) (min x y) sign (← link (← link h)) (← info h)
  return unskew (← xCoord w) (← yCoord w) octant
where
  search (x y sign w n : Int32) : Proc Pointer := proc do
    if n <= 1 then return w
    let next ← link w
    if abVsCd x ((← yCoord next) - (← yCoord w)) y ((← xCoord next) - (← xCoord w)) != sign then return w
    search x y sign next (n - 1)

end Mf
