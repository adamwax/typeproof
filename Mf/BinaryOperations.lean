import Mf.Directions
import Mf.Intersections
import Mf.Transformations

/-!
# Operations with two operands (§922–§928, §940, §951, §975–§988)

The first operand is in the capsule `p`, and the second one is the current expression, which becomes the result.
-/

namespace Mf

open Tex

/-! ## Strings (§976, §977) -/

/-- §976. Puts the current expression behind the string `a`. -/
private def concatenate (a : StrNumber) : Proc Unit := proc do
  let b ← curExp.get
  strRoom ((← length a) + (← length b))
  for s in [a, b] do
    for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do appendChar (← poolChar k)
  curExp.set (← makeString)
  deleteStrRef b

/-- §977. Takes the part of the current expression between two positions, backwards if the first one is the larger one. -/
private def chopString (first last : Int32) : Proc Unit := proc do
  let s ← curExp.get
  let size ← length s
  let a := max 0 (min size (min first last))
  let b := max 0 (min size (max first last))
  let start ← strStart.get s
  strRoom (b - a)
  if first > last then for k in downTo (start + b - 1) (start + a) do appendChar (← poolChar k)
  else for k in upTo (start + a) (start + b - 1) do appendChar (← poolChar k)
  curExp.set (← makeString)
  deleteStrRef s

/-! ## Paths and pens (§978–§988) -/

/-- §982. Makes the current expression a pair. -/
private def setPair (x y : Scaled) : Proc Unit := proc do
  let p ← getNode valueNodeSize
  flushCurExp p
  curType.set pairType
  setKind p pairType capsuleName
  initBigNode p
  let q ← value p
  setType (xPartLoc q) knownType
  setValue (xPartLoc q) x
  setType (yPartLoc q) knownType
  setValue (yPartLoc q) y

/-- The knot that is `v` curves after `p`, and the rest of `v`, which is less than `unity`. -/
private partial def knotAt (p : Pointer) (v : Scaled) : MfM (Pointer × Scaled) := do
  if v < unity then return (p, v) else knotAt (← link p) (v - unity)

/-- §981, §986. Puts a knot into the curve that begins at `p`, at the time `t`, and returns it. -/
private def splitAt (p : Pointer) (t : Scaled) : Proc Pointer := proc do
  let q ← link p
  splitCubic p (t * 4096) (← xCoord q) (← yCoord q)
  link p

/-- §985. Finds the point at the time `v` of a path, or one of the two control points there. -/
private def findPoint (v : Scaled) (c : Int32) : Proc Unit := proc do
  let path ← curExp.get
  let n ← pathLength path
  let isCycle := (← leftType path) != endpoint
  let v := if n == 0 then 0
    else if v < 0 then if isCycle then n - 1 - (-v - 1) % n else 0
    else if v > n then if isCycle then v % n else n
    else v
  let (p, rest) ← knotAt path v
  let p ← if rest != 0 then splitAt p rest else pure p
  -- §987
  if c == precontrolOp && (← leftType p) != endpoint then setPair (← leftX p) (← leftY p)
  else if c == postcontrolOp && (← rightType p) != endpoint then setPair (← rightX p) (← rightY p)
  else setPair (← xCoord p) (← yCoord p)

/-- §978. Takes the part of a path between two times, backwards if the first one is the larger one. -/
private partial def chopPath (first last : Scaled) : Proc Unit := proc do
  let path ← curExp.get
  let n ← pathLength path
  let isCycle := (← leftType path) != endpoint
  -- §979
  let a := min first last
  let b := max first last
  let (a, b) := if isCycle then
      let turns := if a < 0 then (-a + n - 1) / n else if b > n then -(a / n) else 0
      (a + turns * n, b + turns * n)
    else (max 0 (min n a), max 0 (min n b))
  let whole := a / unity * unity
  let (q, a) ← knotAt path a
  let b := b - whole
  let (pp, qq) ← if a == b then emptyPart q a else part q a b
  setLeftType pp endpoint
  setRightType qq endpoint
  setLink qq pp
  tossKnotList path
  if first > last then
    let p ← reversedCopy pp
    curExp.set (← link p)
    tossKnotList pp
  else curExp.set pp
where
  /-- §981 -/
  emptyPart (q : Pointer) (a : Scaled) : MfM (Pointer × Pointer) := do
    let q ← if a > 0 then splitAt q a else pure q
    let p ← copyKnot q
    return (p, p)
  /-- §980. The first and the last knot of a copy from the time `a` of the curve after `q` to the time `b`. -/
  part (q : Pointer) (a b : Scaled) : MfM (Pointer × Pointer) := do
    let first ← copyKnot q
    let (beforeLast, last, b) ← copyKnots q first b
    if a == 0 then return ← cutEnd first beforeLast last b
    let start ← splitAt first a
    freeNode first knotNodeSize
    if beforeLast == first then cutEnd start start last (← makeScaled b (unity - a)) else cutEnd start beforeLast last b
  copyKnots (q last : Pointer) (b : Scaled) : MfM (Pointer × Pointer × Scaled) := do
    let q ← link q
    let next ← copyKnot q
    setLink last next
    let b := b - unity
    if b <= 0 then return (last, next, b) else copyKnots q next b
  cutEnd (first beforeLast last : Pointer) (b : Scaled) : MfM (Pointer × Pointer) := do
    if b >= 0 then return (first, last)
    let stop ← splitAt beforeLast (b + unity)
    freeNode last knotNodeSize
    return (first, stop)

/-- §988. Finds where two paths meet. -/
private def intersect (p : Pointer) : Proc Pointer := proc do
  let p ← if (← type p) != pairType then pure p else do
    let q ← stashCurExp
    unstashCurExp p
    pairToPath
    let p ← stashCurExp
    unstashCurExp q
    pure p
  if (← curType.get) == pairType then pairToPath
  if (← curType.get) == pathType && (← type p) == pathType then
    pathIntersection (← value p) (← curExp.get)
    setPair (← curT.get) (← curTt.get)
  else badBinary p intersectOp
  return p

/-- §975, §983. Does an operation that is followed by `of`. -/
private def doOfOperation (p : Pointer) (c : Int32) : Proc Unit := proc do
  if c != substringOp && c != penOffsetOp && (← curType.get) == pairType then pairToPath
  if c == penOffsetOp && (← curType.get) == futurePenType then materializePen
  let t ← curType.get
  if t != (if c == substringOp then stringType else if c == penOffsetOp then penType else pathType) then
    return ← badBinary p c
  let s ← type p
  let v ← value p
  if c == pointOp || c == precontrolOp || c == postcontrolOp then
    return ← if s == knownType then findPoint v c else badBinary p c
  if !(← nicePair p s) then return ← badBinary p c
  let x ← value (xPartLoc v)
  let y ← value (yPartLoc v)
  if c == substringOp then chopString (roundUnscaled x) (roundUnscaled y)
  else if c == subpathOp then chopPath x y
  else if c == directionTimeOp then flushCurExp (← findDirectionTime x y (← curExp.get))
  else
    -- §984
    let (x, y) ← findOffset x y (← curExp.get)
    setPair x y

/-! ## All operations (§922) -/

/-- §924 -/
private def traceBinary (p : Pointer) (c : Int32) : Proc Unit := proc do
  beginDiagnostic
  printNl "{("
  printExp p 0
  printChar ')'
  printOp c
  printChar '('
  printExp null 0
  print ")}"
  endDiagnostic false

/-- §952. Applies a transformation. Returns whether `p` has been freed. -/
private def transform (p : Pointer) (c : Int32) : Proc Bool := proc do
  let t ← type p
  if t == pathType || t == futurePenType || t == penType then
    transformPath p c
    return true
  if t == pictureType then
    transformEdges p c
    return true
  if t == pairType || t == transformType then transformBigNode p c else badBinary p c
  return false

/-- Does an operation on operands that are not independent. The capsule `p` is freed. -/
private def applyBinary (p : Pointer) (c : Int32) : Proc Unit := proc do
  if c == timesOp then
    if ← multiply p then return
    freeCapsule p
  else if c == overOp then
    if ← divideValues p then return
    freeCapsule p
  else if c >= rotatedByOp && c <= zScaledOp then
    if ← transform p c then return
    freeCapsule p
  else if c == intersectOp then freeCapsule (← intersect p)
  else
    let t ← curType.get
    let s ← type p
    let v ← curExp.get
    if c == plusOp || c == minusOp then addOrSubtractValues p c
    else if c >= lessThanOp && c <= unequalToOp then compareValues p c
    else if c == andOp || c == orOp then
      -- §940
      if t != booleanType || s != booleanType then badBinary p c
      else if (← value p) == (if c == andOp then falseOp else trueOp) then curExp.set (← value p)
    else if c == pythagAddOp || c == pythagSubOp then
      -- §951
      if t != knownType || s != knownType then badBinary p c
      else curExp.set (← if c == pythagAddOp then pythAdd (← value p) v else pythSub (← value p) v)
    else if c == concatenateOp then
      if t == stringType && s == stringType then concatenate (← value p) else badBinary p c
    else doOfOperation p c
    freeCapsule p

/-- §922. Does an operation that has two operands, and frees the capsule `p` with the first one. -/
def doBinary (p : Pointer) (c : Int32) : Proc Unit := proc do
  checkArith
  if (← tracingCommands.get) > two then traceBinary p c
  -- §926
  let isTarnishedP ← isTarnished (← type p) p
  let operand ← if isTarnishedP then do
      let q ← stashCurExp
      makeExpCopy p
      let copy ← stashCurExp
      unstashCurExp q
      pure copy
    else pure p
  -- §927
  let v ← curExp.get
  let isTarnishedV ← isTarnished (← curType.get) v
  if isTarnishedV then makeExpCopy v
  applyBinary operand c
  checkArith
  -- §925
  if isTarnishedP then freeCapsule p
  if isTarnishedV then freeCapsule v

end Mf
