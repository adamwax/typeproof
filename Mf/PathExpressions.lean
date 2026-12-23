import Mf.Choices
import Mf.UnaryOperations

/-!
# Expressions for paths (§869–§891)

While a path is read, `p` is its first knot and `q` is its last one. In a knot whose direction or tension is not known so far, both
types are `openKnot`. `Mf.Choices` describes what comes after that.
-/

namespace Mf

open Tex

/-! ## Between two knots (§874–§884) -/

/-- §876–§878. Reads a direction in braces, and the token after it. Returns the type of a knot with this direction, whose value is
then in `curExp`. -/
private def scanDirection : Proc Int32 := proc do
  getXNext
  let t ← if (← curCmd.get) == curlCmd then curl else given
  if (← curCmd.get) != rightBraceCmd then
    missingErr "}"
    help #["I've scanned a direction spec for part of a path,", "so a right brace should have come next.",
      "I shall pretend that one was there."]
    backError
  getXNext
  return t
where
  /-- §876 -/
  curl : Proc Int32 := proc do
    getXNext
    scanExpression
    if (← curType.get) != knownType || (← curExp.get) < 0 then
      expErr "Improper curl has been replaced by 1"
      help #["A curl must be a known, nonnegative number."]
      putGetFlushError unity
    return curlKnot
  /-- §877 -/
  given : Proc Int32 := proc do
    scanExpression
    let (x, y) ← if (← curType.get) > pairType then coordinates else knownPair
    if x == 0 && y == 0 then return openKnot
    curExp.set (← nArg x y)
    return givenKnot
  /-- §878 -/
  coordinates : MfM (Scaled × Scaled) := do
    let x ← knownCoordinate "x"
    if (← curCmd.get) != commaCmd then
      missingErr ","
      help #["I've got the x coordinate of a path direction;", "will look for the y coordinate next."]
      backError
    getXNext
    scanExpression
    return (x, ← knownCoordinate "y")
  knownCoordinate (name : String) : Proc Scaled := proc do
    if (← curType.get) != knownType then
      expErr s!"Undefined {name} coordinate has been replaced by 0"
      helpCoordinates s!"a `known' {name} value"
      putGetFlushError 0
    curExp.get

/-- §882, §883. Reads a tension, which is negative if it comes after `atleast`. -/
private def scanTension : Proc Scaled := proc do
  getXNext
  let isAtLeast := (← curCmd.get) == atLeastCmd
  if isAtLeast then getXNext
  scanPrimary
  if (← curType.get) != knownType || (← curExp.get) < threeQuarterUnit then
    expErr "Improper tension has been set to 1"
    help #["The expression above should have been a number >=3/4."]
    putGetFlushError unity
  if isAtLeast then curExp.modify (- ·)
  curExp.get

/-- How a path arrives at its next knot. -/
private structure Arrival where
  /-- §874. The type of the knot on its left, called `t` in `mf.web`. -/
  kind : Int32 := openKnot
  /-- What the words for the left control point hold for this type. -/
  x : Scaled := 0
  y : Scaled := unity

/-- §881. Reads what comes after `..` to say how the path leaves the knot `q` and arrives at the next one. -/
private def scanJoin (q : Pointer) : MfM Arrival := do
  getXNext
  let arrival ← if (← curCmd.get) == tensionCmd then do
      -- §882
      let after ← scanTension
      setRightTension q after
      pure { y := ← if (← curCmd.get) == andCmd then scanTension else pure after }
    else if (← curCmd.get) == controlsCmd then do
      -- §884
      setRightType q explicitKnot
      getXNext
      scanPrimary
      let (x, y) ← knownPair
      setRightX q x
      setRightY q y
      let (x, y) ← if (← curCmd.get) != andCmd then pure (x, y) else do
        getXNext
        scanPrimary
        knownPair
      pure { kind := explicitKnot, x, y }
    else do
      setRightTension q unity
      backInput
      return {}
  if (← curCmd.get) != pathJoinCmd then
    missingErr ".."
    help #["A path join command should end with two dots."]
    backError
  return arrival

/-- §880. Reads the direction in which the path arrives at the next knot. -/
private def scanArrival (q : Pointer) (arrival : Arrival) : MfM Arrival := do
  let isExplicit := (← rightType q) == explicitKnot
  if (← curCmd.get) != leftBraceCmd then return if isExplicit then arrival else { arrival with kind := openKnot, x := 0 }
  let kind ← scanDirection
  if isExplicit then return { arrival with kind := explicitKnot }
  return { arrival with kind, x := ← curExp.get }

/-- §879. Reads the direction in which the path leaves the knot `q`. -/
private def leaveKnot (q : Pointer) : Proc Unit := proc do
  let kind ← scanDirection
  if kind != openKnot then
    let x ← curExp.get
    setRightType q kind
    setRightGiven q x
    if (← leftType q) == openKnot then
      setLeftType q kind
      setLeftGiven q x

/-! ## Joining paths (§869, §870, §885–§891) -/

/-- §870, §885. Opens the ends of the current expression, a path or a pair. Returns its first and its last knot. -/
private partial def openPath : MfM (Pointer × Pointer) := do
  let p ← if (← curType.get) == pathType then curExp.get else newKnot
  let q ← lastKnot p p
  let q ← if (← leftType p) == endpoint then pure q else do
    let r ← copyKnot p
    setLink q r
    pure r
  setLeftType p openKnot
  setRightType q openKnot
  return (p, q)
where
  lastKnot (p q : Pointer) : Proc Pointer := proc do
    let next ← link q
    if next == p then return q else lastKnot p next

/-- §887. Whether the knots `q` and `p` are at the same point, which `&` needs. -/
private def isSamePoint (q p : Pointer) : Proc Bool := proc do
  if (← xCoord q) == (← xCoord p) && (← yCoord q) == (← yCoord p) then return true
  printErr "Paths don't touch; `&' will be changed to `..'"
  help #["When you join paths `p&q', the ending point of p", "must be exactly equal to the starting point of q.",
    "So I'm going to pretend that you said `p..q' instead."]
  putGetError
  return false

/-- §887. Joins a path that ends at `q` to the one from `first` to `last`, and returns the last knot of the result. The knots `q` and
`first` become one if the paths are `spliced`. -/
private def joinPaths (q first last : Pointer) (arrival : Arrival) (spliced : Bool) : Proc Pointer := proc do
  let { kind, x, y } := arrival
  -- §889
  if (← rightType first) == openKnot && (kind == curlKnot || kind == givenKnot) then
    setRightType first kind
    setRightGiven first x
  if spliced then
    -- §890
    if (← leftType q) == openKnot && (← rightType q) == openKnot then
      setLeftType q curlKnot
      setLeftCurl q unity
    if (← rightType first) == openKnot && kind == openKnot then
      setRightType first curlKnot
      setRightCurl first unity
    setRightType q (← rightType first)
    setLink q (← link first)
    setRightX q (← rightX first)
    setRightY q (← rightY first)
    freeNode first knotNodeSize
    return if last == first then q else last
  -- §888
  let before ← leftType q
  if (← rightType q) == openKnot && (before == curlKnot || before == givenKnot) then
    setRightType q before
    setRightGiven q (← leftGiven q)
  setLink q first
  setLeftY first y
  if kind != openKnot then
    setLeftX first x
    setLeftType first kind
  return last

/-- §869. Reads the rest of a path that starts with the value in the capsule `first`. If this has the wrong type, it becomes the
current expression, and the result is `false`. -/
partial def scanPath (first : Pointer) : Proc Bool := proc do
  unstashCurExp first
  let t ← curType.get
  if t != pairType && t != pathType then return false
  let (p, q) ← openPath
  curves p q
  return true
where
  curves (p q : Pointer) : Proc Unit := proc do
    -- §874
    if (← curCmd.get) == leftBraceCmd then leaveKnot q
    let cmd ← curCmd.get
    if cmd != pathJoinCmd && cmd != ampersandCmd then return ← finish p q
    let arrival ← if cmd == pathJoinCmd then scanJoin q else pure {}
    getXNext
    let arrival ← scanArrival q arrival
    if (← curCmd.get) == cycleCmd then
      -- §886
      getXNext
      let spliced ← if cmd == ampersandCmd && p != q then isSamePoint q p else pure false
      if cmd == ampersandCmd && !spliced then setRightTension q unity
      let last ← joinPaths q p p arrival spliced
      return ← setPath (if spliced then last else p)
    scanTertiary
    let (first, last) ← openPath
    let spliced ← if cmd == ampersandCmd then isSamePoint q first else pure false
    if cmd == ampersandCmd && !spliced then setRightTension q unity
    let last ← joinPaths q first last arrival spliced
    let next ← curCmd.get
    if next >= minExpressionCommand && next <= ampersandCmd then curves p last else finish p last
  /-- §891. Ends a path that is not a cycle. -/
  finish (p q : Pointer) : Proc Unit := proc do
    setLeftType p endpoint
    if (← rightType p) == openKnot then
      setRightType p curlKnot
      setRightCurl p unity
    setRightType q endpoint
    if (← leftType q) == openKnot then
      setLeftType q curlKnot
      setLeftCurl q unity
    setLink q p
    setPath p
  setPath (p : Pointer) : Proc Unit := proc do
    makeChoices p
    curType.set pathType
    curExp.set p

end Mf
