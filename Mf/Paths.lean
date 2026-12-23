import Mf.Variables

/-!
# Paths (§255–§268)

A path is a ring of knots, whose types tell how the curve arrives at a knot and leaves it. In a path that is not a cycle,
the last knot links to the first, and both ends have the type `endpoint`.
-/

namespace Mf

open Tex

/-- §256, §259. Prints the unit vector in the direction `a`. -/
private def printDirection (a : Angle) : Proc Unit := proc do
  nSinCos a
  printChar '{'
  printScaled (← nCos.get)
  printChar ','
  printScaled (← nSin.get)
  printChar '}'

private def printCurl (curl : Scaled) : Proc Unit := proc do
  print "{curl "
  printScaled curl
  printChar '}'

/-- §258. Prints the curve from knot `p` to knot `q`, except for what is known about its direction at `q`. -/
private def printCurve (p q : Pointer) : Proc Unit := proc do
  printTwo (← xCoord p) (← yCoord p)
  let kind ← rightType p
  if kind == endpoint then return
  if kind == explicitKnot then
    print "..controls "
    printTwo (← rightX p) (← rightY p)
    print " and "
    return ← printTwo (← leftX q) (← leftY q)
  if kind == curlKnot then printCurl (← rightCurl p)
  else if kind == givenKnot then printDirection (← rightGiven p)
  let after ← rightTension p
  let before ← leftTension q
  if after != unity || before != unity then
    print "..tension "
    if after < 0 then print "atleast"
    printScaled (abs after)
    if after != before then
      print " and "
      if before < 0 then print "atleast"
      printScaled (abs before)

/-- §257. Prints the path `h`. -/
partial def printPath (h : Pointer) (comment : String) (startsLine : Bool) : Proc Unit := proc do
  printDiagnostic "Path" comment startsLine
  printLn
  curves h
  endDiagnostic true
where
  curves (p : Pointer) : Proc Unit := proc do
    let q ← link p
    printCurve p q
    let isCycle := (← leftType h) != endpoint
    if q != h || isCycle then
      printNl " .."
      let kind ← leftType q
      if kind == givenKnot then printDirection (← leftGiven q)
      else if kind == curlKnot then printCurl (← leftCurl q)
    if q != h then curves q
    else if isCycle then print "cycle"

/-! ## Copying and freeing (§264–§268) -/

/-- §264 -/
def copyKnot (p : Pointer) : Proc Pointer := proc do
  let q ← getNode knotNodeSize
  for k in upTo 0 (knotNodeSize - 1) do copyWord (q + k) (p + k)
  return q

/-- §265 -/
partial def copyPath (p : Pointer) : Proc Pointer := proc do
  let q ← copyKnot p
  copyRest q (← link p) q
  return q
where
  copyRest (first from_ last : Pointer) : Proc Unit := proc do
    if from_ == p then setLink last first
    else
      let r ← copyKnot from_
      setLink last r
      copyRest first (← link from_) r

/-- §266. Copies a path backwards, and leaves its last knot in `pathTail`. The copy starts at the first knot of a cycle, or at
the last one of another path. -/
partial def reversedCopy (p : Pointer) : Proc Pointer := proc do
  let q ← reversedKnot p
  copyRest q p q
  return q
where
  reversedKnot (p : Pointer) : Proc Pointer := proc do
    let q ← getNode knotNodeSize
    setLeft q (pack (← rightType p) (← leftType p))
    setXCoord q (← xCoord p)
    setYCoord q (← yCoord p)
    setRightX q (← leftX p)
    setRightY q (← leftY p)
    setLeftX q (← rightX p)
    setLeftY q (← rightY p)
    return q
  copyRest (first from_ last : Pointer) : Proc Unit := proc do
    let next ← link from_
    if next == p then
      setLink first last
      pathTail.set from_
    else
      let r ← reversedKnot next
      setLink r last
      copyRest first next r

/-- §268. Frees a path. -/
partial def tossKnotList (p : Pointer) : Proc Unit := toss p
where
  toss (q : Pointer) : Proc Unit := proc do
    let r ← link q
    freeNode q knotNodeSize
    if r != p then toss r

end Mf
