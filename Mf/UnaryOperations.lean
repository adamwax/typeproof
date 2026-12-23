import Mf.Ellipses
import Mf.InputStack
import Mf.Specifications

/-!
# Operations with one operand or none (§865–§873, §893–§921)

The operand is the current expression, and so is the result.
-/

namespace Mf

open Tex

/-! ## Pairs, knots and pens (§865–§873, §899, §908) -/

/-- §899. Whether an expression of type `t` with the value `p` is a pair of known numbers. -/
def nicePair (p t : Int32) : Proc Bool := proc do
  if t != pairType then return false
  let p ← value p
  return (← type (xPartLoc p)) == knownType && (← type (yPartLoc p)) == knownType

/-- §872, §873, §878. The help for coordinates that are not known. -/
def helpCoordinates (needed : String) : Proc Unit :=
  help #[s!"I need {needed} for this part of the path.", "The value I found (see above) was no good;",
    "so I'll try to keep going by using zero instead.", "(Chapter 27 of The METAFONTbook explains that",
    "you might want to type `I ???' now.)"]

/-- §872. The coordinates of the current expression, or zeros in place of what is not known. -/
def knownPair : MfM (Scaled × Scaled) := do
  if (← curType.get) != pairType then
    expErr "Undefined coordinates have been replaced by (0,0)"
    helpCoordinates "x and y numbers"
    putGetFlushError 0
    return (0, 0)
  let p ← value (← curExp.get)
  let x ← knownPart (xPartLoc p) "x"
  let y ← knownPart (yPartLoc p) "y"
  flushCurExp 0
  return (x, y)
where
  /-- §873 -/
  knownPart (p : Pointer) (name : String) : Proc Scaled := proc do
    if (← type p) == knownType then return ← value p
    dispErr p s!"Undefined {name} coordinate has been replaced by 0"
    helpCoordinates s!"a `known' {name} value"
    putGetError
    recycleValue p
    return 0

/-- §871. Makes a path with one knot from the current expression. -/
def newKnot : Proc Pointer := proc do
  let q ← getNode knotNodeSize
  setLeftType q endpoint
  setRightType q endpoint
  setLink q q
  let (x, y) ← knownPair
  setXCoord q x
  setYCoord q y
  return q

/-- §908. Makes the current expression, a pair, a path. -/
def pairToPath : Proc Unit := proc do
  curExp.set (← newKnot)
  curType.set pathType

/-- §865. Makes the current expression a pen. So far it is a path, or an ellipse with only one knot. -/
partial def materializePen : Proc Unit := proc do
  let path ← curExp.get
  let kind ← leftType path
  if kind == endpoint then
    printErr "Pen path must be a cycle"
    help #["I can't make a pen from the given path.", "So I've replaced it by the trivial path `(0,0)..cycle'."]
    putGetError
    curExp.set nullPen
    tossKnotList path
  else
    let path ← if kind == openKnot then ellipse path else pure path
    curExp.set (← makePen path)
    tossKnotList path
  curType.set penType
where
  /-- §866. The knot has the images of (0,0), (1,0) and (0,1) under the transformation that makes the ellipse from a circle with
  the diameter 1. -/
  ellipse (q : Pointer) : Proc Pointer := proc do
    let tx ← xCoord q
    let ty ← yCoord q
    let txx := (← leftX q) - tx
    let tyx := (← leftY q) - ty
    let txy := (← rightX q) - tx
    let tyy := (← rightY q) - ty
    let aMinusB ← pythAdd (txx - tyy) (tyx + txy)
    let aPlusB ← pythAdd (txx + tyy) (tyx - txy)
    let major := half (aMinusB + aPlusB)
    let minor := half (abs (aPlusB - aMinusB))
    let theta ← if major == minor then pure 0
      else do pure (half ((← nArg (txx - tyy) (tyx + txy)) + (← nArg (txx + tyy) (tyx - txy))))
    freeNode q knotNodeSize
    let first ← makeEllipse major minor theta
    if tx != 0 || ty != 0 then shift first tx ty first
    return first
  /-- §867 -/
  shift (first tx ty p : Int32) : Proc Unit := proc do
    setXCoord p ((← xCoord p) + tx)
    setYCoord p ((← yCoord p) + ty)
    let next ← link p
    if next != first then shift first tx ty next

/-! ## Operations without an operand (§895) -/

/-- Makes the value `v` of type `t` the current expression. The one before is not freed. -/
@[inline] private def setCurExp (t v : Int32) : MfM Unit := do
  curType.set t
  curExp.set v

/-- §896. A circle around the origin with the diameter 1, for `pencircle`. -/
private def penCircle : Proc Pointer := proc do
  let q ← getNode knotNodeSize
  setLeftType q openKnot
  setRightType q openKnot
  setLink q q
  setXCoord q 0
  setYCoord q 0
  setLeftX q unity
  setLeftY q 0
  setRightX q 0
  setRightY q unity
  return q

/-- §897. Reads a string from the terminal. -/
private def readString : Proc StrNumber := proc do
  if (← interaction.get) <= nonstopMode then fatalError "*** (cannot readstring in nonstop modes)"
  beginFileReading
  name.set 1
  promptInput ""
  let start ← start.get
  let stop ← last.get
  strRoom (stop - start)
  for k in upTo start (stop - 1) do appendChar (← buffer.get k)
  endFileReading
  makeString

/-- §895. Does an operation that has no operand. -/
def doNullary (c : Int32) : Proc Unit := proc do
  checkArith
  if (← tracingCommands.get) > two then showCmdMod nullaryCmd c
  if c == trueOp || c == falseOp then setCurExp booleanType c
  else if c == nullPictureOp then setCurExp pictureType (← newEdges)
  else if c == nullPenOp then setCurExp penType nullPen
  else if c == normalDeviateOp then setCurExp knownType (← normRand)
  else if c == penCircleOp then setCurExp futurePenType (← penCircle)
  else if c == jobNameOp then
    if (← jobName.get) == 0 then openLogFile
    setCurExp stringType (← jobName.get)
  else if c == readStringOp then setCurExp stringType (← readString)
  checkArith

/-! ## Operations with one operand (§898–§921) -/

/-- §900. Prints the type of an operand, and whether it is known. -/
def printKnownOrUnknownType (t v : Int32) : Proc Unit := proc do
  printChar '('
  if t >= dependentType then print "unknown numeric"
  else if t != pairType then printType t
  else print (if ← nicePair v t then "pair" else "unknown pair")
  printChar ')'

/-- §901 -/
private def badUnary (c : Int32) : Proc Unit := proc do
  expErr "Not implemented: "
  printOp c
  printKnownOrUnknownType (← curType.get) (← curExp.get)
  help #["I'm afraid I don't know how to apply that operation to that", "particular type. Continue, and I'll simply return the",
    "argument (shown above) as the result of the operation."]
  putGetError

/-- Makes the current expression a truth value, without freeing the one before. -/
@[inline] def setBoolean (b : Bool) : MfM Unit := setCurExp booleanType (if b then trueOp else falseOp)

/-- §918. Frees the current expression, and makes it a truth value. -/
private def flushToBoolean (b : Bool) : Proc Unit := proc do
  flushCurExp 0
  setBoolean b

/-- §904. Changes the signs in the dependency list `p`. -/
partial def negateDepList (p : Pointer) : Proc Unit := proc do
  setValue p (-(← value p))
  if (← info p) != null then negateDepList (← link p)

/-- §903, §959. Changes the sign of a number that is not independent. -/
def negateNumber (p : Pointer) : Proc Unit := proc do
  if (← type p) == knownType then setValue p (-(← value p)) else negateDepList (← depList p)

/-- §903 -/
private def negateCurExp : Proc Unit := proc do
  let t ← curType.get
  let q ← curExp.get
  if t == pairType || t == independentType then
    makeExpCopy q
    if (← curType.get) == dependentType then negateDepList (← depList (← curExp.get))
    else if (← curType.get) == pairType then
      let p ← value (← curExp.get)
      negateNumber (xPartLoc p)
      negateNumber (yPartLoc p)
    recycleValue q
    freeNode q valueNodeSize
  else if t == dependentType || t == protoDependentType then negateDepList (← depList q)
  else if t == knownType then curExp.set (-q)
  else if t == pictureType then negateEdges q
  else badUnary minusOp

/-- §1181. The code of the character that the scaled number `x` stands for. -/
def characterCode (x : Scaled) : Int32 := ⟨(roundUnscaled x).toUInt32 &&& 0xFF⟩

/-- §906. Applies a function to a known number. -/
private def applyFunction (c : Int32) : Proc Unit := proc do
  let x ← curExp.get
  if c == sqrtOp then curExp.set (← squareRt x)
  else if c == mExpOp then curExp.set (← mExp x)
  else if c == mLogOp then curExp.set (← mLog x)
  else if c == sinDOp || c == cosDOp then
    nSinCos (x % (360 * unity) * 16)
    curExp.set (roundFraction (← if c == sinDOp then nSin.get else nCos.get))
  else if c == floorOp then curExp.set (floorScaled x)
  else if c == uniformDeviateOp then curExp.set (← unifRand x)
  else if c == oddOp then setBoolean (odd (roundUnscaled x))
  else if c == charExistsOp then setBoolean ((← charExists.get (characterCode x)) != 0)

/-- §910. Makes one part of the current expression, a pair or a transform, the current expression. -/
def takePart (c : Int32) : Proc Unit := proc do
  let whole ← curExp.get
  let p ← value whole
  setValue tempVal p
  setType tempVal (← curType.get)
  setLink p tempVal
  freeNode whole valueNodeSize
  makeExpCopy (p + 2 * (c - xPartOp))
  recycleValue tempVal

/-- §912. Makes the current expression a string with what `print` prints. -/
def setPrinted (print : Proc Unit) : Proc Unit := proc do
  let setting ← selector.get
  selector.set newString
  print
  setCurExp stringType (← makeString)
  selector.set setting

/-- §913. Makes a number of the current expression, a string of octal or hexadecimal digits. -/
private def digitsToNumber (c : Int32) : Proc Unit := proc do
  let s ← curExp.get
  let base := if c == octOp then 8 else 16
  let mut n := 0
  let mut isBad := false
  for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do
    let digit := digit (← poolChar k)
    if digit >= base then isBad := true
    n := if n >= 32768 / base then 32767 else if digit >= base then n * base else n * base + digit
  -- §914
  if isBad then
    expErr "String contains illegal digits"
    help #[if c == octOp then "I zeroed out characters that weren't in the range 0..7."
      else "I zeroed out characters that weren't hex digits."]
    putGetError
  if n > 4095 then
    printErr "Number too large ("
    printInt n
    printChar ')'
    help #["I have trouble with numbers greater than 4095; watch out."]
    putGetError
  flushCurExp (n * unity)
where
  /-- The value of a digit, or 16 for another character. -/
  digit (c : Int32) : Int32 :=
    if c >= '0' && c <= '9' then c - '0'
    else if c >= 'A' && c <= 'F' then c - 'A' + 10
    else if c >= 'a' && c <= 'f' then c - 'a' + 10
    else 16

/-- §916. The length of the path `h`: how many curves it has, as a scaled number. -/
partial def pathLength (h : Pointer) : Proc Scaled := proc do
  go h (if (← leftType h) == endpoint then -unity else 0)
where
  go (p n : Int32) : Proc Scaled := proc do
    let next ← link p
    if next == h then return n + unity else go next (n + unity)

/-- §915 -/
private def takeLength (t : Int32) : Proc Unit := proc do
  let v ← curExp.get
  if t == stringType then flushCurExp ((← length v) * unity)
  else if t == pathType then flushCurExp (← pathLength v)
  else if t == knownType then curExp.set (abs v)
  else if ← nicePair v t then
    let p ← value v
    flushCurExp (← pythAdd (← value (xPartLoc p)) (← value (yPartLoc p)))
  else badUnary lengthOp

/-- §907 -/
private def takeAngle (t : Int32) : Proc Unit := proc do
  let v ← curExp.get
  if ← nicePair v t then
    let p ← value v
    let a ← nArg (← value (xPartLoc p)) (← value (yPartLoc p))
    flushCurExp (if a >= 0 then (a + 8) / 16 else -((-a + 8) / 16))
  else badUnary angleOp

/-- §917. How often a path turns to the left. That is computed for a pen of size zero. -/
private def takeTurningNumber (t : Int32) : Proc Unit := proc do
  if t == pairType then flushCurExp 0
  else if t != pathType then badUnary turningOp
  else if (← leftType (← curExp.get)) == endpoint then flushCurExp 0
  else
    curPen.set nullPen
    curPathType.set contourCode
    curExp.set (← makeSpec (← curExp.get) (fractionOne - halfUnit - 1 - elGordo) 0)
    flushCurExp ((← turningNumber.get) * unity)

/-- §919. Whether all parts of the current expression are known. -/
private def isKnown (t : Int32) : Proc Bool := proc do
  if t == transformType || t == pairType then
    let p ← value (← curExp.get)
    for part in downTo (bigNodeSize t / 2 - 1) 0 do
      if (← type (p + 2 * part)) != knownType then return false
    return true
  return !isUnknownType t && t != numericType && t < dependentType

/-- §921 -/
private def reversePath (t : Int32) : Proc Unit := proc do
  if t == pairType then pairToPath
  else if t != pathType then badUnary reverseOp
  else
    let path ← curExp.get
    let p ← reversedCopy path
    let first ← if (← rightType p) == endpoint then link p else pure p
    tossKnotList path
    curExp.set first

/-- §918. Whether `t` is one of the types that an operation such as `path` tests for. -/
private def hasType (t c : Int32) : Bool :=
  if c == numericType then t >= knownType && t <= independentType
  else if c == transformType || c == pairType then t == c
  else if c == penType then t >= penType && t <= futurePenType
  else t == c || t == c + unknownTag

/-- §902 -/
private def traceUnary (c : Int32) : Proc Unit := proc do
  beginDiagnostic
  printNl "{"
  printOp c
  printChar '('
  printExp null 0
  print ")}"
  endDiagnostic false

/-- §898. Does an operation that has one operand. -/
def doUnary (c : Int32) : Proc Unit := proc do
  checkArith
  if (← tracingCommands.get) > two then traceUnary c
  let t ← curType.get
  let v ← curExp.get
  if c <= numericType then flushToBoolean (hasType t c)
  else if c == plusOp then
    if t < pairType && t != pictureType then badUnary c
  else if c == minusOp then negateCurExp
  else if c == notOp then
    if t == booleanType then curExp.set (trueOp + falseOp - v) else badUnary c
  else if c >= sqrtOp && c <= charExistsOp || c == oddOp then
    if t == knownType then applyFunction c else badUnary c
  else if c == angleOp then takeAngle t
  else if c == xPartOp || c == yPartOp then
    if t == transformType || t == pairType then takePart c else badUnary c
  else if c >= xxPartOp && c <= yyPartOp then
    if t == transformType then takePart c else badUnary c
  else if c == charOp then
    if t != knownType then badUnary c
    else
      let code := characterCode v
      setCurExp stringType code
      if (← length code) != 1 then
        strRoom 1
        appendChar code
        curExp.set (← makeString)
  else if c == decimalOp then
    if t == knownType then setPrinted (printScaled v) else badUnary c
  else if c == octOp || c == hexOp then
    if t == stringType then digitsToNumber c else badUnary c
  else if c == asciiOp then
    if t != stringType then badUnary c
    else if (← length v) == 0 then flushCurExp (-unity)
    else flushCurExp ((← poolChar (← strStart.get v)) * unity)
  else if c == lengthOp then takeLength t
  else if c == turningOp then takeTurningNumber t
  else if c == knownOp then flushToBoolean (← isKnown t)
  else if c == unknownOp then flushToBoolean !(← isKnown t)
  else if c == cycleOp then
    flushToBoolean (← if t == pathType then pure ((← leftType v) != endpoint) else pure false)
  else if c == makePenOp then
    if t == pairType then pairToPath
    if (← curType.get) == pathType then curType.set futurePenType else badUnary c
  else if c == makePathOp then
    if t == futurePenType then materializePen
    if (← curType.get) == penType then
      flushCurExp (← makePath (← curExp.get))
      curType.set pathType
    else badUnary c
  else if c == totalWeightOp then
    if t == pictureType then flushCurExp (← totalWeight v) else badUnary c
  else if c == reverseOp then reversePath t
  checkArith

end Mf
