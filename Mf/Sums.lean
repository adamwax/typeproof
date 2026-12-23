import Mf.UnaryOperations

/-!
# Arithmetic with unknown numbers (§929–§951)

The first operand is in the capsule `p`, and the second one is the current expression, which becomes the result. A number that is
not known is a dependency list.
-/

namespace Mf

open Tex

/-! ## Errors (§923) -/

/-- §189. Whether an operation is followed by `of`. -/
private def isOfOperation (c : Int32) : Bool := c >= minOf

/-- §923 -/
def badBinary (p : Pointer) (c : Int32) : Proc Unit := proc do
  dispErr p ""
  expErr "Not implemented: "
  if isOfOperation c then printOp c
  printKnownOrUnknownType (← type p) p
  if isOfOperation c then print "of" else printOp c
  printKnownOrUnknownType (← curType.get) (← curExp.get)
  help #["I'm afraid I don't know how to apply that operation to that", "combination of types. Continue, and I'll return the second",
    "argument (see above) as the result of the operation."]
  putGetError

/-! ## Adding (§929–§935) -/

/-- §935. Makes the dependency list `v` of type `t` the value of `q`, or of the current expression if `q` is null. -/
private def depFinish (v q : Pointer) (t : Int32) : Proc Unit := proc do
  let p ← if q == null then curExp.get else pure q
  setDepList p v
  setType p t
  if (← info v) == null then
    let constant ← value v
    if q == null then flushCurExp constant
    else
      recycleValue p
      setType q knownType
      setValue q constant
  else if q == null then curType.set t
  if ← fixNeeded.get then fixDependencies

/-- Moves the dependency list of `p` to `q`. The capsule `p` counts as known after that, so that nobody frees the list with it. -/
def moveDependencies (p q : Pointer) : Proc Unit := proc do
  setType q (← type p)
  copyWord (q + 1) (p + 1)
  setLink (← prevDep p) q
  setType p knownType

/-- §930. Adds `q` to the number `p`, or subtracts it if `c` is `minusOp`. The sum is in `q` then. If that is null, it stands for the
current expression. -/
def addOrSubtract (p q : Pointer) (c : Int32) : Proc Unit := proc do
  let t ← if q == null then curType.get else type q
  if t == knownType then
    let v ← if q == null then curExp.get else value q
    let v := if c == minusOp then -v else v
    if (← type p) == knownType then
      let sum ← slowAdd (← value p) v
      return ← if q == null then curExp.set sum else setValue q sum
    -- §931
    let r ← constantTerm (← depList p)
    setValue r (← slowAdd (← value r) v)
    if q != null then return ← moveDependencies p q
    let q ← getNode valueNodeSize
    curExp.set q
    curType.set (← type p)
    setNameType q capsuleName
    moveDependencies p q
  else
    let v ← depList (← if q == null then curExp.get else pure q)
    if c == minusOp then negateDepList v
    if (← type p) == knownType then
      -- §933
      let r ← constantTerm v
      return ← setValue r (← slowAdd (← value p) (← value r))
    let (v, t) ← addDependencies (← depList p) v (← type p) t
    if q == null then curType.set t
    depFinish v q t
where
  /-- §932. Adds the list `r` of type `s` to the list `v` of type `t`. -/
  addDependencies (r v s t : Int32) : MfM (Pointer × Int32) := do
    if t == dependentType then
      if s == dependentType then
        if (← maxCoef r) + (← maxCoef v) < coefBound then return (← pPlusQ v r dependentType, dependentType)
      let v ← pOverV v unity dependentType protoDependentType
      return (← addProto r v s, protoDependentType)
    return (← addProto r v s, protoDependentType)
  addProto (r v s : Int32) : Proc Pointer :=
    if s == protoDependentType then pPlusQ v r protoDependentType
    else pPlusFq v unity r protoDependentType dependentType

/-- §929. Adds or subtracts two numbers, pairs or pictures. -/
def addOrSubtractValues (p : Pointer) (c : Int32) : Proc Unit := proc do
  let t ← curType.get
  let s ← type p
  let v ← curExp.get
  if t == pictureType && s == pictureType then
    if c == minusOp then negateEdges v
    curEdges.set v
    mergeEdges (← value p)
  else if t < pairType || s < pairType || (t == pairType) != (s == pairType) then badBinary p c
  else if t == pairType then
    let q ← value p
    let r ← value v
    addOrSubtract (xPartLoc q) (xPartLoc r) c
    addOrSubtract (yPartLoc q) (yPartLoc r) c
  else addOrSubtract p null c

/-! ## Comparing (§936–§939) -/

/-- §936. Compares two values. The current expression becomes a truth value. -/
partial def compareValues (p : Pointer) (c : Int32) : Proc Unit := proc do
  let t ← curType.get
  let v ← curExp.get
  if t > pairType && (← type p) > pairType then addOrSubtract p null minusOp
  else if t != (← type p) then return ← badBinary p c
  else if t == stringType then flushCurExp (← strVsStr (← value p) v)
  else if t == unknownStringType || t == unknownBooleanType then
    -- §938
    if ← isInRing v (← value v) then flushCurExp 0
  else if t == pairType || t == transformType then
    let r ← value v
    takePart (← firstDifference (← value p) r (bigNodeSize t / 2) xPartOp)
  else if t == booleanType then flushCurExp (v - (← value p))
  else return ← badBinary p c
  compareWithZero
where
  isInRing (first q : Pointer) : Proc Bool := proc do
    if q == p then return true
    if q == first then return false
    isInRing first (← value q)
  /-- §939. Subtracts the parts of two pairs or transforms from each other, up to the first one where they are not the same. Returns
  the operation that takes this part, or the last one. -/
  firstDifference (q r count part : Int32) : Proc Int32 := proc do
    addOrSubtract q r minusOp
    if count == 1 || (← type r) != knownType || (← value r) != 0 then return part
    firstDifference (q + 2) (r + 2) (count - 1) (part + 1)
  /-- §937 -/
  compareWithZero : Proc Unit := proc do
    let x ← curExp.get
    if (← curType.get) == knownType then
      return ← setBoolean (if c == lessThanOp then x < 0 else if c == lessOrEqualOp then x <= 0
        else if c == greaterThanOp then x > 0 else if c == greaterOrEqualOp then x >= 0
        else if c == equalToOp then x == 0 else x != 0)
    if (← curType.get) < knownType then
      dispErr p ""
      help #["The quantities shown above have not been equated."]
    else
      help #["Oh dear. I can't decide if the expression above is positive,",
        "negative, or zero. So this comparison test won't be `true'."]
    expErr "Unknown relation will be considered false"
    putGetFlushError falseOp
    curType.set booleanType

/-! ## Multiplying and dividing (§941–§950) -/

/-- §943. Multiplies the number `p`, or the current expression if `p` is null, by `v`, which is scaled or a fraction. -/
def depMult (p : Pointer) (v : Int32) (isScaled : Bool) : Proc Unit := proc do
  if p != null then
    if (← type p) == knownType then
      let x ← value p
      return ← setValue p (← if isScaled then takeScaled x v else takeFraction x v)
  let q ← if p == null then curExp.get else pure p
  let s ← type q
  let list ← depList q
  let isLarge := s == dependentType && isScaled && abVsCd (← maxCoef list) (abs v) (coefBound - 1) unity >= 0
  let t := if isLarge then protoDependentType else s
  depFinish (← pTimesV list v s t isScaled) p t

/-- §949. Divides the number `p`, or the current expression if `p` is null, by the scaled number `v`. -/
private def depDiv (p : Pointer) (v : Scaled) : Proc Unit := proc do
  if p != null then
    if (← type p) == knownType then return ← setValue p (← makeScaled (← value p) v)
  let q ← if p == null then curExp.get else pure p
  let s ← type q
  let list ← depList q
  let isLarge := s == dependentType && abVsCd (← maxCoef list) unity (coefBound - 1) (abs v) >= 0
  let t := if isLarge then protoDependentType else s
  depFinish (← pOverV list v s t) p t

/-- §946. Multiplies a pair of known numbers and a number that is not known. One of them is `p`, which is freed. -/
private def hardTimes (p : Pointer) : Proc Unit := proc do
  let p ← if (← type p) != pairType then pure p else do
    let q ← stashCurExp
    unstashCurExp p
    pure q
  let r ← value (← curExp.get)
  let x := xPartLoc r
  let y := yPartLoc r
  let u ← value x
  let v ← value y
  -- §947
  let t ← type p
  setType y t
  newDep y (← copyDepList (← depList p))
  moveDependencies p x
  freeNode p valueNodeSize
  depMult x u true
  depMult y v true

/-- §942, §944. Multiplies the current expression, a pair or a number, by `v`, which is scaled or a fraction. -/
private def timesKnown (v : Int32) (isScaled : Bool) : Proc Unit := proc do
  let t ← curType.get
  let x ← curExp.get
  if t == knownType then curExp.set (← if isScaled then takeScaled x v else takeFraction x v)
  else if t == pairType then
    let p ← value x
    depMult (xPartLoc p) v isScaled
    depMult (yPartLoc p) v isScaled
  else depMult null v isScaled

/-- §941. Multiplies two values. Returns whether `p` has been freed. -/
def multiply (p : Pointer) : Proc Bool := proc do
  let t ← curType.get
  let s ← type p
  if t < pairType || s < pairType then
    badBinary p timesOp
    return false
  if t == knownType || s == knownType then
    -- §942
    let v ← if s == knownType then value p else curExp.get
    if s == knownType then freeNode p valueNodeSize else unstashCurExp p
    timesKnown v true
    return true
  let isPair ← if t > pairType then nicePair p s else if s > pairType then do nicePair (← curExp.get) t else pure false
  if isPair then hardTimes p else badBinary p timesOp
  return isPair

/-- §948. Divides `p` by the current expression. Returns whether `p` has been freed. -/
def divideValues (p : Pointer) : Proc Bool := proc do
  if (← curType.get) != knownType || (← type p) < pairType then
    badBinary p overOp
    return false
  let v ← curExp.get
  unstashCurExp p
  let t ← curType.get
  let x ← curExp.get
  if v == 0 then
    -- §950
    expErr "Division by zero"
    help #["You're trying to divide the quantity shown above the error",
      "message by zero. I'm going to divide it by one instead."]
    putGetError
  else if t == knownType then curExp.set (← makeScaled x v)
  else if t == pairType then
    let p ← value x
    depDiv (xPartLoc p) v
    depDiv (yPartLoc p) v
  else depDiv null v
  return true

/-! ## Independent parts of operands (§925–§928) -/

/-- §926, §927. Whether a value is an independent number, or has one among its parts. -/
def isTarnished (t p : Int32) : Proc Bool := proc do
  if t == independentType then return true
  if t != transformType && t != pairType then return false
  let q ← value p
  for part in downTo (bigNodeSize t / 2 - 1) 0 do
    if (← type (q + 2 * part)) == independentType then return true
  return false

/-- §925 -/
def freeCapsule (p : Pointer) : Proc Unit := proc do
  recycleValue p
  freeNode p valueNodeSize

/-- §944. Multiplies the current expression by `n / d`, which is at most 1. -/
def fracMult (n d : Scaled) : Proc Unit := proc do
  if (← tracingCommands.get) > two then
    -- §945
    beginDiagnostic
    printNl "{("
    printScaled n
    printChar '/'
    printScaled d
    print ")*("
    printExp null 0
    print ")}"
    endDiagnostic false
  let old ← curExp.get
  let isTarnished ← isTarnished (← curType.get) old
  if isTarnished then makeExpCopy old
  timesKnown (← makeFraction n d) false
  if isTarnished then freeCapsule old

end Mf
