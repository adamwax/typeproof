import Mf.Expressions

/-!
# Equations and assignments (§995–§1010)
-/

namespace Mf

open Tex

/-! ## Equations between numbers (§1006–§1010) -/

/-- §1007. Takes the number `l` out of its container and changes its sign. Returns it as a dependency list, with the constant term and the
type of this list. -/
private def negated (l : Pointer) : MfM (Pointer × Pointer × Int32) := do
  let t ← type l
  if t == knownType then
    let p ← constDependency (-(← value l))
    return (p, p, dependentType)
  if t == independentType then
    let p ← singleDependency l
    setValue p (-(← value p))
    return (p, ← depFinal.get, dependentType)
  let p ← depList l
  negateDepList p
  let constant ← constantTerm p
  let next ← link constant
  let before ← prevDep l
  setLink before next
  setPrevDep next before
  setType l knownType
  return (p, constant, t)

/-- §1009, §1010. Adds the number in the node `r`, whose type is `tt`, to the dependency list `p` of type `t`. Returns the sum and its type. -/
private partial def addUnknown (p t r tt : Int32) : MfM (Pointer × Int32) := do
  let isIndependent := tt == independentType
  let list ← if isIndependent then singleDependency r else depList r
  let tt := if isIndependent then dependentType else tt
  watchCoefs.set false
  let sum ← if t == tt then pPlusQ p list t
    else if t == protoDependentType then pPlusFq p unity list protoDependentType dependentType
    else do
      roundCoefs p
      pPlusQ p list protoDependentType
  watchCoefs.set true
  if isIndependent then flushNodeList list
  return (sum, if t == tt then t else protoDependentType)
where
  /-- Turns fractions into scaled numbers. -/
  roundCoefs (q : Pointer) : Proc Unit := proc do
    if (← info q) != null then
      setValue q (roundFraction (← value q))
      roundCoefs (← link q)

/-- §1006. Makes the number `l` equal to the number `r`, or to the current expression if `r` is null. -/
private def tryEq (l r : Pointer) : Proc Unit := proc do
  let (p, constant, t) ← negated l
  let tt ← if r == null then curType.get else type r
  let r' ← if r == null then curExp.get else if tt == knownType then value r else pure r
  let (p, t) ← if tt != knownType then addUnknown p t r' tt else do
    setValue constant ((← value constant) + r')
    pure (p, t)
  if (← info p) == null then
    -- §1008
    let difference ← value p
    if abs difference > 64 then
      printErr "Inconsistent equation"
      print " (off by "
      printScaled difference
      printChar ')'
      help #["The equation I just read contradicts what was said before.", "But don't worry; continue and I'll just ignore it."]
      putGetError
    else if r == null then exclaimRedundant
    freeNode p depNodeSize
  else
    linearEq p t
    if r == null && (← curType.get) != knownType then
      let capsule ← curExp.get
      if (← type capsule) == knownType then
        curExp.set (← value capsule)
        curType.set knownType
        freeNode capsule valueNodeSize

/-! ## Equations between values of any type (§1001–§1005) -/

/-- §1002. Prints a type for an equation that cannot be made. -/
private def printTypeOrNumeric (t : Int32) : Proc Unit := proc do
  if t <= pairType then printType t else print "numeric"

/-- §1004. Reports an equation between the known value `v` and the current expression, which has the same type and is not a number. -/
private def checkKnown (v : Int32) : Proc Unit := proc do
  let t ← curType.get
  let u ← curExp.get
  let isTrue ← if t == stringType then pure ((← strVsStr v u) == 0) else pure (v == u)
  if t > stringType then
    printErr "Redundant or inconsistent equation"
    help #["An equation between already-known quantities can't help.", "But don't worry; continue and I'll just ignore it."]
    putGetError
  else if isTrue then exclaimRedundant
  else
    printErr "Inconsistent equation"
    help #["The equation I just read contradicts what was said before.", "But don't worry; continue and I'll just ignore it."]
    putGetError

/-- §1001. Makes the value in the capsule `lhs` equal to the current expression, and frees the capsule. -/
partial def makeEq (lhs : Pointer) : Proc Unit := proc do
  equate
  checkArith
  recycleValue lhs
  freeNode lhs valueNodeSize
where
  equate : Proc Unit := proc do
    let t ← type lhs
    let u ← curType.get
    let isKnownType := t == booleanType || t == stringType || t == penType || t == pathType || t == pictureType
    if isKnownType && u == t + unknownTag then
      let ring ← curExp.get
      nonlinearEq (← value lhs) ring false
      unstashCurExp ring
    else if isKnownType && u == t then checkKnown (← value lhs)
    else if isUnknownType t && u == t - unknownTag then nonlinearEq (← curExp.get) lhs true
    else if isUnknownType t && u == t then ringMerge lhs (← curExp.get)
    else if t == unknownPathType && u == pairType then
      pairToPath
      equate
    else if (t == transformType || t == pairType) && u == t then
      parts (← value lhs) (← value (← curExp.get)) (bigNodeSize t)
    else if t >= knownType && t <= independentType && u >= knownType then tryEq lhs null
    else
      -- §1002
      dispErr lhs ""
      expErr "Equation cannot be performed ("
      printTypeOrNumeric (← type lhs)
      printChar '='
      printTypeOrNumeric (← curType.get)
      printChar ')'
      help #["I'm sorry, but I don't know how to make such things equal.", "(See the two expressions just above the error message.)"]
      putGetError
  /-- §1005. Makes the parts of two big nodes equal, from the last to the first. -/
  parts (v u size : Int32) : Proc Unit := proc do
    if size > 0 then
      tryEq (v + size - 2) (u + size - 2)
      parts v u (size - 2)

/-! ## The statements (§995–§1000) -/

/-- Reports that the variable on the left side, whose name is the list `lhs`, does not exist any more. -/
def reportLostVariable (lhs : Pointer) : Proc Unit := proc do
  obliterated lhs #["While I was evaluating the right-hand side of this", "command, something happened, and the left-hand side",
    "is no longer a variable! So I won't change anything."]
  putGetError

/-- §999. Assigns the current expression to the internal quantity `q`. -/
private def assignInternal (q : Int32) : Proc Unit := proc do
  if (← curType.get) == knownType then return ← internals.set q (← curExp.get)
  expErr "Internal quantity `"
  slowPrint (← intNames.get q)
  print "' must receive a known value"
  help #["I can't set an internal quantity to anything but a known", "numeric value, so I'll have to ignore this assignment."]
  putGetError

/-- §1000. Assigns the current expression to the variable whose name is the list `lhs`. -/
private def assignVariable (lhs : Pointer) : Proc Unit := proc do
  let p ← findVariable lhs
  if p == null then return ← reportLostVariable lhs
  let rhs ← stashCurExp
  let t ← undType p
  curType.set t
  recycleValue p
  setType p t
  setValue p null
  makeExpCopy p
  let p ← stashCurExp
  unstashCurExp rhs
  makeEq p

mutual

/-- §995. Does an equation. The left side is the current expression. -/
partial def doEquation : Proc Unit := proc do
  let lhs ← stashCurExp
  scanRightSide
  if (← tracingCommands.get) > two then
    -- §997
    beginDiagnostic
    printNl "{("
    printExp lhs 0
    print ")=("
    printExp null 0
    print ")}"
    endDiagnostic false
  if (← curType.get) == unknownPathType && (← type lhs) == pairType then
    let rhs ← stashCurExp
    unstashCurExp lhs
    makeEq rhs
  else makeEq lhs

/-- §996. Does an assignment. The left side is the current expression. -/
partial def doAssignment : Proc Unit := proc do
  if (← curType.get) != tokenListType then
    expErr "Improper `:=' will be changed to `='"
    help #["I didn't find a variable name at the left of the `:=',", "so I'm going to pretend that you said `=' instead."]
    error
    return ← doEquation
  let lhs ← curExp.get
  curType.set vacuousType
  scanRightSide
  let quantity := (← info lhs) - (← hashEnd)
  if (← tracingCommands.get) > two then
    -- §998
    beginDiagnostic
    printNl "{"
    if quantity > 0 then slowPrint (← intNames.get quantity) else showTokenList lhs null 1000 0
    print ":="
    printExp null 0
    printChar '}'
    endDiagnostic false
  if quantity > 0 then assignInternal quantity else assignVariable lhs
  flushNodeList lhs

/-- Reads the right side of an equation or an assignment, which can be an equation or an assignment of its own. -/
partial def scanRightSide : Proc Unit := proc do
  getXNext
  varFlag.set assignmentCmd
  scanExpression
  let cmd ← curCmd.get
  if cmd == equalsCmd then doEquation else if cmd == assignmentCmd then doAssignment

end

end Mf
