import Mf.Equations

/-!
# The current expression (§796–§822, §855–§858)

`curType` and `curExp` are the type and the value of the expression that was read last. The value of a pair, of a number that is
not known and so on is a node called a capsule. Every other expression can be put into one.
-/

namespace Mf

open Tex

/-! ## Capsules (§799, §800) -/

/-- §799. Whether the value of an expression of this type is a capsule. -/
private def isCapsuleType (t : Int32) : Bool :=
  isUnknownType t || t == transformType || t == pairType || t == dependentType || t == protoDependentType
    || t == independentType

/-- §799. Puts the current expression into a capsule, so that another expression can be read. -/
def stashCurExp : Proc Pointer := proc do
  let t ← curType.get
  let p ← if isCapsuleType t then curExp.get else getNode valueNodeSize
  if !isCapsuleType t then
    setKind p t capsuleName
    setValue p (← curExp.get)
  curType.set vacuousType
  setLink p void
  return p

/-- §800. Makes what is in the capsule `p` the current expression. -/
def unstashCurExp (p : Pointer) : Proc Unit := proc do
  let t ← type p
  curType.set t
  if isCapsuleType t then curExp.set p
  else
    curExp.set (← value p)
    freeNode p valueNodeSize

/-! ## Printing expressions (§801–§807) -/

/-- §805 -/
private def printDp (t p verbosity : Int32) : Proc Unit := proc do
  if (← info (← link p)) == null || verbosity > 0 then printDependency p t else print "linearform"

/-- §804. Prints a pen, a path or a picture, whose type is `t`. -/
private def printLargeValue (t v verbosity : Int32) : Proc Unit := proc do
  if verbosity <= 1 then return ← printType t
  if (← selector.get) == termAndLog && (← tracingOnline.get) <= 0 then
    selector.set termOnly
    printType t
    print " (see the transcript file)"
    selector.set termAndLog
  if t == penType then printPen v "" false
  else if t == futurePenType then printPath v " (future pen)" false
  else if t == pathType then printPath v "" false
  else
    curEdges.set v
    printEdges "" false 0 0

/-- §802, §803, §806. Prints the value of the capsule `p`. -/
private partial def printCapsule (p : Pointer) (verbosity : Int32) : Proc Unit := proc do
  let t ← type p
  let v ← value p
  if t == vacuousType then print "vacuous"
  else if t == booleanType then print (if v == trueOp then "true" else "false")
  else if isUnknownType t || t == numericType then
    printType t
    if v != null then
      printChar ' '
      printVariableName (← memberWithName v)
  else if t == stringType then
    printChar '"'
    slowPrint v
    printChar '"'
  else if t == penType || t == futurePenType || t == pathType || t == pictureType then printLargeValue t v verbosity
  else if t == transformType || t == pairType then
    if v == null then return ← printType t
    printChar '('
    for part in upTo 0 (bigNodeSize t / 2 - 1) do
      if part > 0 then printChar ','
      printNumber (v + 2 * part)
    printChar ')'
  else if t == knownType || t == dependentType || t == protoDependentType || t == independentType then printNumber p
  else confusion "exp"
where
  /-- §806. A variable in the ring of `p`, if there is one. -/
  memberWithName (v : Pointer) : Proc Pointer := proc do
    if (← nameType v) == capsuleName && v != p then memberWithName (← value v) else return v
  printNumber (p : Pointer) : Proc Unit := proc do
    let t ← type p
    if t == knownType then printScaled (← value p)
    else if t == independentType then printVariableName p
    else printDp t (← depList p) verbosity

set_option compiler.ignoreBorrowAnnotation true in
/-- §801 -/
@[export leanmf_print_exp] def printExpImpl (p : Pointer) (verbosity : Int32) : Proc Unit := proc do
  if p != null then return ← printCapsule p verbosity
  let p ← stashCurExp
  printCapsule p verbosity
  unstashCurExp p

/-- §807. Prints the value of the capsule `p` in front of an error message. -/
def dispErr (p : Pointer) (message : String) : Proc Unit := proc do
  printNl ">> "
  printExp p 1
  if message != "" then printErr message

/-- §807. Prints the current expression in front of an error message. -/
def expErr (message : String) : Proc Unit := dispErr null message

/-! ## Recycling (§808–§820) -/

/-- §811. Frees the dependency list of the variable `p`. -/
private def recycleDependencies (p : Pointer) : Proc Unit := proc do
  let first ← depList p
  let last ← constantTerm first
  let previous ← prevDep p
  let next ← link last
  setLink previous next
  setPrevDep next previous
  setLink last null
  flushNodeList first

/-- §814, §815. Puts the term with the largest coefficient so far into the list of the others of type `t`. -/
private def listLargestTerm (t : Int32) : Proc Unit := proc do
  let k := t - dependentType
  if (← maxC.get k) > 0 then
    let r ← maxPtr.get k
    setLink r (← maxLink.get k)
    maxLink.set k r

/-- §812. The independent variable `p` disappears. If others depend on it, one of them becomes independent in its place. -/
private partial def recycleIndependent (p : Pointer) : Proc Unit := proc do
  for k in upTo 0 1 do
    maxC.set k 0
    maxLink.set k null
  collect (← link depHead)
  let largest ← maxC.get 0
  let largestScaled ← maxC.get 1
  if largest > 0 || largestScaled > 0 then
    let t := if largest / 4096 >= largestScaled then dependentType else protoDependentType
    let s ← maxPtr.get (t - dependentType)
    let v ← value s
    exchange t s v
    listLargestTerm (dependentType + protoDependentType - t)
    for tt in upTo dependentType protoDependentType do
      substitute t s v tt (← maxLink.get (tt - dependentType))
    flushNodeList s
    if ← fixNeeded.get then fixDependencies
    checkArith
where
  /-- Takes all terms for `p` out of the lists of the variable `q` and those after it. They go into the list `maxLink` for the
  type of the variable, except for the one with the largest coefficient, which is `maxPtr`. -/
  collect (q : Pointer) : Proc Unit := proc do
    if q != depHead then collect (← link (← terms q (q + 1)))
  terms (q s : Pointer) : Proc Pointer := proc do
    let r ← link s
    let x ← info r
    if x == null then return r
    if x != p then return ← terms q r
    let t ← type q
    let k := t - dependentType
    setLink s (← link r)
    setInfo r q
    let size := abs (← value r)
    if size > (← maxC.get k) then
      listLargestTerm t
      maxC.set k size
      maxPtr.set k r
    else
      setLink r (← maxLink.get k)
      maxLink.set k r
    terms q s
  /-- §816. Makes the variable of type `t` that had the term `s` independent, and `s` a list that is `p` times `-v`. -/
  exchange (t s v : Int32) : Proc Unit := proc do
    let pp ← info s
    setValue s (if t == dependentType then -fractionOne else -unity)
    let first ← depList pp
    setLink s first
    let last ← constantTerm first
    let next ← link last
    setLink last null
    let previous ← prevDep pp
    setPrevDep next previous
    setLink previous next
    newIndep pp
    if (← curExp.get) == pp && (← curType.get) == t then curType.set independentType
    if (← tracingEquations.get) > 0 then
      if ← interesting p then
        -- §817
        beginDiagnostic
        printNl "### "
        if v > 0 then printChar '-'
        let size ← maxC.get (t - dependentType)
        let size := if t == dependentType then roundFraction size else size
        if size != unity then printScaled size
        printVariableName p
        printHalvings
        print (if t == dependentType then "=" else " = ")
        printDependency s t
        endDiagnostic false
  printHalvings : Proc Unit := proc do
    let serial ← value p
    if serial % sScale > 0 then
      print "*4"
      setValue p (serial - 2)
      printHalvings
  /-- §818, §819. Replaces `p` in the variables of type `tt` that had the term `r` and those after it by the list `s` of type `t`. -/
  substitute (t s v tt r : Int32) : Proc Unit := proc do
    if r == null then return
    let q ← info r
    let list ← depList q
    let list ←
      if t == dependentType then pPlusFq list (← makeFraction (← value r) (-v)) s tt dependentType
      else do
        let list ← if tt == dependentType then toProto q r list else pure list
        pPlusFq list (← makeScaled (← value r) (-v)) s protoDependentType protoDependentType
    setDepList q list
    let last ← depFinal.get
    if list == last then makeKnown q last
    let next ← link r
    freeNode r depNodeSize
    substitute t s v tt next
  toProto (q r list : Pointer) : Proc Pointer := proc do
    if (← curExp.get) == q && (← curType.get) == dependentType then curType.set protoDependentType
    let list ← pOverV list unity dependentType protoDependentType
    setType q protoDependentType
    setValue r (roundFraction (← value r))
    return list

set_option compiler.ignoreBorrowAnnotation true in
/-- §809. Frees what belongs to the value of `p`, but not `p` itself. -/
@[export leanmf_recycle_value] def recycleValueImpl (p : Pointer) : Proc Unit := proc do
  let t ← type p
  let v ← value p
  if isUnknownType t then ringDelete p
  else if t == stringType then deleteStrRef v
  else if t == penType then deletePenRef v
  else if t == pathType || t == futurePenType then tossKnotList v
  else if t == pictureType then tossEdges v
  else if t == pairType || t == transformType then
    if v != null then
      -- §810
      let size := bigNodeSize t
      for part in downTo (size / 2 - 1) 0 do recycleValue (v + 2 * part)
      freeNode v size
  else if t == dependentType || t == protoDependentType then recycleDependencies p
  else if t == independentType then recycleIndependent p
  else if t == tokenListType || t == structuredType then confusion "recycle"
  else if t == unsuffixedMacroType || t == suffixedMacroType then deleteMacRef v
  setType p undefinedType

/-- §808. Frees the current expression, and makes it the number `v`. -/
def flushCurExp (v : Scaled) : Proc Unit := proc do
  let t ← curType.get
  let p ← curExp.get
  if isCapsuleType t then
    recycleValue p
    freeNode p valueNodeSize
  else if t == penType then deletePenRef p
  else if t == stringType then deleteStrRef p
  else if t == futurePenType || t == pathType then tossKnotList p
  else if t == pictureType then tossEdges p
  curType.set knownType
  curExp.set v

/-- §820. Reports an error, and makes the current expression the number `v`. -/
def flushError (v : Scaled) : Proc Unit := proc do
  error
  flushCurExp v

/-- §820. Reports an error before the current token, and makes the current expression the number `v`. -/
def putGetFlushError (v : Scaled) : Proc Unit := proc do
  putGetError
  flushCurExp v

/-! ## Copying (§855–§858) -/

/-- §856. Makes the dependency list `p` the current expression, whose type is known. -/
private def encapsulate (p : Pointer) : Proc Unit := proc do
  let q ← getNode valueNodeSize
  curExp.set q
  setKind q (← curType.get) capsuleName
  newDep q p

/-- §829, §855, §858. Gives `r` the value of the independent variable `q`. -/
def installIndependent (r q : Pointer) : Proc Unit := proc do
  let p ← singleDependency q
  if p == (← depFinal.get) then
    setType r knownType
    setValue r 0
    freeNode p depNodeSize
  else
    setType r dependentType
    newDep r p

/-- §858. Copies the number `q` into the part `r` of a pair or a transform. -/
def install (r q : Pointer) : Proc Unit := proc do
  let t ← type q
  if t == knownType then
    setValue r (← value q)
    setType r knownType
  else if t == independentType then installIndependent r q
  else
    setType r t
    newDep r (← copyDepList (← depList q))

/-- §855. Makes a copy of the value of `p` the current expression. -/
partial def makeExpCopy (p : Pointer) : Proc Unit := proc do
  let t ← type p
  curType.set t
  let v ← value p
  if t == vacuousType || t == booleanType || t == knownType then curExp.set v
  else if isUnknownType t then curExp.set (← newRingEntry p)
  else if t == stringType then
    curExp.set v
    addStrRef v
  else if t == penType then
    curExp.set v
    addPenRef v
  else if t == pictureType then curExp.set (← copyEdges v)
  else if t == pathType || t == futurePenType then curExp.set (← copyPath v)
  else if t == transformType || t == pairType then
    -- §857
    if v == null then initBigNode p
    let q ← getNode valueNodeSize
    setKind q t capsuleName
    initBigNode q
    let from_ ← value p
    let to ← value q
    for part in downTo (bigNodeSize t / 2 - 1) 0 do install (to + 2 * part) (from_ + 2 * part)
    curExp.set q
  else if t == dependentType || t == protoDependentType then encapsulate (← copyDepList v)
  else if t == numericType then
    newIndep p
    makeExpCopy p
  else if t == independentType then
    let q ← singleDependency p
    if q == (← depFinal.get) then
      curType.set knownType
      curExp.set 0
      freeNode q depNodeSize
    else
      curType.set dependentType
      encapsulate q
  else confusion "copy"

end Mf
