import Mf.BinaryOperations
import Mf.Expansion
import Mf.PathExpressions

/-!
# Reading expressions (§823–§868)

An expression has four levels. Each of the procedures for them reads an expression whose first token is the current one, evaluates it
into `curType` and `curExp`, and leaves the token after it as the current one.
-/

namespace Mf

open Tex

/-! ## Errors (§824, §849, §851) -/

/-- §824. Reports that an expression cannot begin with the current token, and puts a 0 before it. -/
private def badExp (what : String) : Proc Unit := proc do
  printErr what
  print " expression can't begin with `"
  printCmdMod (← curCmd.get) (← curMod.get)
  printChar '\''
  help #["I'm afraid I need some sort of value in order to continue,", "so I've tentatively inserted `0'. You may want to",
    "delete this zero and insert something else;", "see Chapter 27 of The METAFONTbook for an example."]
  backInput
  curSym.set 0
  curCmd.set numericTokenCmd
  curMod.set 0
  insError
  let flag ← varFlag.get
  varFlag.set 0
  getXNext
  varFlag.set flag

/-- §849 -/
private def checkSubscript : Proc Unit := proc do
  if (← curType.get) != knownType then
    expErr "Improper subscript has been replaced by zero"
    help #["A bracketed subscript must have a known numeric value;", "unfortunately, what I found was the value that appears just",
      "above this error message. So I'll try a zero subscript."]
    flushError 0

/-- §851, §852. Starts to report that the variable with the name `q` has disappeared while Metafont was reading `what`. -/
def obliterated (q : Pointer) (what : Array String) : Proc Unit := proc do
  printErr "Variable "
  showTokenList q null 1000 0
  print " has been obliterated"
  help (#["It seems you did a nasty thing---probably by accident,", "but nevertheless you nearly hornswoggled me..."] ++ what)

/-! ## Variables (§842–§854) -/

/-- §848. Puts the current expression back, to be read again. -/
private def backExp : Proc Unit := proc do
  let p ← stashCurExp
  setLink p null
  backList p

/-- §847. Puts back an expression after a left bracket that turned out to belong to something else, and the token after it. The
bracket is the current token then. -/
private def backBracket : Proc Unit := proc do
  backInput
  backExp
  curCmd.set leftBracketCmd
  curMod.set 0
  curSym.set (← frozenLeftBracket)

/-- §850. The variable whose name is the list `p`, or one with other subscripts that has the same type, or null if there is none. -/
private partial def similarVariable (p : Pointer) : Proc Pointer := proc do
  let x ← info p
  if (← eqType x) % outerTag != tagTokenCmd then return null
  let q ← equiv x
  if q == null then return null else descend (← link p) q
where
  descend (p q : Pointer) : Proc Pointer := proc do
    if p == null then return q
    if (← type q) != structuredType then return null
    let q ← link (← attrHead q)
    if p < (← hiMemMin.get) then return ← descend (← link p) q
    let x ← info p
    let q ← attributeFrom x (← link q)
    if (← attrLoc q) == x then descend (← link p) q else return null
  attributeFrom (x q : Pointer) : Proc Pointer := proc do
    if (← attrLoc q) >= x then return q else attributeFrom x (← link q)

/-- §844. Reads a variable that starts with the current token. Unless the token after it is `flag`, the current expression becomes its value,
otherwise its name. Returns `true` if there was a macro instead, whose expansion begins with the current token then. -/
private partial def scanVariable (flag : Int32) : Proc Bool := proc do
  let prefix_ ← getAvail
  tokens prefix_ null null prefix_ true
where
  /-- Adds the current token to the name after `tail`. The name is in the list `before`, and what comes after the name of a macro with a suffix
  is in `after`. `definition` is this macro. When it is clear that the name is not that of a macro, or there is one already, the
  search ends. -/
  tokens (before after definition tail : Pointer) (isSearching : Bool) : Proc Bool := proc do
    let t ← curTok
    setLink tail t
    let q ← if isSearching then similarVariable (← link before) else pure null
    let kind ← if q == null then pure undefinedType else type q
    if kind == unsuffixedMacroType then
      -- §853
      setLink tail null
      let p ← getAvail
      setInfo before (← link before)
      setLink before p
      setInfo p t
      macroCall (← value q) before null
      getXNext
      return true
    if kind == suffixedMacroType then
      -- §845
      setLink tail null
      let after ← getAvail
      setLink after t
      let definition ← value q
      setRefCount definition ((← refCount definition) + 1)
      return ← goOn before after definition t false
    goOn before after definition t (kind != undefinedType)
  goOn (before after definition tail : Pointer) (isSearching : Bool) : Proc Bool := proc do
    getXNext
    if (← curCmd.get) == leftBracketCmd then
      -- §846
      getXNext
      scanExpression
      if (← curCmd.get) != rightBracketCmd then backBracket
      else
        checkSubscript
        curCmd.set numericTokenCmd
        curMod.set (← curExp.get)
        curSym.set 0
    let cmd ← curCmd.get
    if cmd >= minSuffixToken && cmd <= maxSuffixToken then tokens before after definition tail isSearching
    else if after != null then callSuffixed before after definition
    else
      evaluate before
      return false
  /-- §854 -/
  callSuffixed (before after definition : Pointer) : Proc Bool := proc do
    backInput
    let p ← getAvail
    let q ← link after
    setInfo before (← link before)
    setLink before after
    setInfo after q
    setLink after p
    setInfo p (← link q)
    setLink q null
    macroCall definition before null
    setRefCount definition ((← refCount definition) - 1)
    getXNext
    return true
  /-- §852 -/
  evaluate (before : Pointer) : Proc Unit := proc do
    let q ← link before
    freeAvail before
    if (← curCmd.get) == flag then
      curType.set tokenListType
      return ← curExp.set q
    let p ← findVariable q
    if p != null then makeExpCopy p
    else
      obliterated q #["While I was evaluating the suffix of this variable,",
        "something was redefined, and it's no longer a variable!", "In order to get back on my feet, I've inserted `0' instead."]
      putGetFlushError 0
    flushNodeList q

set_option compiler.ignoreBorrowAnnotation true in
/-- §860 -/
@[export leanmf_scan_suffix] partial def scanSuffixImpl : Proc Unit := proc do
  let head ← getAvail
  tokens head
  curExp.set (← link head)
  freeAvail head
  curType.set tokenListType
where
  tokens (t : Pointer) : Proc Unit := proc do
    if (← curCmd.get) == leftBracketCmd then
      -- §861
      getXNext
      scanExpression
      checkSubscript
      if (← curCmd.get) != rightBracketCmd then
        missingErr "]"
        help #["I've seen a `[' and a subscript value, in a suffix,", "so a right bracket should have come next.",
          "I shall pretend that one was there."]
        backError
      curCmd.set numericTokenCmd
      curMod.set (← curExp.get)
    let cmd ← curCmd.get
    if cmd == numericTokenCmd then append t (← newNumTok (← curMod.get))
    else if cmd == tagTokenCmd || cmd == internalQuantityCmd then
      let p ← getAvail
      setInfo p (← curSym.get)
      append t p
  append (t p : Pointer) : Proc Unit := proc do
    setLink t p
    getXNext
    tokens p

/-! ## Primary expressions (§823–§841, §859) -/

/-- §827, §829. Moves the current expression, a number, to the part `p` of a pair. -/
private def stashIn (p : Pointer) : Proc Unit := proc do
  let t ← curType.get
  let v ← curExp.get
  setType p t
  if t == knownType then setValue p v
  else
    if t == independentType then
      installIndependent p v
      recycleValue v
    else moveDependencies v p
    freeNode v valueNodeSize
  curType.set vacuousType

/-- §826. Reads an expression in delimiters, or a pair. -/
private def scanDelimited (l r : Pointer) : Proc Unit := proc do
  getXNext
  scanExpression
  if (← curCmd.get) != commaCmd || (← curType.get) < knownType then return ← checkDelimiter l r
  -- §830
  let p ← getNode valueNodeSize
  setKind p pairType capsuleName
  initBigNode p
  let q ← value p
  stashIn (xPartLoc q)
  getXNext
  scanExpression
  if (← curType.get) < knownType then
    expErr "Nonnumeric ypart has been replaced by 0"
    help #["I thought you were giving me a pair `(x,y)'; but", "after finding a nice xpart `x' I found a ypart `y'",
      "that isn't of numeric type. So I've changed y to zero.",
      "(The y that I didn't like appears above the error message.)"]
    putGetFlushError 0
  stashIn (yPartLoc q)
  checkDelimiter l r
  curType.set pairType
  curExp.set p

/-- §832. Does the statements of a group. The last one can be an expression. -/
private partial def scanGroup : Proc Unit := proc do
  let start ← line.get
  if (← tracingCommands.get) > 0 then showCurCmdMod
  discard saveBoundaryItem
  statements
  if (← curCmd.get) != endGroupCmd then
    printErr "A group begun on line "
    printInt start
    print " never ended"
    help #["I saw a `begingroup' back there that hasn't been matched", "by `endgroup'. So I've inserted `endgroup' now."]
    backError
    curCmd.set endGroupCmd
  unsave
  if (← tracingCommands.get) > 0 then showCurCmdMod
where
  statements : Proc Unit := proc do
    doStatement
    if (← curCmd.get) == semicolonCmd then statements

/-- §837. Reads a number, or a fraction such as `1/2`, and multiplies the primary expression that may follow it. -/
private def scanNumber (v : Scaled) : Proc Unit := proc do
  curExp.set v
  curType.set knownType
  getXNext
  if (← curCmd.get) != slashCmd then return ← times 0 0
  getXNext
  if (← curCmd.get) != numericTokenCmd then
    backInput
    curCmd.set slashCmd
    curMod.set overOp
    return ← curSym.set (← frozenSlash)
  let d ← curMod.get
  if d == 0 then
    -- §838
    printErr "Division by zero"
    help #["I'll pretend that you meant to divide by 1."]
    error
  else curExp.set (← makeScaled v d)
  checkArith
  getXNext
  times v d
where
  times (n d : Scaled) : Proc Unit := proc do
    let cmd ← curCmd.get
    if cmd >= minPrimaryCommand && cmd < numericTokenCmd then
      let p ← stashCurExp
      scanPrimary
      if abs n >= abs d || (← curType.get) < pairType then doBinary p timesOp
      else
        fracMult n d
        freeNode p valueNodeSize

/-- §839. Reads an operation with `of` between its operands. -/
private def scanOfOperation (c : Int32) : Proc Unit := proc do
  getXNext
  scanExpression
  if (← curCmd.get) != ofTokenCmd then
    missingErr "of"
    print " for "
    printCmdMod primaryBinaryCmd c
    help #["I've got the first argument; will look now for the other."]
    backError
  let p ← stashCurExp
  getXNext
  scanPrimary
  doBinary p c

/-- §840. Reads a suffix, and makes a string of it. -/
private def scanSuffixAsString : Proc Unit := proc do
  getXNext
  scanSuffix
  let suffix ← curExp.get
  setPrinted (showTokenList suffix null 100000 0)
  flushTokenList suffix

/-- §841. Reads the internal quantity `q`. If it is on the left of `:=`, the current expression becomes its name. -/
private def scanInternal (q flag : Int32) : Proc Unit := proc do
  if flag == assignmentCmd then
    getXNext
    if (← curCmd.get) == assignmentCmd then
      let p ← getAvail
      curExp.set p
      setInfo p (q + (← hashEnd))
      return ← curType.set tokenListType
    backInput
  curType.set knownType
  curExp.set (← internals.get q)
  getXNext

/-- §859. Reads the rest of an expression such as `a[b,c]` after the number `a`, which is the current expression. -/
private def scanMediation : Proc Unit := proc do
  let p ← stashCurExp
  getXNext
  scanExpression
  if (← curCmd.get) != commaCmd then
    backBracket
    return ← unstashCurExp p
  let q ← stashCurExp
  getXNext
  scanExpression
  if (← curCmd.get) != rightBracketCmd then
    missingErr "]"
    help #["I've scanned an expression of the form `a[b,c',", "so a right bracket should have come next.",
      "I shall pretend that one was there."]
    backError
  let r ← stashCurExp
  makeExpCopy q
  doBinary r minusOp
  doBinary p timesOp
  doBinary q plusOp
  getXNext

set_option compiler.ignoreBorrowAnnotation true in
/-- §823 -/
@[export leanmf_scan_primary] partial def scanPrimaryImpl : Proc Unit := proc do
  let flag ← varFlag.get
  varFlag.set 0
  start flag
  if (← curCmd.get) == leftBracketCmd && (← curType.get) >= knownType then scanMediation
where
  start (flag : Int32) : Proc Unit := proc do
    checkArith
    let cmd ← curCmd.get
    let mod ← curMod.get
    if cmd == tagTokenCmd then
      if ← scanVariable flag then start flag
    else if cmd == numericTokenCmd then scanNumber mod
    else if cmd == internalQuantityCmd then scanInternal mod flag
    else if cmd == unaryCmd || cmd == typeNameCmd || cmd == cycleCmd || cmd == plusOrMinusCmd then
      getXNext
      scanPrimary
      doUnary mod
    else if cmd == primaryBinaryCmd then scanOfOperation mod
    else if cmd == strOpCmd then scanSuffixAsString
    else if cmd < minPrimaryCommand || cmd > maxPrimaryCommand then
      badExp "A primary"
      start flag
    else
      if cmd == leftDelimiterCmd then scanDelimited (← curSym.get) mod
      else if cmd == beginGroupCmd then scanGroup
      else if cmd == stringTokenCmd then
        curType.set stringType
        curExp.set mod
      else if cmd == nullaryCmd then doNullary mod
      else makeExpCopy mod
      getXNext

/-! ## Secondary, tertiary and other expressions (§862–§868) -/

/-- §862, §864, §868. Makes sure that an expression can begin with the current token. -/
private def checkStart (what : String) : Proc Unit := proc do
  let cmd ← curCmd.get
  if cmd < minPrimaryCommand || cmd > maxPrimaryCommand then badExp what

/-- Applies the operator that is the current token to the value in the capsule `p` and to the operand that comes next. If the operator is
a macro, whose command is `macroCmd`, this returns `true`, and its expansion begins with the current token. -/
@[inline] private def applyOperator (scanOperand : Proc Unit) (macroCmd p : Int32) : Proc Bool := proc do
  let c ← curMod.get
  if (← curCmd.get) != macroCmd then
    getXNext
    scanOperand
    doBinary p c
    return false
  let x ← curSym.get
  setRefCount c ((← refCount c) + 1)
  getXNext
  scanOperand
  backInput
  -- §863
  let first ← getAvail
  let second ← getAvail
  setLink first second
  setInfo first p
  setInfo second (← stashCurExp)
  macroCall c first x
  setRefCount c ((← refCount c) - 1)
  getXNext
  return true

set_option compiler.ignoreBorrowAnnotation true in
/-- §862 -/
@[export leanmf_scan_secondary] partial def scanSecondaryImpl : Proc Unit := proc do
  checkStart "A secondary"
  scanPrimary
  operations
where
  operations : Proc Unit := proc do
    let cmd ← curCmd.get
    if cmd >= minSecondaryCommand && cmd <= maxSecondaryCommand then
      if ← applyOperator scanPrimary secondaryPrimaryMacroCmd (← stashCurExp) then scanSecondaryImpl else operations

set_option compiler.ignoreBorrowAnnotation true in
/-- §864 -/
@[export leanmf_scan_tertiary] partial def scanTertiaryImpl : Proc Unit := proc do
  checkStart "A tertiary"
  scanSecondary
  if (← curType.get) == futurePenType then materializePen
  operations
where
  operations : Proc Unit := proc do
    let cmd ← curCmd.get
    if cmd >= minTertiaryCommand && cmd <= maxTertiaryCommand then
      if ← applyOperator scanSecondary tertiarySecondaryMacroCmd (← stashCurExp) then scanTertiaryImpl else operations

set_option compiler.ignoreBorrowAnnotation true in
/-- §868 -/
@[export leanmf_scan_expression] partial def scanExpressionImpl : Proc Unit := proc do start (← varFlag.get)
where
  start (flag : Int32) : Proc Unit := proc do
    checkStart "An"
    scanTertiary
    operations flag
  operations (flag : Int32) : Proc Unit := proc do
    let cmd ← curCmd.get
    if cmd < minExpressionCommand || cmd > maxExpressionCommand || cmd == equalsCmd && flag == assignmentCmd then return
    let p ← stashCurExp
    let t ← type p
    if cmd < ampersandCmd || cmd == ampersandCmd && (t == pairType || t == pathType) then
      if ← scanPath p then operations flag
    else if ← applyOperator scanTertiary expressionTertiaryMacroCmd p then start flag
    else operations flag

end Mf
