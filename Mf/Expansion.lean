import Mf.FileNames
import Mf.Macros

/-!
# Expanding the next token (§706–§765, §892)

Macros, conditionals, loops and `input` disappear while Metafont reads its input: `getXNext` puts in their place what they stand
for. The arguments of a macro and the conditions can be expressions, so this and the reading of expressions call each other.
-/

namespace Mf

open Tex

/-! ## Calling macros (§719–§737) -/

/-- §722. Prints the name of a macro. That is the symbolic token `x`, or the first two arguments if `x` is null. -/
private def printMacroName (arguments x : Pointer) : Proc Unit := proc do
  if x != null then return ← slowPrint (← text x)
  let p ← info arguments
  let at_ ← info (← link arguments)
  if p == null then slowPrint (← text (← info at_))
  else
    let q ← lastNode p
    setLink q at_
    showTokenList p null 1000 0
    setLink q null

/-- §723. Prints argument number `n`, which is the capsule or token list `q`, for a parameter of the kind `kind`. -/
private def printArg (q n kind : Int32) : Proc Unit := proc do
  let isExpr := (← link q) == void
  let isText := kind >= (← textBase) || kind == textMacro
  printNl (if isExpr then "(EXPR" else if isText then "(TEXT" else "(SUFFIX")
  printInt n
  print ")<-"
  if isExpr then printExp q 1 else showTokenList q null 1000 0

/-- The arguments that a macro has so far. They are a list. -/
private structure Arguments where
  first : Pointer
  last : Pointer
  count : Int32

/-- §724 -/
private partial def Arguments.ofList (p : Pointer) : MfM Arguments := do
  if p == null then return { first := null, last := null, count := 0 }
  go p 1
where
  go (q count : Int32) : MfM Arguments := do
    let next ← link q
    if next == null then return { first := p, last := q, count } else go next (count + 1)

/-- §728. Adds the current expression to the arguments, for a parameter of the kind `kind`. -/
private def Arguments.append (arguments : Arguments) (kind : Int32) : MfM Arguments := do
  let p ← getAvail
  let argument ← if (← curType.get) == tokenListType then curExp.get else stashCurExp
  setInfo p argument
  if (← tracingMacros.get) > 0 then
    beginDiagnostic
    printArg argument arguments.count kind
    endDiagnostic false
  if arguments.first == null then return { first := p, last := p, count := arguments.count + 1 }
  setLink arguments.last p
  return { arguments with last := p, count := arguments.count + 1 }

/-- §721. Shows the text of a macro that is called, and the arguments that it has already. -/
private partial def traceCall (definition x : Pointer) (arguments : Arguments) : Proc Unit := proc do
  beginDiagnostic
  printLn
  printMacroName arguments.first x
  if arguments.count == 3 then print "@#"
  showMacro definition null 100000
  printArguments arguments.first 0
  endDiagnostic false
where
  printArguments (p n : Int32) : Proc Unit := proc do
    if p != null then
      printArg (← info p) n 0
      printArguments (← link p) (n + 1)

/-- §730. Reads a list of tokens up to the right delimiter `r` for the left delimiter `l`, or if these are null up to the end of the
statement. -/
private partial def scanTextArg (l r : Pointer) : Proc Unit := proc do
  warningInfo.set l
  scannerStatus.set absorbing
  let head ← holdHead
  setLink head null
  tokens head 1
  curExp.set (← link head)
  curType.set tokenListType
  scannerStatus.set normal
where
  /-- §731, §732. `balance` counts the delimiters or the groups that are open. -/
  tokens (p balance : Int32) : Proc Unit := proc do
    getNext
    let cmd ← curCmd.get
    let mod ← curMod.get
    let isOpening := if l == null then cmd == beginGroupCmd else cmd == leftDelimiterCmd && mod == r
    let isClosing := if l == null then cmd == endGroupCmd else cmd == rightDelimiterCmd && mod == l
    if balance == 1 && (isClosing || l == null && cmd > commaCmd) then return
    let q ← curTok
    setLink p q
    tokens q (if isOpening then balance + 1 else if isClosing then balance - 1 else balance)

/-- §727, §735. Makes sure that an argument is followed by the right delimiter `r` for `l`. -/
private def checkEndOfArguments (l r : Pointer) : Proc Unit := proc do
  if (← curCmd.get) != rightDelimiterCmd || (← curMod.get) != l then
    missingToken r
    help #["I've gotten to the end of the macro parameter list.", "You might want to delete some tokens before continuing."]
    backError

/-- §725–§729. Reads the arguments in delimiters for the parameters from `p` on, where the last delimiters were `l` and `r`. Returns
these arguments with those from before, and the node after the parameters. -/
private partial def scanDelimitedArguments (x p l r : Pointer) (arguments : Arguments) : MfM (Pointer × Arguments) := do
  let kind ← info p
  if kind < (← exprBase) then
    if (← curCmd.get) == commaCmd then
      printErr "Too many arguments to "
      printMacroName arguments.first x
      printChar ';'
      printNl "  Missing `"
      slowPrint (← text r)
      print "' has been inserted"
      help #["I'm going to assume that the comma I just read was a", "right delimiter, and then I'll begin expanding the macro.",
        "You might want to delete some tokens before continuing."]
      error
    return (p, arguments)
  let isAfterComma := (← curCmd.get) == commaCmd
  if !isAfterComma then getXNext
  let next ← link p
  if !isAfterComma && (← curCmd.get) != leftDelimiterCmd then
    reportMissing kind
    return ← scanDelimitedArguments x next l r (← arguments.append kind)
  let l ← if isAfterComma then pure l else curSym.get
  let r ← if isAfterComma then pure r else curMod.get
  if kind >= (← textBase) then scanTextArg l r
  else
    getXNext
    if kind >= (← suffixBase) then scanSuffix else scanExpression
  if (← curCmd.get) != commaCmd then
    if (← info next) < (← exprBase) then checkEndOfArguments l r
    else if (← curCmd.get) != rightDelimiterCmd || (← curMod.get) != l then
      missingErr ","
      help #["I've finished reading a macro argument and am about to",
        "read another; the arguments weren't delimited correctly.",
        "You might want to delete some tokens before continuing."]
      backError
      curCmd.set commaCmd
  scanDelimitedArguments x next l r (← arguments.append kind)
where
  reportMissing (kind : Int32) : Proc Unit := proc do
    printErr "Missing argument to "
    printMacroName arguments.first x
    help #["That macro has more parameters than you thought.", "I'll continue by pretending that each missing argument",
      "is either zero or null."]
    curExp.set 0
    curType.set (if kind >= (← suffixBase) then tokenListType else knownType)
    backError
    curCmd.set rightDelimiterCmd

/-- §735. Reads a suffix, which can have delimiters. -/
private def scanDelimitedSuffix : Proc Unit := proc do
  if (← curCmd.get) != leftDelimiterCmd then return ← scanSuffix
  let l ← curSym.get
  let r ← curMod.get
  getXNext
  scanSuffix
  checkEndOfArguments l r
  getXNext

/-- §733. Reads the arguments without delimiters of a macro of the kind `kind`. -/
private def scanUndelimitedArguments (x kind : Int32) (arguments : Arguments) : MfM Arguments := do
  let mut arguments := arguments
  if kind < textMacro then
    getXNext
    let cmd ← curCmd.get
    if kind != suffixMacro && (cmd == equalsCmd || cmd == assignmentCmd) then getXNext
  if kind == primaryMacro then scanPrimary
  else if kind == secondaryMacro then scanSecondary
  else if kind == tertiaryMacro then scanTertiary
  else if kind == exprMacro then scanExpression
  else if kind == ofMacro then
    -- §734
    scanExpression
    arguments ← arguments.append 0
    if (← curCmd.get) != ofTokenCmd then
      missingErr "of"
      print " for "
      printMacroName arguments.first x
      help #["I've got the first argument; will look now for the other."]
      backError
    getXNext
    scanPrimary
  else if kind == suffixMacro then scanDelimitedSuffix
  else scanTextArg null null
  backInput
  arguments.append kind

/-- §736, §737. Makes sure that `paramStack` has room for `n` more arguments. -/
private def reserveParameters (n : Int32) : Proc Unit := proc do
  let needed := (← paramPtr.get) + n
  if needed > (← maxParamStack.get) then
    maxParamStack.set needed
    if needed > (← config (·.paramSize)) then overflow "parameter stack size" (← config (·.paramSize))

/-- §737 -/
private def pushParameter (p : Pointer) : Proc Unit := proc do
  paramStack.set (← paramPtr.get) p
  paramPtr.incr

/-- §720. Calls the macro `definition`. Its name is the symbolic token `x`, or null if it is among the arguments, of which the list
`arguments` has the first ones. -/
partial def macroCall (definition arguments x : Pointer) : Proc Unit := proc do
  setRefCount definition ((← refCount definition) + 1)
  let arguments ← Arguments.ofList arguments
  if (← tracingMacros.get) > 0 then traceCall definition x arguments
  curCmd.set (commaCmd + 1)
  let (r, arguments) ← scanDelimitedArguments x (← link definition) null null arguments
  let kind ← info r
  let arguments ← if kind != generalMacro then scanUndelimitedArguments x kind arguments else pure arguments
  -- §736
  endFinishedLists
  reserveParameters arguments.count
  beginTokenList definition macroText
  name.set x
  loc.set (← link r)
  if arguments.count > 0 then
    pushAll arguments.first
    flushList arguments.first
where
  pushAll (p : Pointer) : Proc Unit := proc do
    if p != null then
      pushParameter (← info p)
      pushAll (← link p)

/-! ## Conditionals (§738–§751, §892)

The conditionals that are being read form a stack: the innermost one is `curIf`, `ifLimit` and `ifLine`, and the others are nodes
that `condPtr` leads to.
-/

/-- §738 -/
private abbrev ifNodeSize : Int32 := 2

/-- §744 -/
private def pushCondition : Proc Unit := proc do
  let p ← getNode ifNodeSize
  setLink p (← condPtr.get)
  setKind p (← ifLimit.get) (← curIf.get)
  setValue p (← ifLine.get)
  condPtr.set p
  ifLimit.set ifCode
  ifLine.set (← line.get)
  curIf.set ifCode

/-- §745 -/
def popCondition : Proc Unit := proc do
  let p ← condPtr.get
  ifLine.set (← value p)
  curIf.set (← nameType p)
  ifLimit.set (← type p)
  condPtr.set (← link p)
  freeNode p ifNodeSize

/-- §746. Sets `ifLimit` for the conditional that was innermost when `condPtr` was `p`. -/
private partial def changeIfLimit (limit : Int32) (p : Pointer) : Proc Unit := proc do
  let innermost ← condPtr.get
  if p == innermost then ifLimit.set limit else search innermost
where
  search (q : Pointer) : Proc Unit := proc do
    if q == null then confusion "if"
    let next ← link q
    if next == p then setType q limit else search next

/-- §742. Skips to the next `elseif`, `else` or `fi` that does not belong to a conditional in the skipped text. -/
private partial def passText : Proc Unit := proc do
  scannerStatus.set skipping
  warningInfo.set (← line.get)
  go 0
  scannerStatus.set normal
where
  /-- `l` is how many conditionals the skipped text has left open. -/
  go (l : Int32) : Proc Unit := proc do
    getNext
    let cmd ← curCmd.get
    if cmd == ifTestCmd then go (l + 1)
    else if cmd != fiOrElseCmd then
      if cmd == stringTokenCmd then deleteStrRef (← curMod.get)
      go l
    else if l != 0 then go (if (← curMod.get) == fiCode then l - 1 else l)

/-- §892. Reads an expression that should be `true` or `false`. -/
private def getBoolean : Proc Unit := proc do
  getXNext
  scanExpression
  if (← curType.get) != booleanType then
    expErr "Undefined condition will be treated as `false'"
    help #["The expression shown above should have had a definite", "true-or-false value. I'm changing it to `false'."]
    putGetFlushError falseOp
    curType.set booleanType

/-- §747 -/
private def checkColon : Proc Unit := proc do
  if (← curCmd.get) != colonCmd then
    missingErr ":"
    help #["There should've been a colon after the condition.", "I shall pretend that one was there."]
    backError

/-- §748. Begins a conditional, and skips what comes before the first branch whose condition is true. -/
private partial def conditional : Proc Unit := proc do
  pushCondition
  condition (← condPtr.get)
where
  condition (this : Pointer) : Proc Unit := proc do
    getBoolean
    if (← tracingCommands.get) > unity then
      -- §750
      beginDiagnostic
      print (if (← curExp.get) == trueOp then "{true}" else "{false}")
      endDiagnostic false
    branch this elseIfCode
  /-- Begins a branch if `curExp` is true. The branch can end with anything up to `limit`. -/
  branch (this : Pointer) (limit : Int32) : Proc Unit := proc do
    checkColon
    if (← curExp.get) == trueOp then return ← changeIfLimit limit this
    skipBranch this
    let mod ← curMod.get
    curIf.set mod
    ifLine.set (← line.get)
    if mod == fiCode then popCondition
    else if mod == elseIfCode then condition this
    else
      curExp.set trueOp
      getXNext
      branch this fiCode
  /-- §749. Skips to the end of this branch, and past conditionals that began while its condition was read. -/
  skipBranch (this : Pointer) : Proc Unit := proc do
    passText
    if (← condPtr.get) != this then
      if (← curMod.get) == fiCode then popCondition
      skipBranch this

/-- §751. Skips the rest of a conditional when a branch of it ends. -/
private partial def endBranch : Proc Unit := proc do
  let mod ← curMod.get
  let limit ← ifLimit.get
  if mod <= limit then
    skipToFi
    popCondition
  else if limit == ifCode then
    missingErr ":"
    backInput
    curSym.set (← frozenColon)
    insError
  else
    printErr "Extra "
    printCmdMod fiOrElseCmd mod
    help #["I'm ignoring this; it doesn't match any if."]
    error
where
  skipToFi : Proc Unit := proc do
    if (← curMod.get) != fiCode then
      passText
      skipToFi

/-! ## Loops (§752–§765)

The loops that are being repeated form a stack, whose innermost one is `loopPtr`. The `info` of its node is the text of the loop.
-/

/-- §752. What comes next in a loop: the values in `loopList` if this is null, `void` for a loop without an end, or a progression. -/
field loopType := left 1
/-- §752. The capsules or token lists that a loop has not reached. -/
field loopList := right 1
private abbrev loopNodeSize : Int32 := 2

/-- §752. An arithmetic progression, whose `value` is the next number. -/
field stepSize := right 2
field finalValue := right 3
private abbrev progressionNodeSize : Int32 := 4

/-- §763. Leaves the innermost loop. -/
partial def stopIteration : Proc Unit := proc do
  let s ← loopPtr.get
  let p ← loopType s
  if p > void then freeNode p progressionNodeSize
  else if p == null then freeValues (← loopList s)
  loopPtr.set (← link s)
  flushTokenList (← info s)
  freeNode s loopNodeSize
where
  freeValues (q : Pointer) : Proc Unit := proc do
    if q == null then return
    let p ← info q
    if p != null then
      if (← link p) == void then
        recycleValue p
        freeNode p valueNodeSize
      else flushTokenList p
    let next ← link q
    freeAvail q
    freeValues next

/-- §760. Makes Metafont read the text of the innermost loop with the next value, or leaves the loop if there is none. -/
private def resumeIteration : Proc Unit := proc do
  let s ← loopPtr.get
  let p ← loopType s
  if p == void then return ← beginTokenList (← info s) foreverText
  if p > void then
    let v ← value p
    let step ← stepSize p
    let last ← finalValue p
    if step > 0 && v > last || step < 0 && v < last then return ← stopIteration
    curExp.set v
    curType.set knownType
    let argument ← stashCurExp
    setValue p (v + step)
    start (← info s) argument
  else
    let q ← loopList s
    if q == null then return ← stopIteration
    setLoopList s (← link q)
    let argument ← info q
    freeAvail q
    start (← info s) argument
where
  start (text argument : Pointer) : Proc Unit := proc do
    beginTokenList text loopText
    reserveParameters 1
    pushParameter argument
    if (← tracingCommands.get) > unity then
      -- §762
      beginDiagnostic
      printNl "{loop value="
      if argument != null && (← link argument) == void then printExp argument 1 else showTokenList argument null 50 0
      printChar '}'
      endDiagnostic false

/-- §754. Makes sure that a limit of a progression is known. -/
private def checkProgression (what : String) : Proc Unit := proc do
  if (← curType.get) != knownType then
    expErr "Improper "
    print what
    print " has been replaced by 0"
    help #["When you say `for x=a step b until c',", "the initial value `a' and the step size `b'",
      "and the final value `c' must have known numeric values.", "I'm zeroing this one. Proceed, with fingers crossed."]
    putGetFlushError 0

/-- §755. Begins a loop. -/
private partial def beginIteration : Proc Unit := proc do
  let kind ← curMod.get
  let x ← curSym.get
  let s ← getNode loopNodeSize
  let parameter ← if kind == startForever then do
      setLoopType s void
      getXNext
      pure null
    else do
      getSymbol
      let p ← getNode tokenNodeSize
      setInfo p (← curSym.get)
      setValue p kind
      getXNext
      if (← curCmd.get) != equalsCmd && (← curCmd.get) != assignmentCmd then
        missingErr "="
        help #["The next thing in this loop should have been `=' or `:='.",
          "But don't worry; I'll pretend that an equals sign", "was present, and I'll look for the values next."]
        backError
      setLoopType s null
      setLoopList s null
      values ((← exprBase) == kind) s (s + 1)
      pure p
  -- §756
  if (← curCmd.get) != colonCmd then
    missingErr ":"
    help #["The next thing in this loop should have been a `:'.", "So I'll pretend that a colon was present;",
      "everything from here to `endfor' will be iterated."]
    backError
  -- §758
  let last ← getAvail
  setInfo last (← frozenRepeatLoop)
  scannerStatus.set loopDefining
  warningInfo.set x
  setInfo s (← scanToks iterationCmd parameter last 0)
  scannerStatus.set normal
  setLink s (← loopPtr.get)
  loopPtr.set s
  resumeIteration
where
  /-- §764. Reads the values of the loop `s` into the list after `q`. The first node links to them from `s + 1`. -/
  values (isExpr : Bool) (s q : Pointer) : Proc Unit := proc do
    getXNext
    if isExpr then
      if (← curCmd.get) == commaCmd then return ← values isExpr s q
      if (← curCmd.get) == colonCmd then return
      scanExpression
      if (← curCmd.get) == stepTokenCmd && q == s + 1 then return ← progression s
      curExp.set (← stashCurExp)
    else scanSuffix
    let next ← getAvail
    setLink q next
    setInfo next (← curExp.get)
    curType.set vacuousType
    if (← curCmd.get) == commaCmd then values isExpr s next
  /-- §765 -/
  progression (s : Pointer) : Proc Unit := proc do
    checkProgression "initial value"
    let p ← getNode progressionNodeSize
    setValue p (← curExp.get)
    getXNext
    scanExpression
    checkProgression "step size"
    setStepSize p (← curExp.get)
    if (← curCmd.get) != untilTokenCmd then
      missingErr "until"
      help #["I assume you meant to say `until' after `step'.", "So I'll look for the final value and colon next."]
      backError
    getXNext
    scanExpression
    checkProgression "final value"
    setFinalValue p (← curExp.get)
    setLoopType s p

/-- §712. Does what is at the end of the text of a loop. -/
private def repeatLoop : Proc Unit := proc do
  endFinishedLists
  if (← loopPtr.get) != null then return ← resumeIteration
  printErr "Lost loop"
  help #["I'm confused; after exiting from a loop, I still seem", "to want to repeat it. I'll try to forget the problem."]
  error

/-- §713. Does `exitif`. -/
private partial def exitTest : Proc Unit := proc do
  getBoolean
  let condition ← curExp.get
  if (← tracingCommands.get) > unity then showCmdMod nullaryCmd condition
  let isEnd := (← curCmd.get) == semicolonCmd
  if condition != trueOp then
    if !isEnd then
      missingErr ";"
      help #["After `exitif <boolean expr>' I expect to see a semicolon.", "I shall pretend that one was there."]
      backError
  else if (← loopPtr.get) == null then
    printErr "No loop is in progress"
    help #["Why say `exitif' when there's nothing to exit from?"]
    if isEnd then error else backError
  else
    if (← leaveLoopText) != (← info (← loopPtr.get)) then fatalError "*** (loop confusion)"
    stopIteration
where
  /-- §714. Leaves the levels of input up to the text of a loop, which this returns. -/
  leaveLoopText : Proc Pointer := proc do
    if ← isReadingLine then
      endFileReading
      return ← leaveLoopText
    let isLoop := (← index.get) <= loopText
    let p ← start.get
    endTokenList
    if isLoop then return p else leaveLoopText

/-! ## Expansion (§706–§718) -/

/-- §716. Does `scantokens`: makes Metafont read a string as if it were a file with one line. -/
private def scanString : Proc Unit := proc do
  getXNext
  scanPrimary
  if (← curType.get) != stringType then
    expErr "Not a string"
    help #["I'm going to flush this expression, since", "scantokens should be followed by a known string."]
    return ← putGetFlushError 0
  backInput
  let s ← curExp.get
  let size ← length s
  if size > 0 then
    -- §717
    beginFileReading
    name.set 2
    let start ← first.get
    let stop := start + size
    if stop >= (← maxBufStack.get) then
      let capacity ← config (·.bufSize)
      maxBufStack.set (min (stop + 1) capacity)
      if stop >= capacity then overflow "buffer size" capacity
    let from_ ← strStart.get s
    for k in upTo 0 (size - 1) do buffer.set (start + k) (← poolChar (from_ + k))
    limit.set stop
    startLine
    flushCurExp 0

/-- §707. Expands the current token. -/
private partial def expand : Proc Unit := proc do
  let cmd ← curCmd.get
  let mod ← curMod.get
  if cmd == definedMacroCmd then return ← macroCall mod null (← curSym.get)
  if (← tracingCommands.get) > unity then showCurCmdMod
  if cmd == ifTestCmd then conditional
  else if cmd == fiOrElseCmd then endBranch
  else if cmd == inputCmd then
    if mod > 0 then forceEof.set true else startInput
  else if cmd == iterationCmd then
    if mod != endFor then return ← beginIteration
    -- §708
    printErr "Extra `endfor'"
    help #["I'm not currently working on a for loop,", "so I had better not try to end anything."]
    error
  else if cmd == repeatLoopCmd then repeatLoop
  else if cmd == exitTestCmd then exitTest
  else if cmd == expandAfterCmd then
    -- §715
    getNext
    let p ← curTok
    getNext
    if (← curCmd.get) < minCommand then expand else backInput
    backList p
  else if cmd == scanTokensCmd then scanString

set_option compiler.ignoreBorrowAnnotation true in
/-- §718 -/
@[export leanmf_get_x_next] partial def getXNextImpl : Proc Unit := proc do
  getNext
  if (← curCmd.get) < minCommand then
    let saved ← stashCurExp
    expandAll
    unstashCurExp saved
where
  expandAll : Proc Unit := proc do
    expand
    getNext
    if (← curCmd.get) < minCommand then expandAll

end Mf
