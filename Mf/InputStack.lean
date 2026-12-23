import Mf.Values

/-!
# The input stack (§626–§657)

`cur_input` is the five globals `index`, `start`, `loc`, `limit` and `name`. When the input is a token list, `index` is its type
and `limit` is where its parameters start in `paramStack`.
-/

namespace Mf

open Tex

/-- §626. Traces a command. -/
def showCmdMod (cmd mod : Int32) : Proc Unit := proc do
  beginDiagnostic
  printNl "{"
  printCmdMod cmd mod
  printChar '}'
  endDiagnostic false
def showCurCmdMod : Proc Unit := proc do showCmdMod (← curCmd.get) (← curMod.get)

/-! ## Levels of input (§647–§650) -/

/-- §631 -/
@[inline] def isReadingLine : MfM Bool := return (← index.get) < foreverText

private def saveInput (level : Int32) : Proc Unit := proc do
  inputStack.set (5 * level) (← index.get)
  inputStack.set (5 * level + 1) (← start.get)
  inputStack.set (5 * level + 2) (← loc.get)
  inputStack.set (5 * level + 3) (← limit.get)
  inputStack.set (5 * level + 4) (← name.get)

private def restoreInput (level : Int32) : Proc Unit := proc do
  index.set (← inputStack.get (5 * level))
  start.set (← inputStack.get (5 * level + 1))
  loc.set (← inputStack.get (5 * level + 2))
  limit.set (← inputStack.get (5 * level + 3))
  name.set (← inputStack.get (5 * level + 4))

/-- Makes sure that `inputStack` has the current level too. -/
def saveCurInput : Proc Unit := proc do saveInput (← inputPtr.get)

/-- §647. Enters a new level of input. -/
private def pushInput : Proc Unit := proc do
  let level ← inputPtr.get
  if level > (← maxInStack.get) then
    maxInStack.set level
    if level == (← config (·.stackSize)) then overflow "input stack size" (← config (·.stackSize))
  saveInput level
  inputPtr.set (level + 1)

/-- §648. Returns to the level of input before. -/
private def popInput : Proc Unit := proc do
  inputPtr.decr
  restoreInput (← inputPtr.get)

/-- §649. Makes Metafont read the token list `p` of type `t` before the rest of its input. -/
def beginTokenList (p : Pointer) (t : Int32) : Proc Unit := proc do
  pushInput
  start.set p
  index.set t
  limit.set (← paramPtr.get)
  loc.set p

/-- §649 -/
def backList (p : Pointer) : Proc Unit := beginTokenList p backedUp

/-- §650. Leaves a token list that has been read. -/
partial def endTokenList : Proc Unit := proc do
  let t ← index.get
  let p ← start.get
  if t == backedUp || t == inserted then flushTokenList p
  else
    if t == macroText then deleteMacRef p
    flushParameters (← limit.get)
  popInput
where
  flushParameters (stop : Int32) : Proc Unit := proc do
    let k ← paramPtr.get
    if k > stop then
      paramPtr.set (k - 1)
      let p ← paramStack.get (k - 1)
      if p != null then
        if (← link p) == void then
          recycleValue p
          freeNode p valueNodeSize
        else flushTokenList p
      flushParameters stop

/-- §652. Leaves the token lists that have been read to their end, which saves space on the stack. -/
partial def endFinishedLists : Proc Unit := proc do
  if !(← isReadingLine) && (← loc.get) == null then
    endTokenList
    endFinishedLists

/-! ## Reading a token again (§651–§653, §820) -/

/-- §651. Makes a token of what the scanner has read last. -/
def curTok : Proc Pointer := proc do
  let x ← curSym.get
  if x != 0 then
    let p ← getAvail
    setInfo p x
    return p
  let cmd ← curCmd.get
  if cmd == capsuleTokenCmd then
    let t ← curType.get
    let v ← curExp.get
    makeExpCopy (← curMod.get)
    let p ← stashCurExp
    setLink p null
    curType.set t
    curExp.set v
    return p
  let p ← getNode tokenNodeSize
  setValue p (← curMod.get)
  setKind p (if cmd == numericTokenCmd then knownType else stringType) tokenName
  return p

/-- §652. Makes the token that was read last the next one to be read. -/
def backInput : Proc Unit := proc do
  let p ← curTok
  endFinishedLists
  backList p

/-- §653. Puts the current token back and reports an error. -/
def backError : Proc Unit := proc do
  backInput
  error
/-- §653. Puts the current token back as one that Metafont inserted, and reports an error. -/
def insError : Proc Unit := proc do
  backInput
  index.set inserted
  error

set_option compiler.ignoreBorrowAnnotation true in
/-- §820 -/
@[export leanmf_put_get_error] def putGetErrorImpl : Proc Unit := proc do
  backError
  getXNext

/-! ## Files and lines from the terminal (§654–§656) -/

set_option compiler.ignoreBorrowAnnotation true in
/-- §654 -/
@[export leanmf_begin_file_reading] def beginFileReadingImpl : Proc Unit := proc do
  let level ← inOpen.get
  if level == (← config (·.maxInOpen)) then overflow "text input levels" (← config (·.maxInOpen))
  if (← first.get) == (← config (·.bufSize)) then overflow "buffer size" (← config (·.bufSize))
  inOpen.set (level + 1)
  pushInput
  index.set (level + 1)
  lineStack.set (level + 1) (← line.get)
  start.set (← first.get)
  name.set 0

/-- §655. Leaves a file or a line from the terminal. -/
def endFileReading : Proc Unit := proc do
  let level ← index.get
  first.set (← start.get)
  line.set (← lineStack.get level)
  if level != (← inOpen.get) then confusion "endinput"
  if (← name.get) > 2 then (← env).inputFile.modify (·.set! level.toNatClampNeg {})
  popInput
  inOpen.decr

set_option compiler.ignoreBorrowAnnotation true in
/-- §656 -/
@[export leanmf_clear_for_error_prompt] partial def clearForErrorPromptImpl : Proc Unit := proc do
  if (← isReadingLine) && (← name.get) == 0 && (← inputPtr.get) > 0 && (← loc.get) == (← limit.get) then
    endFileReading
    clearForErrorPromptImpl
  else printLn

/-! ## Showing where Metafont is (§634–§646) -/

/-- §637. Prints where a line comes from. -/
private def printLineLocation : Proc Unit := proc do
  let name ← name.get
  if name > 2 then
    printNl "l."
    printInt (← line.get)
  else if name == 2 then printNl "<scantokens>"
  else printNl (if name == 0 && (← filePtr.get) == 0 then "<*>" else "<insert>")
  printChar ' '

/-- §638–§640. Prints the type of a token list. -/
private def printTokenListType : Proc Unit := proc do
  let t ← index.get
  if t == foreverText then printNl "<forever> "
  else if t == loopText then
    printNl "<for("
    let p ← paramStack.get (← limit.get)
    if p != null then
      if (← link p) == void then printExp p 0 else showTokenList p null 20 (← tally.get)
    print ")> "
  else if t == parameterText then printNl "<argument> "
  else if t == backedUp then printNl (if (← loc.get) == null then "<recently read> " else "<to be read again> ")
  else if t == inserted then printNl "<inserted text> "
  else if t == macroText then
    printLn
    let name ← name.get
    if name != null then slowPrint (← text name) else printVardefName
    print "->"
  else printNl "?"
where
  /-- §640. The parameters of a macro from `vardef` begin with what its name was in front of the `@`, and with the `@`. -/
  printVardefName : Proc Unit := proc do
    let first ← limit.get
    let p ← paramStack.get first
    let rest ← paramStack.get (first + 1)
    if p == null then showTokenList rest null 20 (← tally.get)
    else
      let q ← lastNode p
      setLink q rest
      showTokenList p null 20 (← tally.get)
      setLink q null

/-- §643. Prints two lines from `trickBuf`, broken where the scanner is; `l` characters of the first are printed. -/
private def printContextLines (l : Int32) : Proc Unit := proc do
  let errorLine ← config (·.errorLine)
  let halfErrorLine ← config (·.halfErrorLine)
  if (← trickCount.get) == 1000000 then setTrickCount
  let firstCount ← firstCount.get
  let m := min (← tally.get) (← trickCount.get) - firstCount
  let n := min (l + firstCount) halfErrorLine
  let p := if l + firstCount <= halfErrorLine then 0 else l + firstCount - halfErrorLine + 3
  if p > 0 then print "..."
  for q in upTo p (firstCount - 1) do printChar (← trickBuf.get (q % errorLine))
  printLn
  for _ in upTo 1 n do printChar ' '
  let p := if m + n <= errorLine then firstCount + m else firstCount + (errorLine - n - 3)
  for q in upTo firstCount (p - 1) do printChar (← trickBuf.get (q % errorLine))
  if m + n > errorLine then print "..."

/-- §636. Shows the current level. -/
private def showLevel (isLine : Bool) : Proc Unit := proc do
  tally.set 0
  let setting ← selector.get
  if isLine then printLineLocation else printTokenListType
  let l ← tally.get
  tally.set 0
  selector.set pseudo
  trickCount.set 1000000
  let first ← start.get
  let place ← loc.get
  if isLine then
    let limit ← limit.get
    if limit > 0 then
      for i in upTo first (limit - 1) do
        if i == place then setTrickCount
        printStr (← buffer.get i)
  else if (← index.get) != macroText then showTokenList first place 100000 0
  else showMacro first place 100000
  selector.set setting
  printContextLines l

set_option compiler.ignoreBorrowAnnotation true in
/-- §635 -/
@[export leanmf_show_context] partial def showContextImpl : Proc Unit := proc do
  let level ← inputPtr.get
  saveInput level
  filePtr.set level
  levels
  restoreInput level
where
  /-- Shows the levels from `filePtr` outwards, except for tokens that were put back and have been read again. -/
  levels : Proc Unit := proc do
    let level ← filePtr.get
    restoreInput level
    let isLine ← isReadingLine
    if level == (← inputPtr.get) || isLine || (← index.get) != backedUp || (← loc.get) != null then showLevel isLine
    if !(isLine && ((← name.get) > 2 || level == 0)) then
      filePtr.decr
      levels

end Mf
