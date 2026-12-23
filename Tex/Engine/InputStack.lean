import Tex.ETeX.PseudoFiles

/-!
# The input stack (§300–§330)

`cur_input` is the six globals `state`, `index`, `start`, `loc`, `limit` and `name`. When the input is a token list,
`index` is its type and `limit` is where its parameters start in `paramStack`.
-/

namespace Tex.Engine

def saveInput (level : Int32) : Proc Unit := proc do
  inputStack.set (8 * level) (← state.get)
  inputStack.set (8 * level + 1) (← index.get)
  inputStack.set (8 * level + 2) (← start.get)
  inputStack.set (8 * level + 3) (← loc.get)
  inputStack.set (8 * level + 4) (← limit.get)
  inputStack.set (8 * level + 5) (← name.get)

def restoreInput (level : Int32) : Proc Unit := proc do
  let state' ← inputStack.get (8 * level)
  let index' ← inputStack.get (8 * level + 1)
  let start' ← inputStack.get (8 * level + 2)
  let loc' ← inputStack.get (8 * level + 3)
  let limit' ← inputStack.get (8 * level + 4)
  let name' ← inputStack.get (8 * level + 5)
  state.set state'
  index.set index'
  start.set start'
  loc.set loc'
  limit.set limit'
  name.set name'

/-- §321. Enters a new input level. What it has counts as read where the last token does. -/
def pushInput : Proc Unit := proc do
  let level ← inputPtr.get
  if level > (← maxInStack.get) then
    maxInStack.set level
    if level == (← config (·.stackSize)) then overflow "input stack size" (← config (·.stackSize))
  saveInput level
  if ← marksSources.get then levelPlaces.set (level + 1) (← currentPlace)
  inputPtr.set (level + 1)

/-- §323. Enters a new input level for the token list `p` of type `t`, which goes on at `next`. -/
def pushList (p t next : Int32) : Proc Unit := proc do
  pushInput
  state.set tokenList
  start.set p
  index.set t
  loc.set next

/-- §322. Returns to the input level before. -/
def popInput : Proc Unit := proc do
  inputPtr.decr
  restoreInput (← inputPtr.get)

/-- Prints `~` and a dot for each level of the input, or `~~` if `\tracingstacklevels` keeps what happens at that level out
of traces. Returns whether it does. -/
def printLevel (level : Int32) : Proc Bool := proc do
  let isTooDeep := level >= (← tracingStackLevels.get)
  printChar '~'
  if isTooDeep then printChar '~'
  else for _ in upTo 1 level do printChar '.'
  return isTooDeep

/-- §323. Makes TeX read the token list `p` of type `t` before the rest of its input. -/
def beginTokenList (p : Pointer) (t : Int32) : Proc Unit := proc do
  if t < macroText then pushList p t p
  else
    pushList p t (← link p)
    addTokenRef p
    if t == macroText then limit.set (← paramPtr.get)
    else
      if (← tracingMacros.get) > 1 then
        beginDiagnostic
        printNl ""
        if t == markText then printEsc "mark"
        else if t == writeText then printEsc "write"
        else if t == interCharText then printEsc "XeTeXinterchartoks"
        else printCmdChr assignToksCmd (t - outputText + outputRoutine.loc)
        print "->"
        tokenShow p
        endDiagnostic false

/-- §323 -/
def backList (p : Pointer) : Proc Unit := beginTokenList p backedUp
def insList (p : Pointer) : Proc Unit := beginTokenList p inserted

/-- §324. Leaves a token list that has been read. -/
partial def endTokenList : Proc Unit := proc do
  let t ← index.get
  if t >= backedUp then
    if t <= inserted then flushList (← start.get)
    else
      deleteTokenRef (← start.get)
      if t == macroText then flushParameters (← limit.get)
  else if t == uTemplate then
    if (← alignState.get) > 500000 then alignState.set 0
    else fatalError "(interwoven alignment preambles are not allowed)"
  popInput
where
  flushParameters (stop : Int32) : Proc Unit := proc do
    let k ← paramPtr.get
    if k > stop then
      paramPtr.set (k - 1)
      flushList (← paramStack.get (k - 1))
      flushParameters stop

/-- §325. Leaves the token lists that have been read to their end, which saves space on the stack. In TeX Live the output
routine stays, so that errors at its end still show it. -/
partial def endFinishedLists : Proc Unit := proc do
  if (← state.get) == tokenList && (← loc.get) == null then
    let kind ← index.get
    if kind == vTemplate then return
    if kind == outputText then if ← config (·.isTexLive) then return
    endTokenList
    endFinishedLists

/-- §325. Makes `curTok` the next token to be read. -/
def backInput : Proc Unit := proc do
  let isMarking ← marksSources.get
  let place ← if isMarking then currentPlace else pure 0
  endFinishedLists
  let p ← getAvail
  let t ← curTok.get
  setInfo p t
  if t < rightBraceLimit then
    if t < leftBraceLimit then alignState.decr else alignState.incr
  pushList p backedUp p
  if isMarking then
    levelPlaces.set (← inputPtr.get) place
    lastToken.set p

/-- Puts the current token back after `action`, which reads what follows it. -/
@[inline] def backAfter {ρ : Type} [CellValue ρ] (action : Body ρ Unit) : Body ρ Unit := do
  let t ← curTok.get
  let isMarking ← marksSources.get
  let own ← if isMarking then places.get (← lastToken.get) else pure 0
  let current ← if isMarking then currentPlace else pure 0
  action
  curTok.set t
  backInput
  if isMarking then
    places.set (← loc.get) own
    levelPlaces.set (← inputPtr.get) current

/-- §327. Puts the current token back and reports an error. -/
def backError : Proc Unit := proc do
  backInput
  error
/-- §327. Puts the current token back as one that TeX inserted, and reports an error. -/
def insError : Proc Unit := proc do
  backInput
  index.set inserted
  error

set_option compiler.ignoreBorrowAnnotation true in
/-- §328 -/
@[export leantex_begin_file_reading] def beginFileReadingImpl : Proc Unit := proc do
  let level ← inOpen.get
  if level == (← config (·.maxInOpen)) then overflow "text input levels" (← config (·.maxInOpen))
  if (← first.get) == (← config (·.bufSize)) then overflow "buffer size" (← config (·.bufSize))
  inOpen.set (level + 1)
  pushInput
  index.set (level + 1)
  eofSeen.set (level + 1) 0
  grpStack.set (level + 1) (← curBoundary.get)
  ifStack.set (level + 1) (← condPtr.get)
  lineStack.set (level + 1) (← line.get)
  fileStack.set (level + 1) (← curFile.get)
  curFile.set 0
  sourceStack.set (level + 1) (← curSource.get)
  curSource.set 0
  start.set (← first.get)
  state.set midLine
  name.set 0

/-- §329. Leaves a file or a line from the terminal. -/
def endFileReading : Proc Unit := proc do
  let level ← index.get
  first.set (← start.get)
  line.set (← lineStack.get level)
  curFile.set (← fileStack.get level)
  curSource.set (← sourceStack.get level)
  if (← name.get) == 18 || (← name.get) == 19 then pseudoClose
  else if (← name.get) > 17 then
    let files := (← env).inputFile
    noteUse (← files.get)[level.toNatClampNeg]!
    files.modify (·.set! level.toNatClampNeg {})
  popInput
  inOpen.decr

set_option compiler.ignoreBorrowAnnotation true in
/-- §330 -/
@[export leantex_clear_for_error_prompt] partial def clearForErrorPromptImpl : Proc Unit := proc do
  if (← state.get) != tokenList && (← name.get) == 0 && (← inputPtr.get) > 0 && (← loc.get) > (← limit.get) then
    endFileReading
    clearForErrorPromptImpl
  else printLn

/-! ## Showing where TeX is (§310–§320) -/

/-- §313. Prints where a line of characters comes from. -/
private def printLineLocation : Proc Unit := proc do
  let name ← name.get
  if name > 17 then
    printNl "l."
    let index ← index.get
    printInt (← if index == (← inOpen.get) then line.get else lineStack.get (index + 1))
  else if name == 0 then printNl (if (← basePtr.get) == 0 then "<*>" else "<insert> ")
  else
    printNl "<read "
    if name == 17 then printChar '*' else printInt (name - 1)
    printChar '>'
  printChar ' '

/-- §314. Prints the type of a token list. -/
private def printTokenListType : Proc Unit := proc do
  let t ← index.get
  if t == macroText then
    printLn
    printCs (← name.get)
  else if t == backedUp || t == backedUpChar then
    printNl (if (← loc.get) == null then "<recently read> " else "<to be read again> ")
  else
    printNl <| #["<argument> ", "<template> ", "<template> ", "", "", "<inserted text> ", "", "<output> ", "<everypar> ",
      "<everymath> ", "<everydisplay> ", "<everyhbox> ", "<everyvbox> ", "<everyjob> ", "<everycr> ", "<mark> ",
      "<everyeof> ", "<write> ", "<XeTeXinterchartoks> "].getD t.toNatClampNeg "?"

/-- §318. Pseudoprints the current line. -/
private def pseudoprintLine : Proc Unit := proc do
  let start ← start.get
  let limit ← limit.get
  let loc ← loc.get
  let stop := if (← buffer.get limit) == (← endLineChar.get) then limit else limit + 1
  for i in upTo start (min loc stop - 1) do printCharacter (← buffer.get i)
  if start <= loc && loc < stop then setTrickCount
  for i in upTo (max start loc) (stop - 1) do printCharacter (← buffer.get i)

/-- §317. Prints two lines from `trickBuf`, broken where the scanner is; `l` characters of the first are printed. -/
private def printContextLines (l : Int32) : Proc Unit := proc do
  let errorLine ← config (·.errorLine)
  let halfErrorLine ← config (·.halfErrorLine)
  if (← trickCount.get) == 1000000 then setTrickCount
  let firstCount ← firstCount.get
  let m := min (← tally.get) (← trickCount.get) - firstCount
  let n := min (l + firstCount) halfErrorLine
  let p ← if l + firstCount <= halfErrorLine then pure 0 else do
    print "..."
    pure (l + firstCount - halfErrorLine + 3)
  for q in upTo p (firstCount - 1) do printChar (← trickBuf.get (q % errorLine))
  printLn
  for _ in upTo 1 n do printChar ' '
  let p := if m + n <= errorLine then firstCount + m else firstCount + (errorLine - n - 3)
  for q in upTo firstCount (p - 1) do printChar (← trickBuf.get (q % errorLine))
  if m + n > errorLine then print "..."

/-- §312. Displays the current level, unless it is a token that was put back and has been read again. -/
private def showLevel : Proc Bool := proc do
  let isTokenList := (← state.get) == tokenList
  if (← basePtr.get) != (← inputPtr.get) && isTokenList && (← index.get) == backedUp && (← loc.get) == null then
    return false
  tally.set 0
  let setting ← selector.get
  if isTokenList then printTokenListType else printLineLocation
  let l ← tally.get
  tally.set 0
  selector.set pseudo
  trickCount.set 1000000
  if !isTokenList then pseudoprintLine
  else if (← index.get) < macroText then showTokenList (← start.get) (← loc.get) 100000
  else showTokenList (← link (← start.get)) (← loc.get) 100000
  selector.set setting
  printContextLines l
  return true

set_option compiler.ignoreBorrowAnnotation true in
/-- §311 -/
@[export leantex_show_context] partial def showContextImpl : Proc Unit := proc do
  basePtr.set (← inputPtr.get)
  saveInput (← inputPtr.get)
  showFrom (-1)
  restoreInput (← inputPtr.get)
where
  /-- Shows the levels from `basePtr` outwards; `shown` is how many were shown already, less one. -/
  showFrom (shown : Int32) : Proc Unit := proc do
    let level ← basePtr.get
    restoreInput level
    let isLast := (← state.get) != tokenList && ((← name.get) > 19 || level == 0)
    let shown ←
      if level == (← inputPtr.get) || isLast || shown < (← errorContextLines.get) then
        if ← showLevel then pure (shown + 1) else pure shown
      else if shown == (← errorContextLines.get) then do
        printNl "..."
        pure (shown + 1)
      else pure shown
    if !isLast then
      basePtr.decr
      showFrom shown

end Tex.Engine
