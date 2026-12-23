import Tex.Engine.Shared
import Tex.Engine.Watch

/-!
# Macro calls and expanded tokens (§371, §379–§381, §387–§401)

While a macro's arguments are read, `list` is its token list, `n` the number of arguments that are complete, `s` the
start of the delimiter after the current one, `matchChr` the character that marks its parameter, `p` the end of what
has been read of it, `m` the number of tokens and groups in that, and `rbrace` the node before its last right brace.
The arguments themselves go to `pstack`.
-/

namespace Tex.Engine

/-- §371. Appends a token to the list that ends at `p`, and returns the new end. -/
@[inline] def storeNewToken {ρ : Type} [CellValue ρ] (p : Pointer) (t : Int32) : Body ρ Pointer := do
  let q ← fastGetAvail
  setLink p q
  setInfo q t
  takePlace q
  return q

/-- Appends the simple tokens from `q` on to the list that ends at `p`, as `copySimple` asks for. `free` is the first free
node, and `count` the number of tokens so far. Calls `keepPlace` with each new node and the one that it is a copy of. -/
@[specialize] private partial def copyFrom (keepPlace : Pointer → Pointer → TexM Unit)
    (limit stop par q p free count : Int32) : Proc Pointer := proc do
  let t ← if q == null || free == null then pure 0 else info q
  let isNext ←
    if t < csTokenFlag then pure (isSimpleCharacter t && t != stop)
    else if t == stop || t == par then pure false
    else do
      let cmd ← eqType (t - csTokenFlag)
      pure (isSimpleCommand cmd && cmd < limit)
  if isNext then
    setLink p free
    setInfo free t
    keepPlace free q
    copyFrom keepPlace limit stop par (← link q) free (← link free) (count + 1)
  else
    loc.set q
    avail.set free
    dynUsed.modify (· + count)
    setLink p null
    return p

/-- Appends the simple tokens that come next in a token list to the list that ends at `p`, and returns the new end. Stops
before the token `stop`, before `\par`, and before a control sequence whose command is `limit` or a higher one. -/
def copySimple (limit stop : Int32) (p : Pointer) : Proc Pointer := proc do
  if (← state.get) != tokenList then return p
  let par ← parToken.get
  let q ← loc.get
  let free ← avail.get
  if ← marksSources.get then copyFrom (fun p q => do places.set p (← places.get q)) limit stop par q p free 0
  else copyFrom (fun _ _ => return) limit stop par q p free 0

/-- Does what `copyFrom` does, but within a group, where it copies braces as well. `depth` is what `alignState` is at `q`, and the group
ends with the brace that would make this `floor`.

An argument of the macro whose body is being read is copied from where it is, without an input level of its own. Meanwhile, `hash` is
the parameter in the body that stands for it. The arguments start at `arguments` in `paramStack`, or need a level if that is negative. -/
@[specialize] private partial def copyGroupFrom (keepPlace : Pointer → Pointer → TexM Unit)
    (cmdLimit par floor arguments q hash p free count depth : Int32) : Proc Pointer := proc do
  let t ← if q == null || free == null then pure 0 else info q
  let next ←
    if t >= csTokenFlag then
      if t == par then pure floor
      else do
        let cmd ← eqType (t - csTokenFlag)
        pure (if isSimpleCommand cmd && cmd < cmdLimit then depth else floor)
    else if isSimpleCharacter t then pure depth
    else if t == 0 || t >= rightBraceLimit then pure floor
    else pure (if t < leftBraceLimit then depth + 1 else depth - 1)
  if next != floor then
    setLink p free
    setInfo free t
    keepPlace free q
    copyGroupFrom keepPlace cmdLimit par floor arguments (← link q) hash free (← link free) (count + 1) next
  else if q == null && hash != null then
    copyGroupFrom keepPlace cmdLimit par floor arguments (← link hash) null p free count depth
  else if t >= outParamToken && t < macParamToken && arguments >= 0 && hash == null then
    let list ← paramStack.get (arguments + tokenChr t - 1)
    if list != null then copyGroupFrom keepPlace cmdLimit par floor arguments list q p free count depth
    else copyGroupFrom keepPlace cmdLimit par floor arguments (← link q) null p free count depth
  else
    avail.set free
    dynUsed.modify (· + count)
    setLink p null
    if hash != null then
      lastToken.set hash
      loc.set (← link hash)
      beginTokenList (← paramStack.get (arguments + tokenChr (← info hash) - 1)) parameter
    if hash == null && t != 0 && t < rightBraceLimit then
      alignState.set floor
      curCs.set 0
      curCmd.set rightBraceCmd
      curChr.set (tokenChr t)
      curTok.set t
      lastToken.set q
      loc.set (← link q)
    else
      alignState.set depth
      loc.set q
    return p

/-- Appends the tokens that come next in a token list to the list that ends at `p`, and returns the new end. They are in a group in which
`unbalance` braces are open. Stops where `copySimple` would, but goes on at braces and at parameters. If the group ends, its last brace
gets read but not copied, and `alignState` has become less by `unbalance`. -/
def copyGroup (cmdLimit p unbalance : Int32) : Proc Pointer := proc do
  if (← state.get) != tokenList then return p
  let par ← parToken.get
  let q ← loc.get
  let free ← avail.get
  let depth ← alignState.get
  -- A level that would be the highest one so far has to be entered, because `pushInput` counts them.
  let arguments ← if (← inputPtr.get) > (← maxInStack.get) then pure (-1) else limit.get
  if ← marksSources.get then
    copyGroupFrom (fun p q => do places.set p (← places.get q)) cmdLimit par (depth - unbalance) arguments q null p free 0 depth
  else copyGroupFrom (fun _ _ => return) cmdLimit par (depth - unbalance) arguments q null p free 0 depth

/-- §379. Puts `\relax` before the current control sequence. -/
def insertRelax : Proc Unit := proc do
  curTok.set (csTokenFlag + (← curCs.get))
  backInput
  curTok.set (csTokenFlag + frozenRelax)
  backInput
  index.set inserted

/-- §390. Makes the body of the macro, which follows the node `r`, the input. -/
private def feedBody (list r n : Int32) : Proc Unit := proc do
  endFinishedLists
  if ← marksSources.get then lastToken.set (← tempHead)
  pushList list macroText (← link r)
  addTokenRef list
  limit.set (← paramPtr.get)
  name.set (← warningIndex.get)
  if n > 0 then
    let base ← paramPtr.get
    let top := base + n
    if top > (← maxParamStack.get) then
      maxParamStack.set top
      if top > (← config (·.paramSize)) then overflow "parameter stack size" (← config (·.paramSize))
    for k in upTo 0 (n - 1) do paramStack.set (base + k) (← pstack.get k)
    paramPtr.set top

/-- §396. Gives up on the macro because an argument with `unbalance` open braces ran away. -/
private def reportRunawayArgument (n unbalance : Int32) : Proc Unit := proc do
  if (← longState.get) == callCmd then
    runaway
    printErr "Paragraph ended before "
    sprintCs (← warningIndex.get)
    print " was complete"
    help #["I suspect you've forgotten a `}', causing me to apply this",
      "control sequence to too much text. How can we recover?",
      "My plan is to forget the whole thing and hope for the best."]
    backError
  pstack.set n (← link (← tempHead))
  alignState.modify (· - unbalance)
  for k in upTo 0 n do flushList (← pstack.get k)

/-- §398. Gives up on the macro because what follows it is not what its definition asks for. -/
private def reportImproperUse : Proc Unit := proc do
  printErr "Use of "
  sprintCs (← warningIndex.get)
  print " doesn't match its definition"
  help #["If you say, e.g., `\\def\\a1{...}', then you must always",
    "put `1' after `\\a', since control sequence names are",
    "made up of letters only. The macro here has not been",
    "followed by the required stuff, so I'm ignoring it."]
  error

/-- §400. Prints argument `n` of a macro, as `\tracingmacros` asks. -/
private def traceArgument (n matchChr : Int32) : Proc Unit := proc do
  let limit ← tracingStackLevels.get
  if limit != 0 && (← inputPtr.get) >= limit then return
  beginDiagnostic
  printNl ""
  printCharacter matchChr
  printInt (n + 1)
  print "<-"
  showTokenList (← pstack.get n) null 1000
  endDiagnostic false

/-- §397. Where the delimiter goes on after `v` if the tokens from `u` up to `r` and the current one match it, or null. -/
private partial def overlap (u r v : Pointer) : Proc Pointer := proc do
  if u == r then
    if (← curTok.get) == (← info v) then link v else return null
  else if (← info u) != (← info v) then return null
  else overlap (← link u) r (← link v)

/-- Gives the character at `p` the place of the active one with its code, if what the macro of that has is still being read. -/
private def placeListed (p : Pointer) : Proc Unit := proc do
  if (← places.get p) <= 0 && (← levelPlaces.get (← inputPtr.get)) == (← lastActivePlace.get) then notePlace p

/-- §393. Appends a token that is no brace to an argument, and returns the new end. The package listings makes each letter active, with a
macro that ends with the letter itself, and prints it only when its word ends. So that letter gets a place here. No other token does,
because macros can keep it for much later, as the package acronym does with what it reads from the `.aux` file. -/
@[inline] private def storeArgumentToken {ρ : Type} [CellValue ρ] (p : Pointer) (t : Int32) : Body ρ Pointer := do
  let p ← storeNewToken p t
  if t < csTokenFlag then if tokenChr t == (← lastActive.get) then placeListed p
  return p

mutual

/-- §391. Reads the arguments for the parameters from `r` on, and then feeds the body to the scanner. -/
private partial def readArguments (list r n : Int32) : Proc Unit := proc do
  let head ← tempHead
  setLink head null
  let t ← info r
  if t >= endMatchToken || t < matchToken then matchDelimiter list n null 0 r head 0 null
  else
    let s ← link r
    let awaited ← info s
    if awaited >= matchToken && awaited <= endMatchToken then readWhole list n s (t - matchToken)
    else continueArgument list n s (t - matchToken) head 0 null

/-- §392, §393, §399. Reads an argument that no delimiter ends, which is a single token or group. -/
private partial def readWhole (list n s matchChr : Int32) : Proc Unit := proc do
  let t ← readToken
  if t == spaceToken then return ← readWhole list n s matchChr
  let head ← tempHead
  if t < rightBraceLimit || t == (← parToken.get) then return ← contribute list n s matchChr head 0 null
  acceptArgument list n s matchChr (← storeArgumentToken head t)

/-- §392. Reads tokens until the delimiter, of which the part from `r` on is still to come, has been found. -/
private partial def matchDelimiter (list n s matchChr r p m rbrace : Int32) : Proc Unit := proc do
  let t ← readToken
  if t == (← info r) then
    let r ← link r
    let awaited ← info r
    if awaited >= matchToken && awaited <= endMatchToken then
      if t < leftBraceLimit then alignState.decr
      finishArgument list n s matchChr r p m rbrace
    else matchDelimiter list n s matchChr r p m rbrace
  else if s == r then contribute list n s matchChr p m rbrace
  else if s == null then reportImproperUse
  else abandonMatch list n s matchChr r s p m rbrace

/-- §397. Adds the matched part of the delimiter to the argument, from `t` up to where another match can start. -/
private partial def abandonMatch (list n s matchChr r t p m rbrace : Int32) : Proc Unit := proc do
  let p ← storeNewToken p (← info t)
  let u ← link t
  let resumed ← overlap u r s
  if resumed != null then matchDelimiter list n s matchChr resumed p (m + 1) rbrace
  else if u == r then contribute list n s matchChr p (m + 1) rbrace
  else abandonMatch list n s matchChr r u p (m + 1) rbrace

/-- §392, §393, §395. Adds the current token, or the group that it starts, to the argument. -/
private partial def contribute (list n s matchChr p m rbrace : Int32) : Proc Unit := proc do
  let t ← curTok.get
  if t == (← parToken.get) && (← longState.get) != longCallCmd then reportRunawayArgument n 0
  else if t < leftBraceLimit then contributeGroup list n s matchChr p m 1
  else if t < rightBraceLimit then
    backInput
    printErr "Argument of "
    sprintCs (← warningIndex.get)
    print " has an extra }"
    help #["I've run across a `}' that doesn't seem to match anything.",
      "For example, `\\def\\a#1{...}' and `\\a}' would produce",
      "this error. If you simply proceed now, the `\\par' that",
      "I've just inserted will cause me to report a runaway",
      "argument that might be the root of the problem. But if",
      "your `}' was spurious, just type `2' and it will go away."]
    alignState.incr
    longState.set callCmd
    curTok.set (← parToken.get)
    insError
    matchDelimiter list n s matchChr s p m rbrace
  else
    let awaited ← info s
    if t == spaceToken && awaited <= endMatchToken && awaited >= matchToken then
      matchDelimiter list n s matchChr s p m rbrace
    else continueArgument list n s matchChr (← storeArgumentToken p t) (m + 1) rbrace

/-- §399. Adds tokens to the argument until the brace that the current token opened, or another before it, is closed. -/
private partial def contributeGroup (list n s matchChr p m unbalance : Int32) : Proc Unit := proc do
  let floor := (← alignState.get) - unbalance
  let p ← copyGroup outerCallCmd (← storeNewToken p (← curTok.get)) unbalance
  let unbalance := (← alignState.get) - floor
  if unbalance == 0 then return ← continueArgument list n s matchChr (← storeNewToken p (← curTok.get)) (m + 1) p
  let t ← readToken
  if t == (← parToken.get) && (← longState.get) != longCallCmd then reportRunawayArgument n unbalance
  else if t >= rightBraceLimit then contributeGroup list n s matchChr p m unbalance
  else if t < leftBraceLimit then contributeGroup list n s matchChr p m (unbalance + 1)
  else if unbalance > 1 then contributeGroup list n s matchChr p m (unbalance - 1)
  else continueArgument list n s matchChr (← storeNewToken p t) (m + 1) p

/-- §392. Goes on until the delimiter comes, unless there is none and the argument is a single token or group. -/
private partial def continueArgument (list n s matchChr p m rbrace : Int32) : Proc Unit := proc do
  let awaited ← info s
  if awaited > endMatchToken || awaited < matchToken then
    let q ← copySimple outerCallCmd awaited p
    matchDelimiter list n s matchChr s q (if q == p then m else m + 1) rbrace
  else finishArgument list n s matchChr s p m rbrace

/-- §400. Stores the argument that has just been read, if it is one, without the braces around it. -/
private partial def finishArgument (list n s matchChr r p m rbrace : Int32) : Proc Unit := proc do
  if s == null then
    if (← info r) == endMatchToken then feedBody list r n else readArguments list r n
  else
    let first ← link (← tempHead)
    if m == 1 && (← info p) < rightBraceLimit then
      setLink rbrace null
      freeAvail p
      let inner ← link first
      freeAvail first
      acceptArgument list n r matchChr inner
    else acceptArgument list n r matchChr first

/-- §400. Takes the list at `first` as argument `n`, and goes on with what comes at `r` in the definition. -/
private partial def acceptArgument (list n r matchChr first : Int32) : Proc Unit := proc do
  pstack.set n first
  if (← tracingMacros.get) > 0 then traceArgument n matchChr
  if (← info r) == endMatchToken then feedBody list r (n + 1) else readArguments list r (n + 1)

end

/-- §401. Prints a macro and its definition, as `\tracingmacros` asks. -/
private def traceMacro (cs list : Pointer) : Proc Unit := proc do
  let level ← inputPtr.get
  let limit ← tracingStackLevels.get
  beginDiagnostic
  if limit <= 0 || level < limit then printLn
  let isTooDeep ← if limit > 0 then printLevel level else pure false
  printCs cs
  if !isTooDeep then tokenShow list
  endDiagnostic false

/-- §389. Reads the arguments of the macro in `curCs` and `curChr`, and makes its body the input. -/
def macroCall : Proc Unit := proc do
  letWatch false
  let savedStatus ← scannerStatus.get
  let savedIndex ← warningIndex.get
  let cs ← curCs.get
  let list ← curChr.get
  warningIndex.set cs
  if (← tracingMacros.get) > 0 then traceMacro cs list
  -- No token is ever at `tempHead` itself, so its place can say where the macro was called.
  if ← marksSources.get then
    notePlace (← tempHead)
    if cs < singleBase then if ← isPlaced then
      lastActive.set (cs - activeBase)
      lastActivePlace.set (← places.get (← tempHead))
  let r ← link list
  let r ← if (← info r) == protectedToken then link r else pure r
  if (← info r) == endMatchToken then feedBody list r 0
  else
    scannerStatus.set matching
    let type ← eqType cs
    longState.set (if type >= outerCallCmd then type - 2 else type)
    readArguments list r 0
  scannerStatus.set savedStatus
  warningIndex.set savedIndex

/-- §380. Reads a token, expanding macros until one is found that cannot be expanded. -/
partial def getXToken : Proc Unit := proc do
  let t ← getSimple
  if t == 0 then
    if ← changeList then return ← getXToken
    getNext
  let cmd ← curCmd.get
  if cmd <= maxCommand then
    if t == 0 then packToken else curTok.set t
  else if cmd < callCmd then
    expand
    getXToken
  else if cmd < endTemplateCmd then
    macroCall
    getXToken
  else
    curCs.set frozenEndv
    curCmd.set endvCmd
    packToken

/-- Like `getXToken`, but stops at a `\protected` macro. -/
partial def getXOrProtected : Proc Unit := proc do
  getToken
  let cmd ← curCmd.get
  if cmd <= maxCommand then return
  if cmd >= callCmd && cmd < endTemplateCmd then
    if ← isProtected (← curChr.get) then return
  expand
  getXOrProtected

/-- §381. Like `getXToken`, but starts from the token that `getNext` has read. -/
partial def xToken : Proc Unit := proc do
  if (← curCmd.get) > maxCommand then
    expand
    getNext
    xToken
  else packToken

end Tex.Engine
