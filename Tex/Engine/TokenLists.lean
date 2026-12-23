import Tex.Engine.Files
import Tex.Engine.Scan

/-!
# Building token lists (§464–§486)

These procedures return the last node of the list they build. Unless they say otherwise, the list is at `tempHead`.
-/

namespace Tex.Engine

/-- §464. Turns the characters of the pool from `b` on into tokens. -/
partial def strToks (b : Int32) : Proc Pointer := proc do
  strRoom 1
  let p ← tempHead
  setLink p null
  let last ← go p b (← poolPtr.get)
  poolPtr.set b
  return last
where
  go (p k stop : Int32) : Proc Pointer := proc do
    if k == stop then return p
    let c ← poolCharacter k
    let q ← storeNewToken p (if c == ' ' then spaceToken else otherToken + c)
    go q (k + (← poolSizeOf c)) stop

/-- Gives the list at `tempHead`, which was in the pool from `b` on, the places of the tokens that it was printed from. -/
private partial def restorePlaces (b : Int32) : Proc Unit := proc do
  let origins ← (← env).stringOrigins.swap {}
  if !origins.isEmpty then go origins 0 (← link (← tempHead)) b.toNatClampNeg
where
  /-- The token at `p` comes from the byte at `k`, and the first `count` of the origins are not after it. -/
  go (origins : Origins) (count : Nat) (p : Pointer) (k : Nat) : Proc Unit := proc do
    if p == null then return
    if origins[count]?.any (·.position <= k) then go origins (count + 1) p k
    else
      places.set p (origins.placeAfter count k)
      let size ← poolSizeOf (tokenChr (← info p))
      go origins count (← link p) (k + size.toNatClampNeg)

/-- §465, §470. Turns what `action` prints into tokens. If `isList`, that is a token list, which keeps its places. -/
@[inline] def printedToks (action : TexM Unit) (isList : Bool := false) : TexM Pointer := do
  let setting ← selector.get
  selector.set newString
  let b ← poolPtr.get
  let keepsPlaces ← if isList then marksSources.get else pure false
  if keepsPlaces then keepsOrigins.set true
  action
  selector.set setting
  let last ← strToks b
  if keepsPlaces then
    keepsOrigins.set false
    restorePlaces b
  return last

/-- §466. Appends copies of the tokens from `r` on to the list that ends at `p`. -/
private partial def copyTokens (p r : Pointer) : Proc Pointer := proc do
  if r == null then return p
  let q ← fastGetAvail
  setLink p q
  setInfo q (← info r)
  copyPlace q r
  copyTokens q (← link r)

/-- §473. Ends a list with the left brace that came after a `#`, if there was one. -/
private def finishToks (p : Pointer) (hashBrace : Int32) : Proc Pointer := proc do
  scannerStatus.set normal
  if hashBrace != 0 then storeNewToken p hashBrace else return p

/-- §473. Starts a list with a reference count at `defRef`. -/
private def startToks (status index : Int32) : Proc Pointer := proc do
  scannerStatus.set status
  warningIndex.set index
  let list ← getAvail
  defRef.set list
  setTokenRefCount list null
  return list

/-- Reads the rest of a list that ends at `p` so far, in which `unbalance` braces are open, without expanding it. -/
private partial def scanBalanced (p unbalance : Int32) : Proc Pointer := proc do
  let floor := (← alignState.get) - unbalance
  let p ← copyGroup outerCallCmd p unbalance
  let unbalance := (← alignState.get) - floor
  if unbalance == 0 then return ← finishToks p 0
  let t ← readToken
  if t >= rightBraceLimit then scanBalanced (← storeNewToken p t) unbalance
  else if t < leftBraceLimit then scanBalanced (← storeNewToken p t) (unbalance + 1)
  else if unbalance > 1 then scanBalanced (← storeNewToken p t) (unbalance - 1)
  else finishToks p 0

/-- Does what `scan` does to read a token list into `defRef`, although another list may be being read, and returns the
result of `scan` and the new list. -/
@[inline] def nestedToks (scan : TexM Pointer) : TexM (Pointer × Pointer) := do
  let status ← scannerStatus.get
  let index ← warningIndex.get
  let outer ← defRef.get
  let last ← scan
  let list ← defRef.get
  scannerStatus.set status
  warningIndex.set index
  defRef.set outer
  return (last, list)

/-- Reads a token list in braces without expanding it, while a token is being expanded. -/
def scanGeneralText : Proc Pointer := proc do
  let (last, list) ← nestedToks do
    let list ← startToks absorbing (← curCs.get)
    scanLeftBrace
    scanBalanced list 1
  let head ← tempHead
  setLink head (← link list)
  freeAvail list
  return if last == list then head else last

/-- Carries out `\unexpanded`, or `\detokenize` if `isText`. -/
private def generalToks (isText : Bool) : Proc Pointer := proc do
  let last ← scanGeneralText
  if !isText then return last
  let head ← tempHead
  let list ← link head
  printedToks (isList := true) do
    tokenShow head
    flushList list

/-- §465. Reads an internal quantity, and turns its value into tokens. An odd operand asks for a token list as it is. -/
def theToks : Proc Pointer := proc do
  let c ← curChr.get
  if odd c then return ← generalToks (c != 1)
  getXToken
  scanSomethingInternal tokVal false
  let value ← curVal.get
  let level ← curValLevel.get
  if level >= identVal then
    let head ← tempHead
    setLink head null
    if level == identVal then storeNewToken head (csTokenFlag + value)
    else copyTokens head (← if value == null then pure null else link value)
  else printedToks do
    if level == intVal then printInt value
    else if level == dimenVal then
      printScaled value
      print "pt"
    else
      printSpec value (if level == glueVal then "pt" else "mu")
      deleteGlueRef value

/-- §467. Carries out `\the`. -/
def insTheToks : Proc Unit := proc do
  discard theToks
  insList (← link (← tempHead))

/-- §470. Carries out a command that turns something into characters, such as `\number`. -/
def convToks : Proc Unit := proc do
  let c ← curChr.get
  if c == numberCode || c == romanNumeralCode then scanInt
  else if c == stringCode || c == meaningCode then
    let status ← scannerStatus.get
    scannerStatus.set normal
    getToken
    scannerStatus.set status
  else if c == fontNameCode then scanFontIdent
  else if c == jobNameCode && (← jobName.get) == 0 then openLogFile
  discard <| printedToks (isList := c == meaningCode) do
    let value ← curVal.get
    if c == numberCode then printInt value
    else if c == romanNumeralCode then printRomanInt value
    else if c == stringCode then
      if (← curCs.get) != 0 then sprintCs (← curCs.get) else printChar (← curChr.get)
    else if c == meaningCode then printMeaning
    else if c == fontNameCode then
      printFontName value
      if (← fontSize.get value) != (← fontDsize.get value) then
        print " at "
        printScaled (← fontSize.get value)
        print "pt"
    else if c == eTeXRevisionCode then print ".6"
    else if ← eTeXMode.get then printFileName (← jobName.get) emptyString emptyString
    else printStr (← jobName.get)
  insList (← link (← tempHead))

/-! ## Definitions and other lists in braces (§473–§479) -/

/-- §479. Makes `curTok` the parameter that a `#` in the body of a macro begins; `t` is the highest one there is. -/
private def lookForParameter (xpand : Bool) (t : Int32) : Proc Unit := proc do
  let s ← curTok.get
  if xpand then getXToken else getToken
  if (← curCmd.get) != macParamCmd then
    let tok ← curTok.get
    if tok <= zeroToken || tok > t then
      printErr "Illegal parameter number in definition of "
      sprintCs (← warningIndex.get)
      help #["You meant to type ## instead of #, right?",
        "Or maybe a } was forgotten somewhere earlier, and things",
        "are all screwed up? I'm going to assume that you meant ##."]
      backError
      curTok.set s
    else curTok.set (outParamToken - '0' + (← curChr.get))

/-- §477, §478. Reads the body of a list that ends at `p` so far, and in which `unbalance` braces are open. If `xpand`, it expands all but
macros that are `\protected`, and what `\the` gives goes straight to the list. -/
private partial def scanBody (isMacro xpand : Bool) (t hashBrace p unbalance : Int32) : Proc Pointer := proc do
  let floor := (← alignState.get) - unbalance
  let p ← copyGroup (if xpand then undefinedCsCmd else outerCallCmd) p unbalance
  let unbalance := (← alignState.get) - floor
  if unbalance == 0 then return ← finishToks p hashBrace
  if xpand then
    getNext
    let cmd ← curCmd.get
    if cmd > maxCommand then
      if ← if cmd >= callCmd && cmd < endTemplateCmd then isProtected (← curChr.get) else pure false then
        curCmd.set relaxCmd
        curChr.set noExpandFlag
      else if cmd != theCmd then
        expand
        return ← scanBody isMacro xpand t hashBrace p unbalance
      else
        let last ← theToks
        let first ← link (← tempHead)
        if first == null then return ← scanBody isMacro xpand t hashBrace p unbalance
        setLink p first
        return ← scanBody isMacro xpand t hashBrace last unbalance
    packToken
  else getToken
  let tok ← curTok.get
  if tok < rightBraceLimit then
    if (← curCmd.get) < rightBraceCmd then
      scanBody isMacro xpand t hashBrace (← storeNewToken p tok) (unbalance + 1)
    else if unbalance == 1 then finishToks p hashBrace
    else scanBody isMacro xpand t hashBrace (← storeNewToken p tok) (unbalance - 1)
  else
    if isMacro && (← curCmd.get) == macParamCmd then lookForParameter xpand t
    scanBody isMacro xpand t hashBrace (← storeNewToken p (← curTok.get)) unbalance

/-- §474–§476. Reads the parameters of a macro and then its body; `t` is the highest parameter so far, as a token. -/
private partial def scanParameters (xpand : Bool) (p t : Int32) : Proc Pointer := proc do
  getToken
  let tok ← curTok.get
  if tok < rightBraceLimit then
    let p ← storeNewToken p endMatchToken
    if (← curCmd.get) != rightBraceCmd then scanBody true xpand t 0 p 1
    else
      printErr "Missing { inserted"
      alignState.incr
      help #["Where was the left brace? You said something like `\\def\\a}',",
        "which I'm going to interpret as `\\def\\a{}'."]
      error
      finishToks p 0
  else if (← curCmd.get) != macParamCmd then scanParameters xpand (← storeNewToken p tok) t
  else
    let s := matchToken + (← curChr.get)
    getToken
    let tok ← curTok.get
    if tok < leftBraceLimit then
      scanBody true xpand t tok (← storeNewToken (← storeNewToken p tok) endMatchToken) 1
    else if t == zeroToken + 9 then
      printErr "You already have nine parameters"
      help #["I'm going to ignore the # sign you just used,", "as well as the token that followed it."]
      error
      scanParameters xpand p t
    else
      if tok != t + 1 then
        printErr "Parameters must be numbered consecutively"
        help #["I've inserted the digit you should have used after the #.", "Type `1' to delete what you did use."]
        backError
      scanParameters xpand (← storeNewToken p s) (t + 1)

/-- §473. Reads a token list, which is a definition if `isMacro` and is expanded if `xpand`, into `defRef`. -/
def scanToks (isMacro xpand : Bool) : Proc Pointer := proc do
  let list ← startToks (if isMacro then defining else absorbing) (← curCs.get)
  if isMacro then scanParameters xpand list zeroToken
  else
    scanLeftBrace
    if xpand then scanBody false true zeroToken 0 list 1 else scanBalanced list 1

/-- Reads a token list in braces and expands it, while a token is being expanded. The list has a reference count. -/
def scanExpandedText : Proc Pointer := proc do return (← nestedToks (scanToks false true)).2

/-! ## Lines for `\read` (§482–§486) -/

/-- §484. Reads a line from the terminal, asking for the macro `r` unless `quiet`. -/
private def readTerminalLine (r : Pointer) (quiet : Bool) : Proc Unit := proc do
  if (← interaction.get) <= nonstopMode then fatalError "*** (cannot \\read from terminal in nonstop modes)"
  if quiet then promptInput ""
  else
    printLn
    sprintCs r
    promptInput "="

/-- §485, §486. Reads a line from stream `m`, and closes the stream at the end of its file. -/
private def readStreamLine (m : Int32) : Proc Unit := proc do
  let files := (← env).readFile
  if ← inputLn files m.toNatClampNeg then readOpen.set m normal
  else
    closeIn files m
    readOpen.set m closed
    if (← alignState.get) != 1000000 then
      runaway
      printErr "File ended within "
      printEsc "read"
      help #["This \\read has unbalanced braces."]
      alignState.set 1000000
      limit.set 0
      error

/-- Appends the rest of the current line to the list that ends at `p`, without a look at category codes. -/
private partial def lineToks (p : Pointer) : Proc Pointer := proc do
  let k ← loc.get
  if k > (← limit.get) then return p
  loc.set (k + 1)
  let c ← buffer.get k
  lineToks (← storeNewToken p (if c == ' ' then spaceToken else otherToken + c))

/-- §483. Appends the tokens of lines from stream `m` to the list that ends at `p` until their braces balance. If
`asText`, a line is taken as it is. -/
private partial def readLines (m : Int32) (r p : Pointer) (asText quiet : Bool) : Proc Pointer := proc do
  beginFileReading
  name.set (m + 1)
  let isTerminal := (← readOpen.get m) == closed
  if isTerminal then readTerminalLine r quiet else readStreamLine m
  limit.set (← last.get)
  startLine
  state.set newLine
  let p ← if asText then lineToks p else readTokens p
  endFileReading
  if (← alignState.get) == 1000000 then return p
  readLines m r p asText (quiet || isTerminal)
where
  readTokens (p : Pointer) : Proc Pointer := proc do
    getToken
    let t ← curTok.get
    if t == 0 then return p
    if (← alignState.get) < 1000000 then
      skipRest
      alignState.set 1000000
      return p
    readTokens (← storeNewToken p t)
  skipRest : Proc Unit := proc do
    getToken
    if (← curTok.get) != 0 then skipRest

/-- §482. Reads lines from stream `n`, or one line as text for `\readline`, and leaves a definition for the macro `r` in
`curVal`. -/
def readToks (n : Int32) (r : Pointer) (asText : Bool) : Proc Unit := proc do
  let list ← startToks defining r
  let p ← storeNewToken list endMatchToken
  let savedAlign ← alignState.get
  alignState.set 1000000
  discard (readLines (if n < 0 || n > 15 then 16 else n) r p asText (n < 0))
  curVal.set (← defRef.get)
  scannerStatus.set normal
  alignState.set savedAlign

end Tex.Engine
