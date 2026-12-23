import Tex.Engine.TokenLists
import Tex.XeTeX.Words

/-!
# Conditional processing (§487–§510)

The conditionals that are being read form a stack: the innermost one is `curIf`, `ifLimit` and `ifLine`, and the others
are nodes that `condPtr` leads to.
-/

namespace Tex.Engine

/-- Passes over the simple tokens and the braces that come next in a token list, up to one that matters in skipped text. -/
private partial def skipSimple : Proc Unit := proc do
  if (← state.get) == tokenList then skipFrom (← loc.get) (← alignState.get)
where
  skipFrom (p align : Int32) : Proc Unit := proc do
    let t ← if p == null then pure 0 else info p
    if t >= leftBraceToken && t < rightBraceLimit then
      return ← skipFrom (← link p) (if t < leftBraceLimit then align + 1 else align - 1)
    let isSkipped ←
      if t < csTokenFlag then pure (isSimpleCharacter t)
      else do
        let cmd ← eqType (t - csTokenFlag)
        pure (isSimpleCommand cmd && cmd != ifTestCmd && cmd != fiOrElseCmd)
    if isSkipped then skipFrom (← link p) align
    else
      loc.set p
      alignState.set align

/-- §494. Skips to the next `\or`, `\else` or `\fi` that does not belong to a conditional in the skipped text. -/
partial def passText : Proc Unit := proc do
  let status ← scannerStatus.get
  scannerStatus.set skipping
  skipLine.set (← line.get)
  go 0
  scannerStatus.set status
  if (← tracingIfs.get) > 0 then showCurCmdChr
where
  /-- `l` is how many conditionals the skipped text has left open. -/
  go (l : Int32) : Proc Unit := proc do
    skipSimple
    getNext
    let cmd ← curCmd.get
    if cmd == ifTestCmd then go (l + 1)
    else if cmd != fiOrElseCmd then go l
    else if l != 0 then go (if (← curChr.get) == fiCode then l - 1 else l)

/-- §495 -/
private def pushCondition : Proc Unit := proc do
  let p ← getNode ifNodeSize
  setLink p (← condPtr.get)
  setKind p (← ifLimit.get) (← curIf.get)
  setIfLineField p (← ifLine.get)
  condPtr.set p
  curIf.set (← curChr.get)
  ifLimit.set ifCode
  ifLine.set (← line.get)

/-- §496 -/
private def popCondition : Proc Unit := proc do
  let p ← condPtr.get
  if (← ifStack.get (← inOpen.get)) == p then ifWarning
  ifLine.set (← ifLineField p)
  curIf.set (← subtype p)
  ifLimit.set (← type p)
  condPtr.set (← link p)
  freeNode p ifNodeSize

/-- §497. Sets `ifLimit` for the conditional that was innermost when `condPtr` was `p`. -/
private partial def changeIfLimit (l : Int32) (p : Pointer) : Proc Unit := proc do
  let innermost ← condPtr.get
  if p == innermost then ifLimit.set l else search innermost
where
  search (q : Pointer) : Proc Unit := proc do
    if q == null then confusion "if"
    let next ← link q
    if next == p then setType q l else search next

/-- §506. Reads an expanded token, and turns it into `\relax` if it is not a character. -/
private def getCharacter : Proc Unit := proc do
  getXToken
  if (← curCmd.get) == relaxCmd && (← curChr.get) == noExpandFlag then
    curCmd.set activeCharCmd
    curChr.set ((← curTok.get) - csTokenFlag - activeBase)
  if (← curCmd.get) > activeCharCmd || (← curChr.get) >= tooBigChar then
    curCmd.set relaxCmd
    curChr.set tooBigChar

/-- §506. Tests whether two characters agree in code or in category. -/
private def testCharacters (byCategory : Bool) : Proc Bool := proc do
  getCharacter
  let m ← curCmd.get
  let n ← curChr.get
  getCharacter
  if byCategory then return m == (← curCmd.get) else return n == (← curChr.get)

/-- §503. Tests a relation between two integers or two dimensions, or between their absolute values. -/
private def testRelation (thisIf : Int32) : Proc Bool := proc do
  let n ← scanOperand thisIf
  getNonBlank
  let t ← curTok.get
  let r ← if t >= otherToken + '<' && t <= otherToken + '>' then pure (t - otherToken) else do
    printErr "Missing = inserted for "
    printCmdChr ifTestCmd thisIf
    help #["I was expecting to see `<', `=', or `>'. Didn't."]
    backError
    pure '='.code
  let value ← scanOperand thisIf
  return if r == '<' then n < value else if r == '=' then n == value else n > value
where
  scanOperand (thisIf : Int32) : Proc Int32 := proc do
    if thisIf == ifIntCode || thisIf == ifPdfAbsNumCode then scanInt else scanNormalDimen
    let value ← curVal.get
    return if thisIf >= ifPdfAbsNumCode then abs value else value

/-- §505. Tests what kind of box a register holds. -/
private def testBox (thisIf : Int32) : Proc Bool := proc do
  scanRegisterNum
  let p ← fetchBox (← curVal.get)
  if thisIf == ifVoidCode then return p == null
  if p == null then return false
  return (← type p) == if thisIf == ifHboxCode then hlistNode else vlistNode

/-- §508. Whether two lists of tokens are the same. -/
private partial def sameTokens (p q : Pointer) : Proc Bool := proc do
  if p == null || q == null then return p == q
  if (← info p) != (← info q) then return false
  sameTokens (← link p) (← link q)

/-- §507. Tests whether two tokens have the same meaning. -/
private def testTokens : Proc Bool := proc do
  let status ← scannerStatus.get
  scannerStatus.set normal
  getNext
  let n ← curCs.get
  let p ← curCmd.get
  let q ← curChr.get
  getNext
  let chr ← curChr.get
  let isSame ←
    if (← curCmd.get) != p then pure false
    else if p < callCmd then pure (chr == q)
    else
      let text ← link chr
      let otherText ← link (← equiv n)
      if text == otherText then pure true else sameTokens text otherText
  scannerStatus.set status
  return isSame

/-- §374. Copies the characters of the list `p` into `buffer` from `j` on, and returns where they end. -/
private partial def bufferTokens (p : Pointer) (j : Int32) : Proc Int32 := proc do
  if p == null then return j
  if j >= (← maxBufStack.get) then
    maxBufStack.set (j + 1)
    if j + 1 == (← config (·.bufSize)) then overflow "buffer size" (← config (·.bufSize))
  buffer.set j (tokenChr (← info p))
  bufferTokens (← link p) (j + 1)

/-- §372. Reads up to `\endcsname`, and returns a node before the list of the characters. -/
partial def scanName : Proc Pointer := proc do
  let list ← getAvail
  let wasInCsName ← isInCsName.get
  isInCsName.set true
  characters list
  if (← curCmd.get) != endCsNameCmd then
    printErr "Missing "
    printEsc "endcsname"
    print " inserted"
    help #["The control sequence marked <to be read again> should", "not appear between \\csname and \\endcsname."]
    backError
  isInCsName.set wasInCsName
  return list
where
  characters (p : Pointer) : Proc Unit := proc do
    let p ← copySimple 0 0 p
    getXToken
    if (← curCs.get) == 0 then characters (← storeNewToken p (← curTok.get))

/-- §374. Frees the list from `scanName`, and returns the control sequence with that name. Unless `isNew`, it does not enter
the hash table. -/
def takeName (list : Pointer) (isNew : Bool) : Proc Pointer := proc do
  let start ← first.get
  let stop ← bufferTokens (← link list) start
  flushList list
  if stop == start then return nullCs
  if stop == start + 1 then return singleBase + (← buffer.get start)
  noNewControlSequence.set !isNew
  let cs ← idLookup start (stop - start)
  noNewControlSequence.set true
  return cs

/-- Reads a token without expanding it. It can be an outer macro. -/
def getAnyToken (get : TexM Unit) : Proc Unit := proc do
  let status ← scannerStatus.get
  scannerStatus.set normal
  get
  scannerStatus.set status

/-- Tests whether a character is one that a font has. -/
private def testFontChar : Proc Bool := proc do
  scanFontIdent
  let f ← curVal.get
  scanUsvNum
  let c ← curVal.get
  if ← isOpenType f then return (← glyphOf f c) != 0
  if c < (← fontBc.get f) || c > (← fontEc.get f) then return false
  return charExists (← charInfo f c)

/-- Tests whether a control sequence means the primitive that has its name. -/
private def testPrimitive : Proc Bool := proc do
  getAnyToken getNext
  let some primitive ← primitiveNamed? (← curCs.get) | return false
  return (← curCmd.get) == primitive.cmd && (← curChr.get) == primitive.chr

/-- §501. Finds out whether a condition is true. -/
private def testCondition (thisIf : Int32) : Proc Bool := proc do
  if thisIf == ifCharCode || thisIf == ifCatCode then testCharacters (thisIf == ifCatCode)
  else if thisIf == ifIntCode || thisIf == ifDimCode then testRelation thisIf
  else if thisIf == ifxCode then testTokens
  else if thisIf == ifOddCode then
    scanInt
    return odd (← curVal.get)
  else if thisIf == ifVmodeCode then return abs (← mode.get) == vmode
  else if thisIf == ifHmodeCode then return abs (← mode.get) == hmode
  else if thisIf == ifMmodeCode then return abs (← mode.get) == mmode
  else if thisIf == ifInnerCode then return (← mode.get) < 0
  else if thisIf == ifEofCode then
    scanFourBitInt
    return (← readOpen.get (← curVal.get)) == closed
  else if thisIf == ifTrueCode then return true
  else if thisIf == ifFalseCode then return false
  else if thisIf == ifDefCode then
    getAnyToken getNext
    return (← curCmd.get) != undefinedCsCmd
  else if thisIf == ifCsCode then return (← eqType (← takeName (← scanName) false)) != undefinedCsCmd
  else if thisIf == ifFontCharCode then testFontChar
  else if thisIf == ifInCsNameCode then isInCsName.get
  else if thisIf == ifPdfPrimitiveCode then testPrimitive
  else if thisIf == ifPdfAbsNumCode || thisIf == ifPdfAbsDimCode then testRelation thisIf
  else testBox thisIf

/-- §498. Goes on after the `\else` or `\fi` of the innermost conditional. -/
private def afterSkipping : Proc Unit := proc do
  if (← curChr.get) == fiCode then popCondition else ifLimit.set fiCode

/-- §500. Skips to the `\else` or `\fi` of the conditional that `saved` stands for. -/
private partial def skipToElse (saved : Pointer) : Proc Unit := proc do
  passText
  if (← condPtr.get) == saved then
    if (← curChr.get) != orCode then afterSkipping
    else
      printErr "Extra "
      printEsc "or"
      help #["I'm ignoring this; it doesn't match any \\if."]
      error
      skipToElse saved
  else
    if (← curChr.get) == fiCode then popCondition
    skipToElse saved

/-- §509. Skips to the case that `\ifcase` selects. -/
private partial def selectCase (saved : Pointer) : Proc Unit := proc do
  scanInt
  let n ← curVal.get
  if (← tracingCommands.get) > 1 then
    beginDiagnostic
    print "{case "
    printInt n
    printChar '}'
    endDiagnostic false
  skipCases n
where
  skipCases (n : Int32) : Proc Unit := proc do
    if n == 0 then return ← changeIfLimit orCode saved
    passText
    if (← condPtr.get) == saved then
      if (← curChr.get) == orCode then skipCases (n - 1) else afterSkipping
    else
      if (← curChr.get) == fiCode then popCondition
      skipCases n

/-- §498, §510. Traces a conditional command, unless every command is traced. -/
private def traceIf : Proc Unit := proc do
  if (← tracingIfs.get) > 0 && (← tracingCommands.get) <= 1 then showCurCmdChr

/-- §498. Carries out a conditional. -/
def conditional : Proc Unit := proc do
  traceIf
  pushCondition
  let saved ← condPtr.get
  let code ← curChr.get
  let thisIf := code % unlessCode
  if thisIf == ifCaseCode then selectCase saved
  else
    let isTrue := (← testCondition thisIf) != (code >= unlessCode)
    if (← tracingCommands.get) > 1 then
      beginDiagnostic
      print (if isTrue then "{true}" else "{false}")
      endDiagnostic false
    if isTrue then changeIfLimit elseCode saved else skipToElse saved

/-- §510. Ends the text of a conditional that was selected, and skips to the `\fi`. -/
partial def fiOrElse : Proc Unit := proc do
  traceIf
  let limit ← ifLimit.get
  if (← curChr.get) <= limit then
    skipToFi
    popCondition
  else if limit == ifCode then insertRelax
  else
    printErr "Extra "
    printCmdChr fiOrElseCmd (← curChr.get)
    help #["I'm ignoring this; it doesn't match any \\if."]
    error
where
  skipToFi : Proc Unit := proc do
    if (← curChr.get) != fiCode then
      passText
      skipToFi

end Tex.Engine
