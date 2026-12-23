import Tex.Engine.Equivalents

/-!
# Getting the next token (§332–§365)

`tex.web` jumps between the labels `restart`, `switch`, `reswitch` and `start_cs` of one procedure. Each label is a
procedure here: `getNext`, `fromLine`, `digest` and `controlSequence`.
-/

namespace Tex.Engine

/-- §338, §339. Reports what ran away, and inserts tokens that should end it. -/
private def reportRunaway : Proc Unit := proc do
  let status ← scannerStatus.get
  runaway
  if (← curCs.get) == 0 then printErr "File ended"
  else
    curCs.set 0
    printErr "Forbidden control sequence found"
  print " while scanning "
  let p ← getAvail
  if status == matching then
    print "use"
    setInfo p (← parToken.get)
    longState.set outerCallCmd
    insList p
  else
    print (if status == defining then "definition" else if status == aligning then "preamble" else "text")
    setInfo p (rightBraceToken + '}')
    if status == aligning then
      let q ← getAvail
      setLink q p
      setInfo q (csTokenFlag + frozenCr)
      alignState.set (-1000000)
      insList q
    else insList p
  print " of "
  sprintCs (← warningIndex.get)
  help #["I suspect you have forgotten a `}', causing me",
    "to read past where you wanted me to stop.",
    "I'll try to recover; but if the error is serious,",
    "you'd better type `E' or `X' now and fix your file."]
  error

/-- §336. Recovers if a file or an outer control sequence ends something that must not be interrupted by one. TeX Live gives up if that is the
end of a `\write`. -/
def checkOuterValidity : Proc Unit := proc do
  if (← curCs.get) == endWrite && (← mode.get) == 0 then if ← config (·.isTexLive) then fatalError "Unbalanced write command"
  let status ← scannerStatus.get
  if status != normal then
    deletionsAllowed.set false
    let cs ← curCs.get
    if cs != 0 then
      if (← state.get) == tokenList || (← name.get) < 1 || (← name.get) > 17 then
        let p ← getAvail
        setInfo p (csTokenFlag + cs)
        backList p
      curCmd.set spacerCmd
      curChr.set ' '
    if status > skipping then reportRunaway
    else
      printErr "Incomplete "
      printCmdChr ifTestCmd (← curIf.get)
      print "; all text was ignored after line "
      printInt (← skipLine.get)
      help #[if cs != 0 then "A forbidden control sequence occurred in skipped text."
          else "The file ended while I was skipping conditional text.",
        "This kind of error happens when you say `\\if...' and forget",
        "the matching `\\fi'. I've inserted a `\\fi'; this might work."]
      curCs.set 0
      curTok.set (csTokenFlag + frozenFi)
      insError
    deletionsAllowed.set true

/-- §360 -/
def endLineCharInactive : Proc Bool := proc do
  let c ← endLineChar.get
  return c < 0 || c > 255

/-- §363. Sets `limit` to the end of the line just read, and lets the user replace it if `\pausing` is positive. -/
def firmUpTheLine : Proc Unit := proc do
  let stop ← last.get
  limit.set stop
  if (← pausing.get) > 0 && (← interaction.get) > nonstopMode then
    let start ← start.get
    printLn
    for k in upTo start (stop - 1) do printCharacter (← buffer.get k)
    first.set stop
    promptInput "=>"
    let last ← last.get
    if last > stop then
      for k in upTo stop (last - 1) do buffer.set (k + start - stop) (← buffer.get k)
      limit.set (start + last - stop)

/-- §360, §362. Ends the line with `\endlinechar` and gets ready to read it. -/
def startLine : Proc Unit := proc do
  if ← endLineCharInactive then limit.decr else buffer.set (← limit.get) (← endLineChar.get)
  first.set ((← limit.get) + 1)
  loc.set (← start.get)

/-- §352. The number that `count` hexadecimal digits at `k` in the current line stand for, or -1 if there are not so many. -/
private partial def hexNumber (k count : Int32) (number : Int32 := 0) : Proc Int32 := proc do
  if count == 0 then return number
  if k > (← limit.get) then return -1
  let c ← buffer.get k
  if c >= '0' && c <= '9' then hexNumber (k + 1) (count - 1) (16 * number + c - '0')
  else if c >= 'a' && c <= 'f' then hexNumber (k + 1) (count - 1) (16 * number + c - 'a' + 10)
  else return -1

/-- §352, §355. If `chr`, just before `k`, begins an expanded code like `^^M` or `^^0d`, returns what it stands for and how many
characters of it come after `chr`. XeTeX has as many digits there as signs before them, up to `^^^^^^01d400`. -/
private partial def expandedCode? (k chr : Int32) : TexM (Option (Int32 × Int32)) := do
  let limit ← limit.get
  if k >= limit || (← buffer.get k) != chr then return none
  let count ← if ← isXeTeX.get then countSigns limit 2 else pure 2
  let number ← hexNumber (k + count - 1) count
  if number > 0x10FFFF then return none
  if number >= 0 then return some (number, 2 * count - 1)
  let c ← buffer.get (k + 1)
  if c >= 128 then return none
  return some (if c < 64 then c + 64 else c - 64, 2)
where
  countSigns (limit count : Int32) : Proc Int32 := proc do
    if count < 6 && k + 2 * count - 2 <= limit && (← buffer.get (k + count - 1)) == chr then countSigns limit (count + 1)
    else return count

/-- §355. If `chr`, just before `k`, begins an expanded code, replaces it in `buffer` by its value. -/
private def reduceExpandedCode (k chr : Int32) : Proc Bool := proc do
  let some (code, d) ← expandedCode? k chr | return false
  let limit_ ← limit.get
  buffer.set (k - 1) code
  limit.set (limit_ - d)
  first.modify (· - d)
  for j in upTo k (limit_ - d) do buffer.set j (← buffer.get (j + d))
  return true

/-- §356. The position just after the first character from `k` on that is not a letter, or after the line. -/
private partial def pastLetters (k limit : Int32) : Proc Int32 := proc do
  if (← catCode (← buffer.get k)) != letterCmd || k >= limit then return k + 1
  pastLetters (k + 1) limit

/-!
## Simple tokens

Most tokens come from a token list, and getting them takes no more than looking up what they mean. A few procedures get
most of these tokens without a call of `getNext`. The tokens that are not simple are braces, `&`, `#`, parameters, ends of the
entries of alignments, outer macros, and what `\noexpand` has protected.
-/

/-- Whether the token `t`, which is a character, is simple. -/
@[inline] def isSimpleCharacter (t : Int32) : Bool := t >= mathShiftToken && (t < tabToken || t >= macParamToken + charLimit)
/-- Whether a control sequence that stands for the command `cmd` is simple. -/
@[inline] def isSimpleCommand (cmd : Int32) : Bool := (cmd < tabMarkCmd || cmd > macParamCmd) && cmd < outerCallCmd

/-- §357. Does the same as `getNext` if the next token is a simple one of a token list, and returns the token. Otherwise it
does nothing and returns 0. -/
@[inline] def getSimple : TexM Int32 := do
  let p ← if (← state.get) == tokenList then loc.get else pure null
  let t ← if p == null then pure 0 else info p
  if t < csTokenFlag then
    if !isSimpleCharacter t then return 0
    curCs.set 0
    curCmd.set (tokenCmd t)
    curChr.set (tokenChr t)
  else
    let cs := t - csTokenFlag
    let cmd ← eqType cs
    if !isSimpleCommand cmd then return 0
    curCs.set cs
    curCmd.set cmd
    curChr.set (← equiv cs)
  loc.set (← link p)
  lastToken.set p
  return t

/-- Goes on to the list that the next token comes from, if the input is at the end of a token list or at a parameter in the body of a
macro. Returns whether it was. The end of an output routine is left to `getNext`. -/
@[inline] def changeList {ρ : Type} [CellValue ρ] : Body ρ Bool := do
  if (← state.get) != tokenList then return false
  let p ← loc.get
  if p == null then
    if (← index.get) == outputText then return false
    endTokenList
    return true
  let t ← info p
  if t < outParamToken || t >= macParamToken then return false
  loc.set (← link p)
  lastToken.set p
  let argument ← paramStack.get ((← limit.get) + tokenChr t - 1)
  pushList argument parameter argument
  return true

/-- Gives the next token the place that the byte at `column` had when the job wrote the current line to a file. -/
private def recallPlace (column : Int32) : Proc Unit := proc do
  let env ← env
  let stream ← name.get
  let files ← if stream > 17 then env.inputFile.get else env.readFile.get
  let file := files[(← if stream > 17 then index.get else pure (stream - 1)).toNatClampNeg]!
  places.set null (file.origins.placeAt (file.start + column.toNatClampNeg))

/-- Notes that the next token starts at position `p` of the current line. -/
private def startToken (p : Int32) : Proc Unit := proc do
  let source ← curSource.get
  lastToken.set null
  if source == 0 then places.set null 0
  else
    let column ← if ← isXeTeX.get then columns.get p else pure (p - (← start.get))
    if source == ownSource then recallPlace column else places.set null (source + column)

/-- The primitive that has the name of the control sequence `cs`. -/
def primitiveNamed? (cs : Pointer) : TexM (Option Primitive) := do
  if cs < singleBase || cs == nullCs || cs >= undefinedControlSequence then return none
  let bytes ← if cs >= nullCs then stringBytes (← text cs) else characterBytes (cs - singleBase)
  let some name := String.fromUTF8? bytes | return none
  return (← allPrimitives)[name]?

mutual

/-- §341. Reads the next token into `curCmd` and `curChr`, and into `curCs` if it is a control sequence. -/
partial def getNext : Proc Unit := proc do
  curCs.set 0
  if (← state.get) == tokenList then fromTokenList else fromLine

/-- §357. Reads the next token of a token list. The last brace of an output routine ends it before the next token is
read, so TeX Live gives up at the end of one. -/
partial def fromTokenList : Proc Unit := proc do
  let p ← loc.get
  if p == null then
    if (← index.get) == outputText then if ← config (·.isTexLive) then fatalError "Unbalanced output routine"
    endTokenList
    getNext
  else
    let t ← info p
    loc.set (← link p)
    lastToken.set p
    if t >= csTokenFlag then
      if (← eqType (t - csTokenFlag)) == dontExpandCmd then
        if t == csTokenFlag + frozenPrimitive then takePrimitive else suppressExpansion
      else takeMeaning (t - csTokenFlag)
    else
      let cmd := tokenCmd t
      let chr := tokenChr t
      curCmd.set cmd
      curChr.set chr
      if cmd == leftBraceCmd then alignState.incr
      else if cmd == rightBraceCmd then alignState.decr
      else if cmd == outParamCmd then
        beginTokenList (← paramStack.get ((← limit.get) + chr - 1)) parameter
        getNext
      else if cmd == tabMarkCmd then endOfEntry

/-- §358. Reads a control sequence that `\noexpand` protected. -/
partial def suppressExpansion : Proc Unit := proc do
  let p ← loc.get
  let cs := (← info p) - csTokenFlag
  loc.set null
  lastToken.set p
  curCs.set cs
  let cmd ← eqType cs
  if cmd > maxCommand then
    curCmd.set relaxCmd
    curChr.set noExpandFlag
  else
    curCmd.set cmd
    curChr.set (← equiv cs)
    endOfEntry

/-- Reads a control sequence that follows `\pdfprimitive`, as the primitive with that name. -/
partial def takePrimitive : Proc Unit := proc do
  let cs := (← info (← loc.get)) - csTokenFlag
  loc.set null
  curCs.set cs
  let some primitive ← primitiveNamed? cs | getNext
  curCmd.set primitive.cmd
  curChr.set primitive.chr
  endOfEntry

/-- §353, §354. Reads the control sequence at `cs`. -/
partial def takeMeaning (cs : Pointer) : Proc Unit := proc do
  curCs.set cs
  let cmd ← eqType cs
  curCmd.set cmd
  curChr.set (← equiv cs)
  if cmd >= outerCallCmd then checkOuterValidity
  if cmd <= carRetCmd then endOfEntry

/-- §342, §789. If the token ends an entry of an alignment, reads the rest of the entry's template first. -/
partial def endOfEntry : Proc Unit := proc do
  let cmd ← curCmd.get
  if cmd >= tabMarkCmd && cmd <= carRetCmd && (← alignState.get) == 0 then
    let p ← curAlign.get
    if (← scannerStatus.get) == aligning || p == null then
      fatalError "(interwoven alignment preambles are not allowed)"
    let command ← extraInfo p
    curCmd.set command
    setExtraInfo p (← curChr.get)
    beginTokenList (← if command == omitCmd then omitTemplate else vPart p) vTemplate
    alignState.set 1000000
    getNext

/-- §343. Reads the next token of a line, and goes on to the next line if there is none. -/
partial def fromLine : Proc Unit := proc do
  let p ← loc.get
  if p <= (← limit.get) then
    loc.set (p + 1)
    if ← marksSources.get then startToken p
    digest (← buffer.get p)
  else
    state.set newLine
    if (← name.get) > 17 then nextFileLine else nextTerminalLine

/-- §344–§351. Decides what a character means where it stands. -/
partial def digest (chr : Int32) : Proc Unit := proc do
  let cmd ← catCode chr
  curCmd.set cmd
  curChr.set chr
  if cmd == letterCmd || cmd == otherCharCmd then state.set midLine
  else if cmd == escapeCmd then controlSequence
  else if cmd == spacerCmd then
    if (← state.get) == midLine then
      state.set skipBlanks
      curChr.set ' '
    else fromLine
  else if cmd == leftBraceCmd then
    state.set midLine
    alignState.incr
  else if cmd == rightBraceCmd then
    state.set midLine
    alignState.decr
  else if cmd == carRetCmd then
    loc.set ((← limit.get) + 1)
    let state ← state.get
    if state == midLine then
      curCmd.set spacerCmd
      curChr.set ' '
    else if state == newLine then takeMeaning (← parLoc.get)
    else fromLine
  else if cmd == supMarkCmd then superscript chr
  else if cmd == activeCharCmd then
    state.set midLine
    takeMeaning (activeBase + chr)
  else if cmd == commentCmd then
    loc.set ((← limit.get) + 1)
    fromLine
  else if cmd == ignoreCmd then fromLine
  else if cmd == invalidCharCmd then
    printErr "Text line contains an invalid character"
    help #["A funny symbol that I can't read has just been input.", "Continue, and I'll forget that it ever happened."]
    deletionsAllowed.set false
    error
    deletionsAllowed.set true
    getNext
  else
    state.set midLine
    endOfEntry

/-- §352. Reads a superscript character, or the character that `^^` notation stands for. -/
partial def superscript (chr : Int32) : Proc Unit := proc do
  let p ← loc.get
  if let some (code, size) ← expandedCode? p chr then
    loc.set (p + size)
    digest code
  else state.set midLine

/-- §354. Reads the control sequence whose escape character has just been read. -/
partial def controlSequence : Proc Unit := proc do
  let start ← loc.get
  let limit ← limit.get
  if start > limit then takeMeaning nullCs
  else
    let cat ← catCode (← buffer.get start)
    state.set (if cat == letterCmd || cat == spacerCmd then skipBlanks else midLine)
    let k ← if cat == letterCmd && start < limit then pastLetters (start + 1) limit else pure (start + 1)
    let chr ← buffer.get (k - 1)
    let cat ← catCode chr
    if ← if cat == supMarkCmd then reduceExpandedCode k chr else pure false then controlSequence
    else
      let stop := if cat == letterCmd then k else k - 1
      if stop > start + 1 then
        loc.set stop
        takeMeaning (← idLookup start (stop - start))
      else
        loc.set (start + 1)
        takeMeaning (singleBase + (← buffer.get start))

/-- §362. Reads the next line of a file, or returns to the level before if there is none. -/
partial def nextFileLine : Proc Unit := proc do
  line.incr
  first.set (← start.get)
  let level ← index.get
  if ← forceEof.get then endOfFile
  else if ← if (← name.get) <= 19 then pseudoInput else inputLn (← env).inputFile level.toNatClampNeg then
    firmUpTheLine
    startLine
    fromLine
  else if (← everyEof.get) != null && (← eofSeen.get level) == 0 then
    limit.set ((← first.get) - 1)
    eofSeen.set level 1
    beginTokenList (← everyEof.get) everyEofText
    getNext
  else endOfFile

/-- §362. Leaves a file and goes on with what comes after it. -/
partial def endOfFile : Proc Unit := proc do
  if (← tracingNesting.get) > 0 then
    let level ← inOpen.get
    if (← grpStack.get level) != (← curBoundary.get) || (← ifStack.get level) != (← condPtr.get) then fileWarning
  if (← name.get) >= 19 then
    printChar ')'
    openParens.decr
    updateTerminal
  forceEof.set false
  endFileReading
  checkOuterValidity
  getNext

/-- §360. Goes on after a line that did not come from a file. -/
partial def nextTerminalLine : Proc Unit := proc do
  if (← name.get) != 0 then
    curCmd.set 0
    curChr.set 0
  else if (← inputPtr.get) > 0 then
    endFileReading
    getNext
  else
    if (← selector.get) < logOnly then openLogFile
    if (← interaction.get) > nonstopMode then
      if ← endLineCharInactive then limit.incr
      if (← limit.get) == (← start.get) then printNl "(Please type a command or say `\\end')"
      printLn
      first.set (← start.get)
      promptInput "*"
      limit.set (← last.get)
      startLine
      fromLine
    else fatalError "*** (job aborted, no legal \\end found)"

end

/-- §365. Packs the token that `getNext` read into `curTok`. -/
def packToken : Proc Unit := proc do
  let cs ← curCs.get
  if cs == 0 then curTok.set (charLimit * (← curCmd.get) + (← curChr.get)) else curTok.set (csTokenFlag + cs)

/-- §365. Reads the next token and packs it into `curTok`; unlike `getNext`, it can make new control sequences. -/
partial def nextToken : Proc Unit := proc do
  if ← changeList then
    let t ← getSimple
    if t != 0 then curTok.set t else nextToken
  else
    noNewControlSequence.set false
    getNext
    noNewControlSequence.set true
    packToken

set_option compiler.ignoreBorrowAnnotation true in
/-- §365 -/
@[export leantex_get_token] def getTokenImpl : Proc Unit := nextToken

/-- §365. Reads the next token without expanding it, and returns it. -/
@[inline] def readToken {ρ : Type} [CellValue ρ] : Body ρ Int32 := do
  let t ← getSimple
  if t != 0 then
    curTok.set t
    return t
  nextToken
  curTok.get

end Tex.Engine
