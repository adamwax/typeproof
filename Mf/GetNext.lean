import Mf.InputStack

/-!
# Getting the next token (§658–§682)

`mf.web` jumps between the labels `restart`, `switch`, `found` and so on of one procedure. Here, each of them is a procedure.
-/

namespace Mf

open Tex

/-- §663, §664. Reports what ran away, and inserts a token that should end it. -/
private def reportRunaway : Proc Unit := proc do
  let status ← scannerStatus.get
  let info ← warningInfo.get
  runaway
  printErr (if (← curSym.get) == 0 then "File ended" else "Forbidden token found")
  print " while scanning "
  let mut suspicion := "I suspect you have forgotten an `enddef',"
  if status == flushing then
    print "to the end of the statement"
    suspicion := "A previous error seems to have propagated,"
    curSym.set (← frozenSemicolon)
  else if status == absorbing then
    print "a text argument"
    suspicion := "It seems that a right delimiter was left out,"
    if info == 0 then curSym.set (← frozenEndGroup)
    else
      let delimiter ← frozenRightDelimiter
      curSym.set delimiter
      setEquiv delimiter info
  else if status == loopDefining then
    print "the text of a "
    slowPrint (← text info)
    print " loop"
    suspicion := "I suspect you have forgotten an `endfor',"
    curSym.set (← frozenEndFor)
  else
    print "the definition of "
    if status == opDefining then slowPrint (← text info) else printVariableName info
    curSym.set (← frozenEndDef)
  help #[suspicion, "causing me to read past where you wanted me to stop.",
    "I'll try to recover; but if the error is serious,", "you'd better type `E' or `X' now and fix your file."]
  insError

/-- §661. Whether an outer token or the end of a file may come here. If not, this reports an error and recovers. -/
def checkOuterValidity : Proc Bool := proc do
  let status ← scannerStatus.get
  if status == normal then return true
  deletionsAllowed.set false
  let x ← curSym.get
  if x != 0 then
    let p ← getAvail
    setInfo p x
    backList p
  if status > skipping then reportRunaway
  else
    printErr "Incomplete if; all text was ignored after line "
    printInt (← warningInfo.get)
    help #[if x == 0 then "The file ended while I was skipping conditional text."
        else "A forbidden `outer' token occurred in skipped text.",
      "This kind of error happens when you say `if...' and forget",
      "the matching `fi'. I've inserted a `fi'; this might work."]
    curSym.set (← frozenFi)
    insError
  deletionsAllowed.set true
  return false

/-- Reports an error in a line, during which the user may not delete tokens. -/
private def lineError (message : String) (lines : Array String) : Proc Unit := proc do
  printErr message
  help lines
  deletionsAllowed.set false
  error
  deletionsAllowed.set true

/-- §682. Sets `limit` to the end of the line just read, and lets the user replace it if `pausing` is positive. -/
def firmUpTheLine : Proc Unit := proc do
  let stop ← last.get
  limit.set stop
  if (← pausing.get) > 0 && (← interaction.get) > nonstopMode then
    let start ← start.get
    printLn
    for k in upTo start (stop - 1) do printStr (← buffer.get k)
    first.set stop
    promptInput "=>"
    let last ← last.get
    if last > stop then
      for k in upTo stop (last - 1) do buffer.set (k + start - stop) (← buffer.get k)
      limit.set (start + last - stop)

/-- §679, §681, §794. Ends the line and gets ready to read it. -/
def startLine : Proc Unit := proc do
  let stop ← limit.get
  buffer.set stop '%'
  first.set (stop + 1)
  loc.set (← start.get)

/-- §681, §794. Reads the next line of the current file, or returns `false` at its end. -/
def nextLine : Proc Bool := proc do
  let isRead ← inputLn (← index.get)
  if isRead then
    firmUpTheLine
    startLine
  return isRead

/-- The position of the first character from `k` on that is of another class. -/
private partial def pastClass (class_ k : Int32) : Proc Int32 := proc do
  if charClass (← buffer.get k) == class_ then pastClass class_ (k + 1) else return k

/-- §675. Makes a numeric token of the integer part `n` and the fraction part `f`. -/
private def numericToken (n f : Int32) : Proc Unit := proc do
  if n < 4096 then curMod.set (n * unity + f)
  else
    lineError "Enormous number has been reduced" #["I can't handle numbers bigger than about 4095.99998;",
      "so I've changed your constant to that maximum amount."]
    curMod.set 0xFFFFFFF
  curCmd.set numericTokenCmd

/-- §674. Reads the digits from `j` on, which come after the decimal point of a number with the integer part `n`. -/
private def decimals (n j : Int32) : Proc Unit := proc do
  let stop ← pastClass digitClass j
  loc.set stop
  let count := min (stop - j) 17
  for k in upTo 0 (count - 1) do dig.set k ((← buffer.get (j + k)) - '0')
  let f ← roundDecimals count
  if f == unity then numericToken (n + 1) 0 else numericToken n f

/-- §673. Reads a number that starts at `j` with a digit. -/
private def number (j : Int32) : Proc Unit := proc do
  let stop ← pastClass digitClass j
  let mut n := 0
  for k in upTo j (stop - 1) do
    if n < 4096 then n := 10 * n + (← buffer.get k) - '0'
  if (← buffer.get stop) == '.' && charClass (← buffer.get (stop + 1)) == digitClass then decimals n (stop + 1)
  else
    loc.set stop
    numericToken n 0

set_option compiler.ignoreBorrowAnnotation true in
mutual

/-- §667. Reads the next token into `curCmd`, `curMod` and `curSym`, which is 0 if the token is not symbolic. -/
@[export leanmf_get_next] partial def getNextImpl : Proc Unit := proc do
  curSym.set 0
  if ← isReadingLine then fromLine (← loc.get) else fromTokenList (← loc.get)

/-- §668. Looks up what the symbolic token `x` means. -/
partial def takeMeaning (x : Pointer) : Proc Unit := proc do
  curSym.set x
  let cmd ← eqType x
  curCmd.set cmd
  curMod.set (← equiv x)
  if cmd >= outerTag then
    if ← checkOuterValidity then curCmd.set (cmd - outerTag) else getNextImpl

/-- §676–§678. Reads the token at `p` in a token list. -/
partial def fromTokenList (p : Pointer) : Proc Unit := proc do
  if p >= (← hiMemMin.get) then
    let x ← info p
    loc.set (← link p)
    let capsules ← exprBase
    let suffixes ← suffixBase
    if x < capsules then takeMeaning x
    else if x < suffixes then
      curCmd.set capsuleTokenCmd
      curMod.set (← paramStack.get ((← limit.get) + x - capsules))
    else
      let k ← if x >= (← textBase) then pure (x - (← config (·.paramSize))) else pure x
      beginTokenList (← paramStack.get ((← limit.get) + k - suffixes)) parameterText
      getNextImpl
  else if p == null then
    endTokenList
    getNextImpl
  else
    if (← nameType p) == tokenName then
      let v ← value p
      curMod.set v
      if (← type p) == knownType then curCmd.set numericTokenCmd
      else
        curCmd.set stringTokenCmd
        addStrRef v
    else
      curMod.set p
      curCmd.set capsuleTokenCmd
    loc.set (← link p)

/-- §669. Reads the token that starts at the position `j` of the line, or after it. -/
partial def fromLine (j : Int32) : Proc Unit := proc do
  let class_ := charClass (← buffer.get j)
  loc.set (j + 1)
  if class_ == digitClass then number j
  else if class_ == periodClass then
    let next := charClass (← buffer.get (j + 1))
    if next > periodClass then fromLine (j + 1)
    else if next < periodClass then decimals 0 (j + 1)
    else symbol j (← pastClass periodClass (j + 1))
  else if class_ == spaceClass then fromLine (j + 1)
  else if class_ == percentClass then goOn
  else if class_ == stringClass then stringToken (j + 1)
  else if isIsolatedClass class_ then symbol j (j + 1)
  else if class_ == invalidClass then
    -- §670
    lineError "Text line contains an invalid character"
      #["A funny symbol that I can't read has just been input.", "Continue, and I'll forget that it ever happened."]
    getNextImpl
  else symbol j (← pastClass class_ (j + 1))

/-- Looks up the symbolic token that goes from `j` to `stop` in the line. -/
partial def symbol (j stop : Int32) : Proc Unit := proc do
  loc.set stop
  takeMeaning (← idLookup j (stop - j))

/-- §671. Reads a string that starts at `j`. -/
partial def stringToken (j : Int32) : Proc Unit := proc do
  let limit ← limit.get
  buffer.set (limit + 1) '"'
  let stop ← closingQuote j
  if stop > limit then
    -- §672
    loc.set limit
    lineError "Incomplete string token has been flushed" #["Strings should finish on the same line as they began.",
      "I've deleted the partial string; you might want to", "insert another by typing, e.g., `I\"new string\"'."]
    getNextImpl
  else
    let c ← buffer.get j
    if stop == j then curMod.set emptyString
    else if stop == j + 1 && (← length c) == 1 then curMod.set c
    else
      strRoom (stop - j)
      for k in upTo j (stop - 1) do appendChar (← buffer.get k)
      curMod.set (← makeString)
    loc.set (stop + 1)
    curCmd.set stringTokenCmd

partial def closingQuote (k : Int32) : Proc Int32 := proc do
  if (← buffer.get k) == '"' then return k else closingQuote (k + 1)

/-- §679, §681. Goes on to the next line, or returns to the level before if there is none. -/
partial def goOn : Proc Unit := proc do
  if (← name.get) > 2 then
    line.incr
    first.set (← start.get)
    let isRead ← if ← forceEof.get then pure false else nextLine
    if isRead then return ← fromLine (← loc.get)
    printChar ')'
    openParens.decr
    updateTerminal
    forceEof.set false
    endFileReading
    discard checkOuterValidity
    getNextImpl
  else if (← inputPtr.get) > 0 then
    endFileReading
    getNextImpl
  else
    if (← selector.get) < logOnly then openLogFile
    if (← interaction.get) <= nonstopMode then fatalError "*** (job aborted, no legal end found)"
    let start ← start.get
    if (← limit.get) == start then printNl "(Please type a command or say `end')"
    printLn
    first.set start
    promptInput "*"
    limit.set (← last.get)
    startLine
    fromLine start

end

end Mf
