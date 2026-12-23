import Tex.Engine.Synctex
import Tex.PdfTeX.Arguments

/-!
# File names and opening files (§511–§538)

A file name has an area, which ends at the last `/`, a name proper, and an extension, which starts at the last `.` after
the area. `FileAccess` knows where TeX's own files are, so there is no second area to look in.

In extended mode, a name can be in quotation marks or in braces, and then it can have spaces. This is not from e-TeX, but
every TeX of today does it. XeTeX also takes `'` for a quotation mark, so that a name can have one of the other kind.
-/

namespace Tex.Engine

/-- §515. Gets ready to read a file name. -/
def beginName : Proc Unit := proc do
  areaDelimiter.set 0
  extDelimiter.set 0
  nameQuote.set 0
  isNameQuoted.set false

/-- §516. Adds a character to the file name, or returns `false` if the name ended before it. -/
def moreName (c : Int32) : Proc Bool := proc do
  let quote ← nameQuote.get
  if c == ' ' && quote == 0 then return false
  if ← if c == '"' then eTeXMode.get else if c == '\'' then isXeTeX.get else pure false then
    if quote == 0 || quote == c then
      nameQuote.set (c - quote)
      isNameQuoted.set true
      return true
  strRoom 4
  appendCharacter c
  if c == '/' then
    areaDelimiter.set (← curLength)
    extDelimiter.set 0
  else if c == '.' then extDelimiter.set (← curLength)
  return true

/-- §517. Makes strings of the parts of the file name. -/
def endName : Proc Unit := proc do
  let capacity ← config (·.maxStrings)
  let first ← strPtr.get
  if first + 3 > (← initStrPtr.get) + capacity then overflow "number of strings" capacity
  let start ← strStart.get first
  let areaEnd ← areaDelimiter.get
  let extStart ← extDelimiter.get
  curArea.set (← if areaEnd == 0 then pure emptyString else endString (start + areaEnd))
  if extStart == 0 then
    curExt.set emptyString
    curName.set (← makeString)
  else
    curName.set (← endString (start + extStart - 1))
    curExt.set (← makeString)
where
  /-- Makes a string that ends before a position of the pool that is in use already. -/
  endString (stop : Int32) : Proc StrNumber := proc do
    let s ← strPtr.get
    strPtr.set (s + 1)
    strStart.set (s + 1) stop
    return s

/-- §526. Reads a file name into `curName`, `curArea` and `curExt`. As in TeX Live, a `\relax` in front of it does not matter. -/
partial def scanFileName : Proc Unit := proc do
  nameInProgress.set true
  getNonBlankNonRelax
  if (← curCmd.get) == leftBraceCmd && (← eTeXMode.get) then
    backInput
    let name ← scanPdfText
    beginName
    nameQuote.set (-1)
    let isWide ← isXeTeX.get
    for byte in name do
      if byte >= 0x80 then appendChar ⟨byte.toUInt32⟩
      else if isWide || byte != '"'.toUInt8 then discard (moreName ⟨byte.toUInt32⟩)
  else
    beginName
    characters
  endName
  nameInProgress.set false
where
  characters : Proc Unit := proc do
    let chr ← curChr.get
    if (← curCmd.get) > otherCharCmd || chr >= tooBigChar then backInput
    else if ← moreName chr then
      getXToken
      characters

/-- §529. Sets the current file name to the name of the job with an extension. -/
def packJobName (ext : StrNumber) : Proc Unit := proc do
  curArea.set emptyString
  curExt.set ext
  curName.set (← jobName.get)

/-- §519. The current file name, for `FileAccess`. -/
def currentFile : TexM String := do fileName (← curName.get) (← curArea.get) (← curExt.get)

/-- §525. Makes a string of the current file name, or returns `?` if there is no room for it. -/
def makeNameString : Proc StrNumber := proc do
  let parts := [← curArea.get, ← curName.get, ← curExt.get]
  let mut size := 0
  for s in parts do size := size + (← length s)
  if (← poolPtr.get) + size > (← poolSize) || (← curLength) > 0
      || (← strPtr.get) == (← initStrPtr.get) + (← config (·.maxStrings)) then return '?'
  for s in parts do
    for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do appendChar (← poolChar k)
  makeString

/-- §531. Scans the file name that the user typed. -/
private partial def scanTypedName : Proc Unit := proc do
  beginName
  start (← first.get) (← last.get)
  endName
where
  start (k last : Int32) : Proc Unit := proc do
    if k < last && (← buffer.get k) == ' ' then start (k + 1) last else characters k last
  characters (k last : Int32) : Proc Unit := proc do
    if k != last then
      if ← moreName (← buffer.get k) then characters (k + 1) last

/-- §530. Asks for another file name because `action` was impossible with the current one; `ext` is what to add to it. -/
def promptFileName (action what : String) (ext : StrNumber) : Proc Unit := proc do
  printErr action
  printFileName (← curName.get) (← curArea.get) (← curExt.get)
  print "'."
  if ext == texExtension then showContext
  printNl "Please type another "
  print what
  if (← interaction.get) < scrollMode then fatalError "*** (job aborted, file error in nonstop mode)"
  promptInput ": "
  scanTypedName
  if (← curExt.get) == emptyString then curExt.set ext

/-- §530. Asks where to write until a file can be opened there; `openFile` gets the name and returns whether it can. -/
partial def openForOutput (what : String) (ext : StrNumber) (openFile : String → Proc Bool) : Proc Unit := proc do
  if !(← openFile (← currentFile)) then
    promptFileName "I can't write on file `" what ext
    openForOutput what ext openFile

/-- §532. Chooses the name of the DVI file. -/
def openDviFile : Proc Unit := proc do
  packJobName dviExtension
  openForOutput "file name for output" dviExtension (writeBytes · .empty)
  outputFileName.set (← makeNameString)

/-- §2. What the program calls itself. With the primitives of pdfTeX or XeTeX it is no longer Knuth's TeX. -/
def greeting : TexM String := do
  return s!"This is {if ← eTeXMode.get then "Typeproof TeX" else "TeX"}, Version 3.141592653"

/-- §536 -/
private def months : Array String :=
  #["JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG", "SEP", "OCT", "NOV", "DEC"]

/-- §536. Prints the first line of the transcript. -/
private def printBanner : Proc Unit := proc do
  wlog (← greeting)
  slowPrint (← formatIdent.get)
  print "  "
  let config ← config id
  printInt config.day
  printChar ' '
  wlog (months.getD (config.month.toNatClampNeg - 1) "")
  printChar ' '
  printInt config.year
  printChar ' '
  printTwo (config.time / 60)
  printChar ':'
  printTwo (config.time % 60)
  if ← eTeXMode.get then wlog "\nentering extended mode"

/-- Calls the job after a file, unless it has got a name from outside. -/
private def nameJob (file : StrNumber) : Proc Unit := proc do
  match ← config (·.jobName?) with
  | some name => jobName.set (← stringNumber name)
  | none => jobName.set file

set_option compiler.ignoreBorrowAnnotation true in
/-- §534 -/
@[export leantex_open_log_file] def openLogFileImpl : Proc Unit := proc do
  let setting ← selector.get
  if (← jobName.get) == 0 then nameJob defaultJobName
  packJobName logExtension
  openForOutput "transcript file name" logExtension fun name => proc do
    let isOpen ← writeBytes name .empty
    if !isOpen then selector.set termOnly
    return isOpen
  logName.set (← makeNameString)
  selector.set logOnly
  logOpened.set true
  printBanner
  saveInput (← inputPtr.get)
  printNl "**"
  let limit ← inputStack.get 4
  let l := if (← buffer.get limit) == (← endLineChar.get) then limit - 1 else limit
  for k in upTo 1 l do printCharacter (← buffer.get k)
  printLn
  selector.set (setting + 2)

/-- §537. Starts to read the file whose name comes next. -/
partial def startInput : Proc Unit := proc do
  scanFileName
  if (← curExt.get) == emptyString && !(← eTeXMode.get) then curExt.set texExtension
  let found ← openFile
  let fullName ← if ← eTeXMode.get then
      let path := (← ((← env).files.pathInTexLive found).toBaseIO).toOption.getD found
      stringNumber (if path.startsWith "/" then found else path)
    else makeNameString
  if (← jobName.get) == 0 then
    nameJob (← curName.get)
    openLogFile
  if (← termOffset.get) + (← length fullName) > (← config (·.maxPrintLine)) - 2 then printLn
  else if (← termOffset.get) > 0 || (← fileOffset.get) > 0 then printChar ' '
  printChar '('
  openParens.incr
  slowPrint fullName
  updateTerminal
  if (← tracingStackLevels.get) > 0 then traceInput fullName
  state.set newLine
  if fullName == (← strPtr.get) - 1 then
    flushString
    name.set (← curName.get)
  else name.set fullName
  if ← writesSynctex.get then recordInput found
  line.set 1
  discard (inputLn (← env).inputFile (← index.get).toNatClampNeg)
  firmUpTheLine
  startLine
where
  traceInput (fullName : StrNumber) : Proc Unit := proc do
    beginDiagnostic
    printLn
    discard (printLevel ((← inputPtr.get) - 1))
    print "INPUT "
    slowPrint fullName
    printLn
    endDiagnostic false
  openFile : TexM String := do
    beginFileReading
    if let some name ← openIn (← env).inputFile (← index.get) (← currentFile) then return name
    endFileReading
    promptFileName "I can't find file `" "input file name" texExtension
    openFile

end Tex.Engine
