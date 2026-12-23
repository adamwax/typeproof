import Mf.GetNext

/-!
# File names and opening files (§766–§795)

A file name has an area, which ends at the last `/`, a name proper, and an extension, which starts at the last `.` after the
area. `FileAccess` knows where Metafont's own files are, so there is no second area to look in. A file is read whole when it is
opened, and written whole when it is closed.
-/

namespace Mf

open Tex

/-! ## The parts of a name -/

/-- §770. Gets ready to read a file name. -/
private def beginName : Proc Unit := proc do
  areaDelimiter.set 0
  extDelimiter.set 0

/-- §771. Adds a character to the file name, or returns `false` if the name ended before it. -/
private def moreName (c : Int32) : Proc Bool := proc do
  if charClass c == spaceClass then return false
  strRoom 1
  appendChar c
  if c == '/' then
    areaDelimiter.set (← curLength)
    extDelimiter.set 0
  else if c == '.' then extDelimiter.set (← curLength)
  return true

/-- §772. Makes strings of the parts of the file name. -/
private def endName : Proc Unit := proc do
  let capacity ← config (·.maxStrings)
  let first ← strPtr.get
  if first + 3 > (← maxStrPtr.get) then
    if first + 3 > (← initStrPtr.get) + capacity then overflow "number of strings" capacity
    maxStrPtr.set (first + 3)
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

/-- §781. Reads a file name from the current line. -/
private partial def scanFileName : Proc Unit := proc do
  beginName
  blanks (← loc.get)
  endName
where
  blanks (k : Int32) : Proc Unit := proc do
    if charClass (← buffer.get k) == spaceClass then blanks (k + 1) else characters k
  characters (k : Int32) : Proc Unit := proc do
    let c ← buffer.get k
    let isPart ← if c == ';' || c == '%' then pure false else moreName c
    if isPart then characters (k + 1) else loc.set k

/-- §787. Reads the file name that the user typed. -/
private partial def scanTypedName : Proc Unit := proc do
  beginName
  blanks (← first.get) (← last.get)
  endName
where
  blanks (k last : Int32) : Proc Unit := proc do
    if k < last && charClass (← buffer.get k) == spaceClass then blanks (k + 1) last else characters k last
  characters (k last : Int32) : Proc Unit := proc do
    if k != last then
      if ← moreName (← buffer.get k) then characters (k + 1) last

/-- §784. Sets the current file name to the name of the job with an extension. -/
def packJobName (ext : StrNumber) : Proc Unit := proc do
  curArea.set emptyString
  curExt.set ext
  curName.set (← jobName.get)

/-- §780. Makes a string of the current file name, or returns `?` if there is no room for it. -/
private def makeNameString : Proc StrNumber := proc do
  let parts := [← curArea.get, ← curName.get, ← curExt.get]
  let mut size := 0
  for s in parts do size := size + (← length s)
  if (← poolPtr.get) + size > (← poolSize) || (← strPtr.get) == (← initStrPtr.get) + (← config (·.maxStrings)) then
    return '?'
  for s in parts do
    for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do appendChar (← poolChar k)
  makeString

/-! ## Opening files -/

/-- Text for `FileAccess` from bytes that need not be valid UTF-8. -/
def decode (bytes : ByteArray) : String :=
  (String.fromUTF8? bytes).getD (String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat))

/-- §774. The current file name, for `FileAccess`. -/
def currentFile : MfM String := do
  return decode ((← stringBytes (← curArea.get)) ++ (← stringBytes (← curName.get)) ++ (← stringBytes (← curExt.get)))

/-- Opens a file for the current level of input, if there is one with this name. -/
private def openIn (name : String) : Proc Bool := proc do
  match ← ((← env).files.read name).toBaseIO with
  | .ok (some bytes) =>
    (← env).inputFile.modify (·.set! (← index.get).toNatClampNeg { bytes })
    return true
  | _ => return false

/-- Writes a file, and returns whether that worked. -/
def writeBytes (name : String) (bytes : ByteArray) : Proc Bool := proc do
  return (← ((← env).files.write name bytes).toBaseIO) matches .ok _

/-- §786. Asks for another file name because `problem` came up with the current one; `ext` is what to add to it. -/
private def promptFileName (problem what : String) (ext : StrNumber) : Proc Unit := proc do
  printErr problem
  slowPrint (← curArea.get)
  slowPrint (← curName.get)
  slowPrint (← curExt.get)
  print "'."
  if ext == mfExtension then showContext
  printNl "Please type another "
  print what
  if (← interaction.get) < scrollMode then fatalError "*** (job aborted, file error in nonstop mode)"
  promptInput ": "
  scanTypedName
  if (← curExt.get) == emptyString then curExt.set ext

/-- §786. Asks where to write until a file can be written there, which is empty at first. Returns the string for its name. -/
partial def openForOutput (what : String) (ext : StrNumber) : Proc StrNumber := proc do
  if ← writeBytes (← currentFile) .empty then return ← makeNameString
  promptFileName "I can't write on file `" what ext
  openForOutput what ext

/-- §788 -/
private def months : Array String :=
  #["JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG", "SEP", "OCT", "NOV", "DEC"]

/-- §790. Prints the first line of the transcript. -/
private def printBanner : Proc Unit := proc do
  wlog "This is METAFONT, Version 2.71828182"
  slowPrint (← baseIdent.get)
  print "  "
  let config ← config id
  printInt config.day
  printChar ' '
  wlog (months.getD (config.month.toNatClampNeg - 1) "")
  printChar ' '
  printInt config.year
  printChar ' '
  printTwoDigits (config.time / 60)
  printChar ':'
  printTwoDigits (config.time % 60)

set_option compiler.ignoreBorrowAnnotation true in
/-- §788 -/
@[export leanmf_open_log_file] def openLogFileImpl : Proc Unit := proc do
  let setting ← selector.get
  if (← jobName.get) == 0 then jobName.set defaultJobName
  packJobName logExtension
  if !(← writeBytes (← currentFile) .empty) then selector.set termOnly
  logName.set (← openForOutput "transcript file name" logExtension)
  selector.set logOnly
  logOpened.set true
  printBanner
  saveCurInput
  printNl "**"
  for k in upTo 1 ((← inputStack.get 3) - 1) do printStr (← buffer.get k)
  printLn
  selector.set (setting + 2)

/-- §793. Starts to read the file whose name comes next. -/
partial def startInput : Proc Unit := proc do
  endFinishedLists
  if !(← isReadingLine) then
    -- §795
    printErr "File names can't appear within macros"
    help #["Sorry...I've converted what follows to tokens,", "possibly garbaging the name you gave.",
      "Please delete the tokens and insert the name again."]
    error
  if ← isReadingLine then scanFileName
  else
    curName.set emptyString
    curExt.set emptyString
    curArea.set emptyString
  if (← curExt.get) == emptyString then curExt.set mfExtension
  openFile
  let fullName ← makeNameString
  let baseName ← curName.get
  strRef.set baseName maxStrRef
  name.set fullName
  if (← jobName.get) == 0 then
    jobName.set baseName
    openLogFile
  if (← termOffset.get) + (← length fullName) > (← config (·.maxPrintLine)) - 2 then printLn
  else if (← termOffset.get) > 0 || (← fileOffset.get) > 0 then printChar ' '
  printChar '('
  openParens.incr
  slowPrint fullName
  updateTerminal
  if fullName == (← strPtr.get) - 1 then
    flushString fullName
    name.set baseName
  -- §794
  line.set 1
  discard (inputLn (← index.get))
  firmUpTheLine
  startLine
where
  openFile : Proc Unit := proc do
    beginFileReading
    if ← openIn (← currentFile) then return
    endFileReading
    promptFileName "I can't find file `" "input file name" mfExtension
    openFile

end Mf
