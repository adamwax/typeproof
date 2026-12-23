import Tex.Engine.Format
import Tex.Engine.Initialize
import Tex.Engine.MainControl
import Tex.Engine.PdfFile
import Tex.ETeX.MarkClasses

/-!
# Running a job (§1330–§1337)
-/

namespace Tex.Engine

/-- What a job starts with. -/
structure Job where
  config : Config := {}
  files : FileAccess
  terminal : Terminal
  /-- The contents of the format file to start from. INITEX needs none, and the first line can also name one. -/
  format? : Option ByteArray := none
  /-- The first line of input; the user is asked for it if there is none. -/
  firstLine? : Option ByteArray := none
  /-- How far to stop for errors, in place of what the format says. -/
  interaction? : Option Int32 := none
  /-- Whether the pages go to a DVI file, unless a macro sets `\pdfoutput`. -/
  writesDvi : Bool := false
  /-- What makes a PDF of the pages. -/
  writePdf? : Option PdfWriter := none
  /-- The programs that documents can run, by their names. -/
  programs : List (String × Program) := []
  shell : Shell := {}
  /-- What to do once the job has ended, while everything is still defined. -/
  atEnd : Proc Unit := proc do return
  /-- Whether to write a SyncTeX file. -/
  writesSynctex : Bool := false
  /-- Whether the pages say with `Mark.source` where everything on them was read, and the file `JOB.origins` where each
  `\write` was. -/
  marksSources : Bool := false
  /-- What the process knows about files if it stays after the job. Then nobody sees what the job prints before it has ended. -/
  knowledge? : Option Knowledge := none
  /-- What to do every now and then, as `Env.watch?` says. -/
  watch? : Option (Bool → BaseIO Bool) := none

/-- How many cells a job needs. -/
def cellCount (config : Config) : UInt32 :=
  (memAt.toNat + 2 * (config.memMax.toNatClampNeg + 1) + if config.initex then initexCells config else 0).toUInt32

/-- A state in which every cell is zero. `eqtb` and `xeqLevel` have room for all characters of Unicode, of which a document
uses few. -/
def newMemory (config : Config) : IO Memory :=
  let entry (p : Pointer) := eqtb.base + 2 * p.toUInt32
  Memory.new (cellCount config) [(eqtb.base, entry hashBase), (entry catCodeBase, hash.base)]

/-- Forgets everything about the job so far. -/
private def clearMemory : TexM Unit := fun m _ => return .done (← m.clear)

/-- §241 -/
private def fixDateAndTime : Proc Unit := proc do
  let config ← config id
  time.set config.time
  day.set config.day
  month.set config.month
  year.set config.year

/-- Starts the clock of `\pdfelapsedtime`, and random numbers that no other job has had. -/
private def startClock : Proc Unit := proc do
  let now ← IO.monoNanosNow
  (← env).pdf.modify ({ · with timerStart := now / 1000000 })
  seedRandoms (Int32.ofNat (now / 1000 % 1000000000))

/-! ## Starting (§1337) -/

/-- §37. Asks for the first line of input until there is one that is not blank, or returns `none` at the end of file. -/
private partial def askForLine : TexM (Option ByteArray) := do
  wterm "**"
  updateTerminal
  match ← (← env).terminal.readLine with
  | none =>
    wterm "\n! End of file on the terminal... why?"
    return none
  | some line =>
    if line.toList.any (· != ' '.toUInt8) then return some line
    wtermLn "Please type the name of your input file."
    askForLine

/-- The position of the first byte from `k` on that is a blank, if `wanted`, or that is not, or the end. -/
private partial def findBlank (line : ByteArray) (k : Nat) (wanted : Bool) : Nat :=
  if k < line.size && (line.get! k == ' '.toUInt8) != wanted then findBlank line (k + 1) wanted else k

/-- §524. Finds a format file: the one that the line names after an `&` at position `k`, or else `plain.fmt`. Also returns
where the line goes on. -/
private def openFmtFile (line : ByteArray) (k : Nat) : TexM (Option (ByteArray × Nat)) := do
  let isNamed := line.get! k == '&'.toUInt8
  let stop := if isNamed then findBlank line (k + 1) true else k
  if isNamed then
    if let some bytes ← readBytes (decode (line.extract (k + 1) stop) ++ ".fmt") then return some (bytes, stop)
    wtermLn "Sorry, I can't find that format; will try PLAIN."
    updateTerminal
  if let some bytes ← readBytes "plain.fmt" then return some (bytes, stop)
  wtermLn "I can't find the PLAIN format file!"
  return none

/-- §331. Starts to read the first line, at position `k` of it. -/
private def beginInput (line : ByteArray) (k : Nat) : Proc Unit := proc do
  first.set 1
  storeLine line 0 line.size
  scannerStatus.set normal
  state.set newLine
  start.set 1
  alignState.set 1000000
  let last ← last.get
  loc.set (min (1 + Int32.ofNat k) last)
  limit.set last
  first.set (last + 1)

/-- §1337. Gets everything ready for the first command, or returns `false` if that is impossible. -/
private def beginJob (job : Job) : Proc Bool := proc do
  history.set fatalErrorStop
  initializeVariables
  if let some bytes := job.format? then
    if !(← loadFmtFile bytes) then return false
  else if job.config.initex then initializeTables
  selector.set termOnly
  wterm (← greeting)
  if (← formatIdent.get) == 0 then wtermLn " (no format preloaded)"
  else
    slowPrint (← formatIdent.get)
    printLn
  updateTerminal
  let some line ← if job.firstLine?.isSome then pure job.firstLine? else askForLine | return false
  let mut k := findBlank line 0 false
  if job.config.initex && job.format?.isNone && k < line.size && line.get! k == '*'.toUInt8 then
    enterExtendedMode
    k := k + 1
  else if (← formatIdent.get) == 0 || k < line.size && line.get! k == '&'.toUInt8 then
    let some (bytes, stop) ← openFmtFile line k | return false
    clearMemory
    history.set fatalErrorStop
    initializeVariables
    selector.set termOnly
    if !(← loadFmtFile bytes) then return false
    k := findBlank line stop false
  if ← eTeXMode.get then wtermLn "entering extended mode"
  if job.writesSynctex then startSynctex
  marksSources.set job.marksSources
  untilWatch.set (if job.watch?.isSome then 1 else 0)
  beginInput line k
  if ← endLineCharInactive then limit.decr else buffer.set (← limit.get) (← endLineChar.get)
  fixDateAndTime
  startClock
  if let some mode := job.interaction? then interaction.set mode
  if job.writesDvi then pdfOutput.set 0
  selector.set (if (← interaction.get) == batchMode then noPrint else termOnly)
  if (← loc.get) < (← limit.get) then
    if (← catCode (← buffer.get (← loc.get))) != escapeCmd then startInput
  history.set spotless
  return true

/-! ## Ending (§1333–§1335) -/

/-- §1335. Reports conditionals that have not ended. -/
private partial def reportConditions : Proc Unit := proc do
  let p ← condPtr.get
  if p != null then
    printNl "("
    printEsc "end occurred "
    print "when "
    printCmdChr ifTestCmd (← curIf.get)
    if (← ifLine.get) != 0 then
      print " on line "
      printInt (← ifLine.get)
    print " was incomplete)"
    ifLine.set (← ifLineField p)
    curIf.set (← subtype p)
    condPtr.set (← link p)
    freeNode p ifNodeSize
    reportConditions

/-- §1335. Reports what the job has left unfinished, and dumps a format if it ended with `\dump`. -/
private partial def finalCleanup : Proc Unit := proc do
  let isDump := (← curChr.get) == 1
  if !isDump then newLineChar.set (-1)
  if (← jobName.get) == 0 then openLogFile
  leaveInput
  for _ in upTo 1 (← openParens.get) do print " )"
  openParens.set 0
  if (← curLevel.get) > levelOne then
    printNl "("
    printEsc "end occurred "
    print "inside a group at level "
    printInt ((← curLevel.get) - levelOne)
    printChar ')'
    if ← eTeXMode.get then showSaveGroups
  reportConditions
  let history ← history.get
  if history != spotless && (history == warningIssued || (← interaction.get) < errorStopMode) then
    if (← selector.get) == termAndLog then
      selector.set termOnly
      printNl "(see the transcript file for additional information)"
      selector.set termAndLog
  if isDump then
    if ← config (·.initex) then
      forgetMarks
      for c in upTo lastBoxCode vsplitCode do
        flushNodeList (← discPtr.get c)
        discPtr.set c null
      if (← lastGlue.get) != maxHalfword then deleteGlueRef (← lastGlue.get)
      storeFmtFile
    else printNl "(\\dump is performed only by INITEX)"
  else if (← pdfState).settled?.isSome then checkVersion
where
  leaveInput : Proc Unit := proc do
    if (← inputPtr.get) > 0 then
      if (← state.get) == tokenList then endTokenList else endFileReading
      leaveInput

/-- §1334. Writes how much of each capacity the job used to the transcript. -/
private def writeStatistics : Proc Unit := proc do
  let config ← config id
  let plural (n : Int32) : String := if n == 1 then "" else "s"
  let strings := (← strPtr.get) - (← initStrPtr.get)
  let fonts ← fontPtr.get
  let exceptions ← hyphCount.get
  let memory := (← memEnd.get) + 1 - memMin
  wlogLn " "
  wlogLn "Here is how much of TeX's memory you used:"
  wlogLn s!" {strings} string{plural strings} out of {config.maxStrings}"
  wlogLn s!" {(← poolPtr.get) - (← initPoolPtr.get)} string characters out of {config.poolSize}"
  wlogLn s!" {memory - (← hiMemMin.get) + (← loMemMax.get) + 1} words of memory out of {memory}"
  wlogLn s!" {← csCount.get} multiletter control sequences out of {config.hashSize}"
  wlogLn (s!" {← fmemPtr.get} words of font info for {fonts} font{plural fonts}, " ++
    s!"out of {config.fontMemSize} for {config.fontMax}")
  wlogLn s!" {exceptions} hyphenation exception{plural exceptions} out of {config.hyphSize}"
  wlogLn (s!" {← maxInStack.get}i,{← maxNestStack.get}n,{← maxParamStack.get}p,{(← maxBufStack.get) + 1}b," ++
    s!"{(← maxSaveStack.get) + 6}s stack positions out of {config.stackSize}i,{config.nestSize}n," ++
    s!"{config.paramSize}p,{config.bufSize}b,{config.saveSize}s")

/-- §1333. Finishes the files that the job has written. After a fatal error, there is no PDF from pdfTeX, but one from XeTeX. -/
private def closeFilesAndTerminate : Proc Unit := proc do
  for k in upTo 0 15 do
    if (← writeOpen.get k) != 0 then closeOut k
  newLineChar.set (-1)
  if (← tracingStats.get) > 0 && (← logOpened.get) then writeStatistics
  let isPdf ← if (← pdfState).settled?.isSome then isPdfOutput.get else pure ((← pdfOutput.get) > 0)
  if isPdf && (← history.get) >= (if ← isXeTeX.get then stopped else fatalErrorStop) then
    printErr " ==> Fatal error occurred, no output PDF file produced!"
  else
    let fontCount ← fontPtr.get
    finishDviFile
    fontPtr.set fontCount
    finishPdfFile
  if ← writesSynctex.get then finishSynctexFile
  if ← marksSources.get then
    discard (writeBytes s!"{decode (← stringBytes (← jobName.get))}.origins" (← (← env).originsFile.get))
  if ← logOpened.get then
    wlog "\n"
    discard (writeBytes (decode (← stringBytes (← logName.get))) (← (← env).logFile.get))
    selector.modify (· - 2)
    if (← selector.get) == termOnly then
      printNl "Transcript written on "
      slowPrint (← logName.get)
      printChar '.'

/-- Ends a job that has started, and returns whether there was no error in it. -/
private def finishJob (job : Job) : Proc Bool := proc do
  closeFilesAndTerminate
  job.atEnd
  printLn
  return (← history.get) <= warningIssued

/-- Lets a job that is between two commands go on until something ends it, and returns whether that was the end of the document. Nothing is
completed then. -/
def carryOn (memory : @& Memory) (env : @& Env) : BaseIO Bool := do
  let flow ← (nextCommand : TexM Unit) memory env
  memory.setHalted 0
  return flow matches .done ()

namespace Job

/-- Everything outside of the memory of a job that has not started. -/
def newEnv (job : Job) : IO Env := return {
  config := job.config
  files := job.files
  terminal := job.terminal
  writePdf? := job.writePdf?
  programs := job.programs
  shell := job.shell
  knowledge? := job.knowledge?
  watch? := ← job.watch?.mapM fun watch => IO.mkRef watch
  hasShell := ← IO.mkRef false
  termOut := ← IO.mkRef .empty
  logFile := ← IO.mkRef .empty
  dviFile := ← IO.mkRef .empty
  synctexFile := ← IO.mkRef .empty
  sources := ← IO.mkRef #[]
  packagePlaces := ← IO.mkRef {}
  originsFile := ← IO.mkRef .empty
  inputFile := ← IO.mkRef (Array.replicate (job.config.maxInOpen.toNatClampNeg + 1) {})
  readFile := ← IO.mkRef (Array.replicate 16 {})
  writeFile := ← IO.mkRef (Array.replicate 16 {})
  origins := ← IO.mkRef {}
  stringOrigins := ← IO.mkRef {}
  helpLine := ← IO.mkRef #[]
  lostLetters := ← IO.mkRef {}
  letterPlaces := ← IO.mkRef {}
  pages := ← IO.mkRef #[]
  pageNotes := ← IO.mkRef #[]
  errorNotes := ← IO.mkRef #[]
  marks := ← IO.mkRef #[]
  pdf := ← IO.mkRef {}
  xeTeX := ← IO.mkRef {}
  specials := ← IO.mkRef {} }

/-- Lets a job that has started go on to its end, unless it has been given up. Returns whether there was no error in it. -/
def goOn (job : Job) (memory : @& Memory) (env : @& Env) (proceed : Proc Unit := nextCommand) : BaseIO Bool := do
  if !(← memory.isHalted) then discard <| (do proceed; finalCleanup : TexM Unit) memory env
  memory.setHalted 0
  return (← (finishJob job : TexM Bool) memory env) matches .done true

/-- Does the same with a job that has not started. -/
def goFromStart (job : Job) (memory : @& Memory) (env : @& Env) : BaseIO Bool := do
  if (← (beginJob job : TexM Bool) memory env) matches .done false then return false
  job.goOn memory env mainControl

/-- §1332. Runs a job from start to end, and returns whether there was no error in it. -/
def run (job : Job) : IO Bool := do
  let env ← job.newEnv
  let memory ← newMemory job.config
  let isClean ← job.goFromStart memory env
  memory.free
  job.terminal.write (← env.termOut.get)
  return isClean

end Job

end Tex.Engine
