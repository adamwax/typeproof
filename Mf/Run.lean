import Mf.BaseFile
import Mf.Initialize
import Mf.Statements
import Mf.TfmFile

/-!
# Running a job (§1202–§1211)
-/

namespace Mf

open Tex

/-- What a job starts with. -/
structure Job where
  config : Config := {}
  files : FileAccess
  terminal : Terminal
  /-- The contents of the base file to start from. INIMF needs none, and the first line can also name one. -/
  base? : Option ByteArray := none
  /-- The first line of input; the user is asked for it if there is none. -/
  firstLine? : Option ByteArray := none

/-- A state in which every cell is zero. -/
private def newMemory (config : Config) : IO Memory := Memory.new (memAt + 2 * (config.memMax + 1).toUInt32)

/-- Forgets everything about the job so far. -/
private def clearMemory : MfM Unit := fun m _ => return .done (← m.clear)

/-! ## Starting (§1204, §1211) -/

/-- §36. Asks for the first line of input until there is one that is not blank, or returns `none` at the end of file. -/
private partial def askForLine : MfM (Option ByteArray) := do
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

private def readBytes (name : String) : MfM (Option ByteArray) := do
  match ← ((← env).files.read name).toBaseIO with
  | .ok bytes? => return bytes?
  | .error _ => return none

/-- §779. Finds a base file: the one that the line names after an `&` at position `k`, or else `plain.base`. Also returns where the
line goes on. -/
private def openBaseFile (line : ByteArray) (k : Nat) : MfM (Option (ByteArray × Nat)) := do
  let isNamed := line[k]? == some '&'.toUInt8
  let stop := if isNamed then findBlank line (k + 1) true else k
  if isNamed then
    if let some bytes ← readBytes (decode (line.extract (k + 1) stop) ++ ".base") then return some (bytes, stop)
    wtermLn "Sorry, I can't find that base; will try PLAIN."
    updateTerminal
  if let some bytes ← readBytes "plain.base" then return some (bytes, stop)
  wtermLn "I can't find the PLAIN base file!"
  return none

/-- Loads a base into cells that are all zero, or fills the tables of INIMF if there is no base. -/
private def loadState (config : Config) (base? : Option ByteArray) : Proc Bool := proc do
  history.set fatalErrorStop
  initializeVariables
  if let some bytes := base? then
    if !(← loadBaseFile bytes) then return false
  else if config.isInimf then initializeTables
  initStrPtr.set (← strPtr.get)
  initPoolPtr.set (← poolPtr.get)
  maxStrPtr.set (← strPtr.get)
  maxPoolPtr.set (← poolPtr.get)
  selector.set termOnly
  return true

/-- §657. Starts to read the first line, at position `k` of it. -/
private def beginInput (line : ByteArray) (k : Nat) : Proc Unit := proc do
  first.set 1
  storeLine line 0 line.size
  start.set 1
  let last ← last.get
  loc.set (min (1 + Int32.ofNat k) last)
  limit.set last
  first.set (last + 1)
  buffer.set last '%'

/-- §194, §1211. Tells the date, and makes the random numbers depend on it. -/
private def fixDateAndTime : Proc Unit := proc do
  let config ← config id
  time.set (config.time * unity)
  day.set (config.day * unity)
  month.set (config.month * unity)
  year.set (config.year * unity)
  initRandoms (config.time + config.day * unity)

/-- §1204, §1211. Gets everything ready for the first statement, or returns `false` if that is impossible. -/
private def beginJob (job : Job) : Proc Bool := proc do
  if !(← loadState job.config job.base?) then return false
  wterm "This is METAFONT, Version 2.71828182"
  if (← baseIdent.get) == 0 then wtermLn " (no base preloaded)"
  else
    slowPrint (← baseIdent.get)
    printLn
  updateTerminal
  let some line ← if job.firstLine?.isSome then pure job.firstLine? else askForLine | return false
  let mut k := findBlank line 0 false
  if (← baseIdent.get) == 0 || line[k]? == some '&'.toUInt8 then
    let some (bytes, stop) ← openBaseFile line k | return false
    clearMemory
    if !(← loadState job.config (some bytes)) then return false
    k := findBlank line stop false
  beginInput line k
  fixDateAndTime
  selector.set (if (← interaction.get) == batchMode then noPrint else termOnly)
  if (← loc.get) < (← limit.get) then
    if (← buffer.get (← loc.get)) != '\\' then startInput
  history.set spotless
  if (← startSym.get) > 0 then
    curSym.set (← startSym.get)
    backInput
  return true

/-! ## Ending (§1205–§1209) -/

/-- §1209. Reports conditionals that have not ended. -/
private partial def reportConditions : Proc Unit := proc do
  if (← condPtr.get) != null then
    printNl "(end occurred when "
    printCmdMod fiOrElseCmd (← curIf.get)
    if (← ifLine.get) != 0 then
      print " on line "
      printInt (← ifLine.get)
    print " was incomplete)"
    popCondition
    reportConditions

/-- §1209. Reports what the job has left unfinished, and dumps a base if it ended with `dump`. -/
private partial def finalCleanup : Proc Unit := proc do
  let isDump := (← curMod.get) == 1
  if (← jobName.get) == 0 then openLogFile
  leaveInput
  leaveLoops
  for _ in upTo 1 (← openParens.get) do print " )"
  openParens.set 0
  reportConditions
  let history ← history.get
  if history != spotless && (history == warningIssued || (← interaction.get) < errorStopMode) then
    if (← selector.get) == termAndLog then
      selector.set termOnly
      printNl "(see the transcript file for additional information)"
      selector.set termAndLog
  if isDump then
    if ← config (·.isInimf) then storeBaseFile else printNl "(dump is performed only by INIMF)"
where
  leaveInput : Proc Unit := proc do
    if (← inputPtr.get) > 0 then
      if ← isReadingLine then endFileReading else endTokenList
      leaveInput
  leaveLoops : Proc Unit := proc do
    if (← loopPtr.get) != null then
      stopIteration
      leaveLoops

/-- §1208. Writes how much of each capacity the job used to the transcript. -/
private def writeStatistics : Proc Unit := proc do
  let config ← config id
  let strings := (← maxStrPtr.get) - (← initStrPtr.get)
  let last ← memEnd.get
  wlogLn " "
  wlogLn "Here is how much of METAFONT's memory you used:"
  wlogLn s!" {strings} string{if strings == 1 then "" else "s"} out of {config.maxStrings}"
  wlogLn s!" {(← maxPoolPtr.get) - (← initPoolPtr.get)} string characters out of {config.poolSize}"
  wlogLn (s!" {(← loMemMax.get) - memMin + last - (← hiMemMin.get) + 2} words of memory "
    ++ s!"out of {last + 1 - memMin}")
  wlogLn s!" {← stCount.get} symbolic tokens out of {config.hashSize}"
  wlogLn (s!" {← maxInStack.get}i,{← intPtr.get}n,{← maxRoundingPtr.get}r,{← maxParamStack.get}p,"
    ++ s!"{(← maxBufStack.get) + 1}b stack positions out of {config.stackSize}i,{config.maxInternal}n,"
    ++ s!"{config.maxWiggle}r,{config.paramSize}p,{config.bufSize}b")

/-- §1205. Finishes the files that the job has written, and returns whether there was no error in it. -/
private def finishJob : Proc Bool := proc do
  if (← tracingStats.get) > 0 && (← logOpened.get) then writeStatistics
  finishFiles
  if ← logOpened.get then
    wlog "\n"
    discard (writeBytes (decode (← stringBytes (← logName.get))) (← (← env).logFile.get))
    selector.modify (· - 2)
    if (← selector.get) == termOnly then
      printNl "Transcript written on "
      slowPrint (← logName.get)
      printChar '.'
  printLn
  return (← history.get) <= warningIssued

/-- §1204. Runs a job from start to end, and returns whether there was no error in it. -/
def Job.run (job : Job) : IO Bool := do
  let env : Env := {
    config := job.config
    files := job.files
    terminal := job.terminal
    termOut := ← IO.mkRef .empty
    logFile := ← IO.mkRef .empty
    gfFile := ← IO.mkRef .empty
    tfmFile := ← IO.mkRef .empty
    inputFile := ← IO.mkRef (Array.replicate (job.config.maxInOpen.toNatClampNeg + 1) {})
    helpLine := ← IO.mkRef #[] }
  let memory ← newMemory job.config
  let isClean ← match ← (beginJob job : MfM Bool) memory env with
    | .done false => pure false
    | .done true | .halt => do
      if !(← memory.isHalted) then discard <| (do mainControl; finalCleanup : MfM Unit) memory env
      memory.setHalted 0
      match ← (finishJob : MfM Bool) memory env with
      | .done isClean => pure isClean
      | .halt => pure false
  memory.free
  job.terminal.write (← env.termOut.get)
  return isClean

end Mf
