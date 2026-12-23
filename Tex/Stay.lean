import Tex.Stay.Pages

/-!
# A process that stays

`leantex --stay` does not end after a pass. It keeps states of its job, and the next pass goes on from the last one that would be the
same with the files as they are now. All files come out as from a new process, but much sooner.
-/

namespace Tex

open Engine (Config Job PageNote)

namespace Stay

variable (stay : Stay)

/-! ## Pages beside a whole pass -/

/-- Makes quick passes in the middle of a whole one, which goes on after that as if nothing had happened. Returns whether there was room for that. -/
private def meanwhile (action : BaseIO Unit) : BaseIO Bool := do
  let { memory, env, states, mistakes, .. } := stay
  let some here ← states.keep memory env .own | return false
  let watch? ← env.watch?.mapM (·.get)
  let errors ← mistakes.get
  states.knowledge.isQuick.set true
  action
  states.tidy
  states.knowledge.isQuick.set false
  mistakes.set errors
  if let (some ref, some watch) := (env.watch?, watch?) then ref.set watch
  states.goBack memory here none
  states.forget here.number
  return true

/-- Shows a page of a whole pass if the one that people see does not go on where the page before it ends. That must not hold up the pass for long. -/
private def refresh (note : PageNote) (number : Nat) : BaseIO Unit := do
  let { states, pass, .. } := stay
  let { id, start, isShown, timeToShow, .. } ← pass.get
  if !isShown then return
  if (← stay.newErrors) > 0 then return ← pass.modify ({ · with isShown := false })
  let files ← states.knowledge.files.get
  if (← states.screen.get).isOutdated files number && 4 * timeToShow ≤ (← states.time) - start + 400000000 then
    let began ← IO.monoNanosNow
    discard <| states.pause (stay.put id number note)
    let timeToShow := timeToShow + (← IO.monoNanosNow) - began
    pass.modify ({ · with timeToShow })

/-- Looks at the page that the job has just done. -/
private def afterPage : BaseIO Unit := do
  let { env, states, .. } := stay
  let time ← states.time
  env.pageNotes.modify fun notes => notes.modify (notes.size - 1) ({ · with time })
  let notes ← env.pageNotes.get
  let some note := notes.back? | return
  if ← states.knowledge.isQuick.get then return ← stay.afterQuickPage note notes.size
  stay.report (.progress (← stay.pass.get).id notes.size)
  stay.refresh note notes.size

/-! ## Whole passes -/

/-- Goes on with the pass that is under way for a newer order, if no file has changed that it has read so far. Returns whether that is
so. -/
private def takeOver (id : Nat) : BaseIO Bool := do
  let { memory, env, states, .. } := stay
  discard env.files.renew.toBaseIO
  let some here ← states.keep memory env .own | return false
  let isExact := (← (states.isExact here).toBaseIO) matches .ok true
  if isExact then
    states.goBack memory here (some false)
    stay.pass.modify fun pass => { pass with id, deadline? := stay.limit?.map (here.time + ·) }
  states.forget here.number
  return isExact

/-- What a whole pass does every now and then. Returns whether it goes on. The answer about a file that the job has `asked` for stays where it
is. -/
private partial def attend (isBetweenCommands : Bool) (asked : Option String := none) : BaseIO Bool := do
  let { memory, env, states, desk, pass, .. } := stay
  let { id, deadline?, interruption?, .. } ← pass.get
  let endWith (interruption : Interruption) : BaseIO Bool := do
    pass.modify ({ · with interruption? := some interruption })
    return false
  if interruption?.isSome then return false
  if let some deadline := deadline? then if deadline ≤ (← states.time) then return ← endWith .late
  let some { order, bytes } ← stay.next? | do
    if isBetweenCommands then states.keepIfDue memory env
    if !(← stay.quick.get).isReady && (← stay.hasTurn) then discard <| stay.meanwhile stay.catchUp
    return true
  match order with
  | .text path _ =>
    desk.remove
    stay.type path bytes
    pass.modify ({ · with isShown := false })
    attend isBetweenCommands asked
  | .page id places =>
    desk.remove
    stay.conclude
    if !(← stay.meanwhile (stay.page id places)) then stay.report (.ready id)
    attend isBetweenCommands asked
  | .finish newer _ =>
    stay.conclude
    let goesOn ← stay.takeOver newer
    stay.drop id
    if !goesOn then return ← endWith .dropped
    desk.remove
    attend isBetweenCommands asked
  | .stop =>
    desk.remove
    stay.conclude
    stay.drop id
    endWith .dropped
  | .answer about _ =>
    if asked == some about then return true
    desk.remove
    attend isBetweenCommands asked

/-- Lets other orders come while the job waits for something. Returns whether the pass goes on. -/
def attendMeanwhile : BaseIO Bool := stay.attend false

/-- Asks the server for a file, and waits for the answer. Meanwhile, other orders can come, and all pages for them. If they end the pass,
there is no answer. -/
partial def ask (name : String) : BaseIO (Option Bool) := do
  stay.report (.missing (← stay.pass.get).id name)
  stay.pass.modify ({ · with isWaiting := true })
  let answer? ← wait
  stay.pass.modify ({ · with isWaiting := false })
  return answer?
where
  wait : BaseIO (Option Bool) := do
    match ← stay.next? with
    | none =>
      if (← stay.quick.get).isReady then stay.states.pause stay.desk.wait
      else if !(← stay.meanwhile stay.catchUp) then stay.conclude
      wait
    | some { order := .answer about isInstalled, .. } =>
      stay.desk.remove
      if about == name then return isInstalled else wait
    | some _ => if ← stay.attend false (asked := name) then wait else return none

/-- Sends all files that the job has written, and what it has printed. -/
private def sendFiles : BaseIO Unit := do
  let files := (← stay.states.knowledge.dealings.get).written.toArray.qsort (·.1 < ·.1)
  for (path, file?) in files do
    let some name := path.dropPrefix? s!"{stay.project.output}/" | continue
    if !Line.fits name.copy then continue
    match file? with
    | some bytes => stay.report (.file name.copy bytes.size) bytes
    | none => stay.report (.gone name.copy)
  let printed ← stay.env.termOut.get
  stay.report (.file s!"{stay.project.job}.terminal" printed.size) printed

/-- Makes a whole pass. -/
private def finish (id : Nat) : IO Unit := do
  let { job, memory, env, states, project, pass, .. } := stay
  discard env.files.renew.toBaseIO
  let last? ← states.startWhole
  let state := last?.getD stay.start
  stay.lookForErrors state
  states.goBack memory state (some false)
  let isShown := !(← states.screen.get).pages.isEmpty
  pass.set { id, isUnderWay := true, start := state.time, deadline? := stay.limit?.map (state.time + ·), isShown }
  env.watch?.forM (·.set (stay.attend ·))
  let isClean ← if last?.isSome then job.goOn memory env else job.goFromStart memory env
  discard (project.writeSought env.files).toBaseIO
  -- What nobody waits for is in the PDF, or else it comes with the next order.
  stay.conclude
  pass.modify ({ · with isUnderWay := false })
  let { id, interruption?, .. } ← pass.get
  if interruption? matches some .dropped then return
  if ((← states.knowledge.dealings.get).written[s!"{project.output}/{project.job}.pdf"]?.join).isSome then
    let pages ← env.pageNotes.get
    states.screen.set { pages, ending := pages.back?.elim {} (·.after) }
    stay.errors.set (← env.errorNotes.get)
    states.showWhole
    stay.publish
  stay.sendFiles
  stay.report (.done id (if interruption?.isSome then 124 else if isClean then 0 else 1))

/-! ## Orders -/

/-- The same process today. If a day has begun since the job started, it has to start anew. -/
private def today : IO Stay := do
  let config ← stay.configNow
  let day (config : Config) : Int32 × Int32 × Int32 := (config.day, config.month, config.year)
  if day config == day stay.job.config then return stay
  stay.states.clear
  return { stay with job := { stay.job with config }, env := { stay.env with config } }

/-- Carries out orders for as long as the process lives. -/
partial def serve (stay : Stay) : IO Unit := do
  let { desk, states, .. } := stay
  match ← stay.next? with
  | none =>
    desk.wait
    stay.serve
  | some { order, bytes } =>
    desk.remove
    match order with
    | .text path _ =>
      stay.type path bytes
      stay.serve
    | .page id places =>
      states.knowledge.isQuick.set true
      stay.page id places
      stay.conclude
      states.tidy
      states.knowledge.isQuick.set false
      stay.serve
    | .finish id _ =>
      let stay ← stay.today
      stay.finish id
      stay.serve
    | .stop | .answer .. => stay.serve

/-- What it takes for a process to stay. -/
structure Options where
  /-- It has a `knowledge?`, and the files of the job note there what the job does. -/
  project : Project
  job : Job
  configNow : IO Config
  /-- Returns what brings back everything that a job changes outside of its memory and its environment. -/
  remember : BaseIO (BaseIO Unit)
  /-- What the files of the job do if one is missing. -/
  ask : IO.Ref (String → IO (Option Bool))
  /-- What the job does every now and then while it waits for something, as `Stay.attendMeanwhile` says. -/
  attend : IO.Ref (BaseIO Bool)
  /-- Makes a PDF with the last page of a document, and what says where everything on it was read. -/
  writePage : Document → IO (ByteArray × ByteArray)
  /-- Notes that the PDF of the last whole pass is the one that people see now. -/
  publish : BaseIO Unit
  /-- How long an order may take. -/
  seconds? : Option Nat
  /-- How many MB the states can take, together with what the rest of the process has `taken` in bytes for the next pass. -/
  megabytes : Nat
  taken : BaseIO Nat

/-- Carries out orders from the standard input until that ends, and reports on the standard output. A usual exit would wait for the
thread that reads the orders. -/
def run (options : Options) : IO Unit := do
  let { project, job, configNow, remember, ask, attend, writePage, publish, seconds?, megabytes, taken } := options
  let some knowledge := project.knowledge? | return
  let shipped ← IO.mkRef fun (_ : Nat) => (return : BaseIO Unit)
  let terminal : Engine.Terminal := { write := fun _ => return, readLine := return none, shipped := fun pages => do (← shipped.get) pages }
  let job := { job with terminal, knowledge? := some knowledge, watch? := some fun _ => return true }
  let env ← job.newEnv
  let states ← Engine.States.new knowledge remember (Engine.cellCount job.config) megabytes taken
  let stay : Stay := {
    project, job, configNow, env, states, writePage, publish, memory := ← Engine.newMemory job.config, start := ← states.start env
    limit? := seconds?.map (1000000000 * ·), desk := ← Desk.new, output := ← IO.getStdout, pass := ← IO.mkRef {}
    quick := ← IO.mkRef {}, turn := ← IO.mkRef 0, mistakes := ← IO.mkRef {}, errors := ← IO.mkRef #[] }
  ask.set (stay.ask ·)
  attend.set stay.attendMeanwhile
  shipped.set fun _ => stay.afterPage
  discard <| IO.asTask (prio := .dedicated) (stay.desk.receive (← IO.getStdin))
  try stay.serve catch problem =>
    IO.eprintln problem
    (← IO.getStderr).flush
    IO.Process.forceExit 1

end Stay

end Tex
