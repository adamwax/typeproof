import Ps.Start

/-!
# Documents

Every page of a document starts from the state that the prologue has left, so each can be painted by itself, and several at the same time.
-/

namespace Ps

/-- Where documents are painted. -/
structure Studio where
  /-- Finds files. -/
  read : String → IO (Option ByteArray)
  /-- What it has found so far. -/
  supplies : IO.Ref Supplies
  /-- When everything has to be done, by `IO.monoMsNow`. -/
  deadline? : Option Nat := none
  /-- Does something else until a task has ended. -/
  wait : Task Unit → IO Unit := fun task => discard (IO.wait task)

namespace Studio

/-- Works several things out at the same time. `run` gets how many steps it may take. What asks for something from outside starts again once
somebody has looked for that. If waiting for it fails, what has not started yet ends at once. -/
partial def workOut {α β : Type} (studio : Studio) (run : Supplies → Nat → α → Except Need β) (items : Array α) : IO (Array β) := do
  let { supplies, deadline?, .. } := studio
  let supplies ← supplies.get
  /- Whatever these refer to belongs to several threads from then on, and Lean copies an array in there for each change. So they must not refer to
  the studio, which leads to everything that an engine has. -/
  let tasks ← items.mapM fun item => BaseIO.asTask do
    if ← IO.checkCanceled then return run supplies 0 item
    let work ← deadline?.elim (pure mostWork) fun deadline => return min mostWork ((deadline - (← IO.monoMsNow)) * workPerMillisecond)
    return run supplies work item
  try studio.wait (← BaseIO.mapTasks (fun _ => return) tasks.toList)
  catch problem =>
    tasks.forM (IO.cancel ·)
    throw problem
  let results := tasks.map Task.get
  let mut needs := #[]
  let mut unfinished := #[]
  for item in items, result in results do
    if let .error need := result then
      unfinished := unfinished.push item
      if !needs.contains need then needs := needs.push need
  for need in needs do studio.supplies.modify (← need.find studio.read)
  if unfinished.isEmpty then return results.filterMap (·.toOption)
  let mut later := (← studio.workOut run unfinished).toList
  let mut done := #[]
  for result in results do
    match result, later with
    | .ok result, _ => done := done.push result
    | .error _, result :: rest => (done, later) := (done.push result, rest)
    | .error _, [] => pure ()
  return done

/-- Runs the programs that come before the pages of a document. Returns the state that they leave, and what went wrong. -/
def runPrologue (studio : Studio) (programs : Array ByteArray) : IO (Machine × Array String) := do
  let run (supplies : Supplies) (work : Nat) (_ : Unit) : Except Need (Machine × Array String) := do
    let act : M (Array Outcome) := do
      prepare work
      programs.mapM runProgram
    let (outcomes, machine) := match act.run (newMachine usualBox supplies (isInDocument := true)) with
      | .ok outcomes machine => (outcomes, machine)
      | .error _ machine => (#[.refused "it cannot be run"], machine)
    let complaints ← outcomes.filterMapM fun outcome => match outcome with
      | .finished => .ok none
      | .refused reason => .ok (some reason)
      | .wants need => .error need
    return (machine, complaints)
  return (← studio.workOut run #[()])[0]!

/-- Works something out for each page. One that takes a lot of memory gets it, but no other one does then. `run` gets how many steps it may
take and how many bytes it may hold. -/
def forPages {α β : Type} [Inhabited β] (studio : Studio) (run : Supplies → (work memory : Nat) → α → Except Need β) (needsMore : β → Bool)
    (pages : Array α) : IO (Array β) := do
  let run (memory : Nat) (pages : Array α) : IO (Array β) := studio.workOut (run · · memory ·) pages
  (pages.zip (← run (2 ^ 26) pages)).mapM fun (page, result) => do
    if needsMore result then return (← run (2 ^ 30) #[page])[0]! else return result

end Studio

/-- The state in which a page starts, given that which the prologue has left and the page's size in points. -/
def Machine.forPage (prologue : Machine) (width height : Float) (supplies : Supplies) (work memory : Nat) : Machine := { prologue with
  work, around := { prologue.around with supplies }, memory := { prologue.memory with most := memory }
  page := { prologue.page with area := { left := 0, low := 0, right := width * pageUnit, high := height * pageUnit }, notes := #[] } }

end Ps
