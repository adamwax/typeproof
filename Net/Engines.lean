import Net.Engine
import Store.Notes

/-!
The engines of all documents that people work on. Each takes some hundred megabytes, so they get a part of this computer's memory
and no more. Whoever finds no room there has to wait for whole passes, as if there were no such engines.
-/

namespace Net

open System (FilePath)

namespace Engines

private structure State where
  /-- Each with its number, by the folders of their documents. -/
  engines : Std.HashMap String (Nat × Engine) := ∅
  /-- When the last one for a folder broke, in milliseconds. -/
  broken : Std.HashMap String Nat := ∅
  /-- Whether someone looks after them. -/
  isWatched : Bool := false
  /-- The last number of an engine or an order. -/
  last : Nat := 0

end Engines

structure Engines where
  private mk ::
  /-- How many bytes of memory they may have together. -/
  budget : Nat
  /-- How long one stays that has nothing to do, in milliseconds. -/
  patience : Nat
  private state : Std.Mutex Engines.State

namespace Engines

def new (budget : Nat) (patience : Nat := 10 * 60 * 1000) : BaseIO Engines :=
  return { budget, patience, state := ← Std.Mutex.new {} }

/-- A number that is larger than all before. -/
def next (engines : Engines) : BaseIO Nat :=
  engines.state.atomically <| modifyGet fun state => (state.last + 1, { state with last := state.last + 1 })

/-- The engine that works in a folder. -/
def find? (engines : Engines) (folder : FilePath) : BaseIO (Option Engine) := do
  let some (_, engine) := (← engines.state.atomically get).engines[folder.toString]? | return none
  return if ← engine.isAlive then some engine else none

/-- Ends all engines that work somewhere in a folder. -/
def dismissIn (engines : Engines) (folder : FilePath) : BaseIO Unit := do
  for (path, _, engine) in (← engines.state.atomically get).engines do
    if path.startsWith s!"{folder}/" || path == folder.toString then engine.dismiss

/-- What an engine is taken to need as long as nobody has looked, in bytes. -/
private def usualMemory : Nat := 300 * 1024 * 1024

/-- Those that have worked in the last minute do not make way for others, or all of them would only begin over and over. -/
private def leastStay : Nat := 60000

/-- Takes out an engine that has ended. -/
private def forget (engines : Engines) (folder : String) (number : Nat) : BaseIO Unit :=
  engines.state.atomically <| modify fun state =>
    if state.engines[folder]?.any (·.1 == number) then { state with engines := state.engines.erase folder } else state

/-- Looks after the engines as long as there are any. If they have too much memory, those go that have been idle for longest. -/
private partial def watch (engines : Engines) : BaseIO Unit := do
  IO.sleep 500
  let goesOn ← engines.state.atomically <| modifyGet fun state =>
    let goesOn := !state.engines.isEmpty
    (goesOn, { state with isWatched := goesOn })
  unless goesOn do return
  let all := (← engines.state.atomically get).engines
  Engine.measure (all.valuesArray.map (·.2))
  let mut idle := #[]
  let mut taken := 0
  for (folder, number, engine) in all do
    if ← engine.hasEnded then engines.forget folder number else
      taken := taken + (← engine.memory.get)
      if let some since ← engine.check then idle := idle.push (since, engine)
  let now ← IO.monoMsNow
  for (since, engine) in idle.qsort fun (one, _) (other, _) => one < other do
    if engines.budget < taken || since + engines.patience < now then
      engine.dismiss
      taken := taken - (← engine.memory.get)
  engines.watch

/-- Whether there is room for one more engine. -/
private def hasRoom (engines : Engines) (now : Nat) : BaseIO Bool := do
  let mut taken := usualMemory
  for (_, _, engine) in (← engines.state.atomically get).engines do
    if now < (← engine.lastUse) + leastStay then taken := taken + max usualMemory (← engine.memory.get)
  return taken ≤ engines.budget

/-- The engine that works in a folder. If there is none of this version, one starts, unless there is no room for it or the last one
has broken a moment ago. -/
def provide (engines : Engines) (folder : FilePath) (setting : Engine.Setting) : IO (Option Engine) := do
  if let some engine ← engines.find? folder then
    if engine.version == setting.version && (← engine.packages.get) == setting.packages then return engine
    engine.dismiss
  let now ← IO.monoMsNow
  let isBroken := (← engines.state.atomically get).broken[folder.toString]?.any (now < · + engines.patience)
  if isBroken || !(← engines.hasRoom now) then return none
  let number ← engines.next
  let hearEnd (problem : Option String) : BaseIO Unit := do
    engines.forget folder.toString number
    let some problem := problem | return
    let now ← IO.monoMsNow
    engines.state.atomically <| modify fun state =>
      let others := state.broken.filter fun _ time => now < time + engines.patience
      { state with broken := others.insert folder.toString now }
    Store.note s!"an engine broke in {folder}: {problem}"
  let aside := folder / "aside"
  -- There may be something from a server that was stopped. An engine that is just ending removes its own part, and can be faster.
  discard (IO.FS.removeDirAll aside).toBaseIO
  let engine ← Engine.start setting (aside / toString (← IO.monoNanosNow)) hearEnd
  let isWatched ← engines.state.atomically <| modifyGet fun state =>
    (state.isWatched, { state with engines := state.engines.insert folder.toString (number, engine), isWatched := true })
  unless isWatched do discard <| BaseIO.asTask (prio := .dedicated) engines.watch
  return engine

end Engines

end Net
