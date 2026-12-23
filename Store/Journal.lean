import Std.Sync.Mutex
import Collab.Codec
import Store.Batch

namespace Store

open System (FilePath)
open Collab (Codec encode decode)

/--
A value in memory that survives restarts, because every change is on the disk before it takes
effect. Reading it never waits for a change.
-/
structure Journal (State Change : Type) where
  private mk ::
  private step : State → Change → Option State
  private current : IO.Ref State
  private file : Std.Mutex Disk.AppendFile

namespace Journal

variable {State Change : Type} [Codec Change]

/-- The value that the changes in a log lead to. -/
private def replay (path : FilePath) (records : Array ByteArray) (initial : State)
    (step : State → Change → Option State) : IO State := do
  let mut state := initial
  for record in records do
    let some change := decode record | throw (Log.unknown path)
    let some next := step state change
      | throw <| .userError s!"{path} holds a change that does not apply"
    state := next
  return state

/-- Rebuilds the value from the changes in the log at `path`. -/
def openAt (path : FilePath) (initial : State) (step : State → Change → Option State) :
    IO (Journal State Change) := do
  let (file, records) ← Log.openAt path
  try
    let state ← replay path records initial step
    return { step, current := ← IO.mkRef state, file := ← Std.Mutex.new file }
  catch error =>
    file.close
    throw error

/-- The value that a log leads to by now. Another program may have the journal open. -/
def readAt (path : FilePath) (initial : State) (step : State → Change → Option State) : IO State := do
  replay path (Log.scan (← IO.FS.readBinFile path) 0).records initial step

def value (journal : Journal State Change) : BaseIO State :=
  journal.current.get

/-- Makes a change and returns once it is on the disk, or returns `false` if it does not apply or what it `needs` does not
hold. -/
def change (journal : Journal State Change) (change : Change) (needs : State → Bool := fun _ => true) : IO Bool :=
  journal.file.atomically do
    let state ← journal.value
    let some next := if needs state then journal.step state change else none | return false
    (← get).append (Log.encode (encode change))
    journal.current.set next
    return true

/-- What it takes to make changes one after another together with something else, or `none` if one of them does not apply. Nobody else
may make a change until that has happened. -/
def part? (journal : Journal State Change) (changes : Array Change) : BaseIO (Option Batch.Part) := do
  let some next := changes.foldlM journal.step (← journal.value) | return none
  return some {
    log := ← journal.file.atomically get, records := changes.toList.map encode, settle := journal.current.set next }

/-- Closes the log. The journal must not be used again. -/
def close (journal : Journal State Change) : BaseIO Unit :=
  journal.file.atomically do (← get).close

end Journal

end Store
