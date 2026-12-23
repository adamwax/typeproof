import Std.Async
import Std.Time
import Collab.Message

namespace Net

open Std.Async

/-- Runs work that blocks, such as writing to the disk, on a thread of its own. -/
def blocking {α : Type} (work : IO α) : Async α := do
  Async.ofAsyncTask (← IO.asTask (prio := .dedicated) work)

def now : IO Collab.Time :=
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

end Net
