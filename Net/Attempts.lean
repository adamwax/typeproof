import Std.Data.HashMap
import Std.Sync.Mutex
import Collab.Message

namespace Net

open Collab (UserId)

/--
Tries to get something secret right, by the name of whoever it belongs to or whoever tries. After five, each
further try has to wait twice as long as the one before, up to a minute.
-/
structure Attempts where
  private mk ::
  /-- How many there were, and when the last one was, on the monotonic clock. -/
  private tried : Std.Mutex (Std.HashMap UserId (Nat × Nat))

namespace Attempts

def new : BaseIO Attempts :=
  return { tried := ← Std.Mutex.new ∅ }

/--
Counts a try before it is checked, so many tries at once count too. If it comes too early, returns how many
seconds are left.
-/
def begin (attempts : Attempts) (user : UserId) : BaseIO (Option Nat) := do
  let now ← IO.monoMsNow
  attempts.tried.atomically <| modifyGet fun tried =>
    let (count, last) := tried[user]?.getD (0, 0)
    let next := if count < 5 then 0 else last + 1000 * min 60 (2 ^ (count - 5))
    if now < next then (some ((next - now + 999) / 1000), tried)
    else (none, tried.insert user (count + 1, now))

def succeeded (attempts : Attempts) (user : UserId) : BaseIO Unit :=
  attempts.tried.atomically <| modify (·.erase user)

/-- Does not count the last try. The ones before it still count, because someone who has one secret of a kind may be
guessing at another. -/
def takeBack (attempts : Attempts) (user : UserId) : BaseIO Unit :=
  attempts.tried.atomically <| modify (·.modify user fun (count, last) => (count - 1, last))

end Attempts

end Net
