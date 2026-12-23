import Store.Notes

/-! What a start says in the terminal while it gets everything ready. -/

namespace Setup

/-- Says how far some work is. In a terminal, each step has one line, which changes as the step goes on. Elsewhere, such as in the log of a
service, there is a new line now and then. -/
structure Progress where
  private mk ::
  private isTerminal : Bool
  /-- The step that was told last, with its whole line, and when that was, in milliseconds. -/
  private last : IO.Ref (Option (String × String × Nat))

namespace Progress

def new : IO Progress :=
  return { isTerminal := ← (← IO.getStdout).isTty, last := ← IO.mkRef none }

/-- How long there is no other line about the same step in a log, in milliseconds. -/
private def calm : Nat := 5000

def tell (progress : Progress) (step : String) (state : String := "") : IO Unit := do
  let line := if state.isEmpty then step else s!"{step}, {state}"
  let now ← IO.monoMsNow
  let last ← progress.last.get
  let isNew := last.all (·.1 != step)
  if last.any (·.2.1 == line) then return
  if progress.isTerminal then
    -- This goes back to the beginning of the line and clears it.
    let start := "\r\x1b[K"
    Store.say <| (if isNew && last.isSome then "\n" else start) ++ line
  else
    unless isNew || last.any fun (_, _, told) => told + calm ≤ now do return
    Store.say s!"{line}\n"
  progress.last.set (step, line, now)

/-- Does some work and says meanwhile for how many seconds it has been going on. -/
def during {α : Type} (progress : Progress) (step : String) (work : IO α) : IO α := do
  let began ← IO.monoMsNow
  let task ← IO.asTask (prio := .dedicated) work
  while !(← IO.hasFinished task) do
    let seconds := ((← IO.monoMsNow) - began) / 1000
    progress.tell step (if seconds = 0 then "" else s!"{seconds} s")
    IO.sleep 100
  IO.ofExcept task.get

/-- Lets whatever is written next start on a line of its own. -/
def finish (progress : Progress) : IO Unit := do
  if progress.isTerminal && (← progress.last.get).isSome then Store.say "\n"
  progress.last.set none

end Progress

end Setup
