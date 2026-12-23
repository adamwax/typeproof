namespace WebTests

structure Tally where
  passed : Nat := 0
  failures : Array String := #[]
  random : StdGen := mkStdGen 20261221

abbrev Check := StateT Tally IO

def check (name : String) (holds : Bool) (detail : Unit → String := fun _ => "") : Check Unit :=
  if holds then
    modify fun tally => { tally with passed := tally.passed + 1 }
  else do
    IO.eprintln s!"FAILED {name} {detail ()}"
    modify fun tally => { tally with failures := tally.failures.push name }

def expect {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : Check Unit :=
  check name (actual == expected) fun _ => s!"\n  expected {repr expected}\n  actual   {repr actual}"

/-- A number from `low` to `high`, both included. The sequence is the same on every run. -/
def random (low high : Nat) : Check Nat :=
  modifyGet fun tally =>
    let (value, next) := randNat tally.random low high
    (value, { tally with random := next })

def pick {α : Type} [Inhabited α] (choices : Array α) : Check α := do
  return choices[← random 0 (choices.size - 1)]!

def microseconds (nanoseconds : Nat) : String :=
  s!"{nanoseconds / 1000}.{nanoseconds % 1000 / 100} µs"

/-- Runs `action` and prints the average time over `runs`. -/
def timed {α : Type} (name : String) (runs : Nat) (action : Unit → IO α) : Check α := do
  let started ← IO.monoNanosNow
  let result ← action ()
  let elapsed := (← IO.monoNanosNow) - started
  IO.println s!"  {name}: {microseconds (elapsed / runs)}"
  return result

end WebTests
