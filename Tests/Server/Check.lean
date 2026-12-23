namespace Tests.Server

/-- Counts failed checks, so one run reports all of them. -/
abbrev Checks := StateRefT Nat IO

def check (name : String) (passed : Bool) : Checks Unit := do
  IO.println s!"{if passed then "ok  " else "FAIL"} {name}"
  unless passed do modify (· + 1)

def checkEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : Checks Unit := do
  check name (actual == expected)
  unless actual == expected do
    IO.println s!"       expected {repr expected}\n       actual   {repr actual}"

/-- Checks again and again, for a few seconds, whether something has happened. -/
def checkSoon (name : String) (happened : IO Bool) : Checks Unit := do
  for _ in [0:200] do
    if ← (try happened catch _ => pure false) then return ← check name true
    IO.sleep 25
  check name false

def checkThrows {α : Type} (name : String) (action : IO α) : Checks Unit := do
  let result ← action.toBaseIO
  check name (result matches .error _)

end Tests.Server
