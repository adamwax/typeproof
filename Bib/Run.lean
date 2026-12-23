import Bib.Style

/-! # A run of the program (§10, §107, §455–§466) -/

namespace Bib

/-- What a run leaves. -/
structure Outcome where
  /-- What goes into the `.blg` file. -/
  log : ByteArray
  /-- What goes into the `.bbl` file. -/
  referenceList : ByteArray
  history : History

/-- §10. `name` is that of the main auxiliary file without its extension, and `bytes` is what the file contains. -/
private def program (name bytes : ByteArray) : BibM Unit := do
  predefineStrings
  let auxName := name ++ ".aux"
  discard <| insert name .text
  discard <| insert auxName .auxFile
  print ["This is BibTeX, Version 0.99e (leanbib)\n"]
  log [s!"Capacity: max_strings={maxStrings}, hash_size={hashSize}, hash_prime={hashPrime}\n"]
  print ["The top-level auxiliary file: ", auxName, "\n"]
  readAuxFile { name := auxName, bytes }
  checkAuxFiles auxName
  if (← get).style?.isSome then runStyle

/-- `1 warning` or `2 warnings`, with the right verb before it. -/
private def thereWere (count : Nat) (what : String) : String :=
  if count == 1 then s!"(There was 1 {what})\n" else s!"(There were {count} {what}s)\n"

/-- §455, §465, §466. Writes the end of the log, and how the run went. -/
private def finish : BibM Unit := do
  let state ← get
  if state.isReading then
    let { name, lineNumber, .. } := state.databases[state.database]?.getD default
    print [s!"Aborted at line {lineNumber} of file ", name, "\n"]
  log [s!"You've used {state.citeCount} {if state.citeCount == 1 then "entry" else "entries"},\n"]
  log [s!"            {state.definitionSize} wiz_defined-function locations,\n"]
  log [s!"            {state.stringCount} strings with {state.characterCount} characters,\n"]
  log [s!"and the built_in function-call counts, {state.executionCounts.sum} in all, are:\n"]
  for (name, _) in builtInFunctions, count in state.executionCounts do log [name, s!" -- {count}\n"]
  match state.history with
  | .spotless => return
  | .warning => print [thereWere state.messageCount "warning"]
  | .error => print [thereWere state.messageCount "error message"]
  | .fatal => print ["(That was a fatal error)\n"]

/-- Makes the reference list that an auxiliary file asks for. `name` is that of the file without its extension. -/
def run (env : Env) (name bytes : ByteArray) : BaseIO Outcome := do
  let (_, state) ← ((program name bytes).run env).run.run {}
  let (_, state) ← (finish.run env).run.run state
  let { log, referenceList, history, .. } := state
  return { log, referenceList, history }

end Bib
