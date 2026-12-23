/-! Runs Typeproof for a test. -/

open System (FilePath)

namespace Tests.Browser

abbrev Typeproof := IO.Process.Child { stdout := .piped }

/-- Does what `lake exe start` does, on any free port. Returns the address as well. -/
def start (data : FilePath) : IO (Typeproof × String) := do
  let child ← IO.Process.spawn {
    cmd := (".lake" / "build" / "bin" / "start" : FilePath).toString
    args := #["--data", data.toString, "--port", "0"]
    stdout := .piped
    setsid := true }
  repeat
    let line ← child.stdout.getLine
    if line.isEmpty then break
    if let [_, address] := line.trimAscii.copy.splitOn "Typeproof is running at " then
      return (child, address)
    IO.print line
  throw <| .userError "Typeproof did not start."

end Tests.Browser
