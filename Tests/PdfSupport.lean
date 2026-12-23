namespace Tests

/-- Collects failures so that one run reports all of them. -/
structure Report where
  passed : Nat := 0
  failed : Array String := #[]

abbrev TestM := StateT Report IO

def check (name : String) (holds : Bool) (detail : String := "") : TestM Unit := do
  if holds then modify fun report => { report with passed := report.passed + 1 }
  else
    let line := if detail.isEmpty then name else s!"{name}: {detail}"
    IO.println s!"FAIL {line}"
    modify fun report => { report with failed := report.failed.push line }

def runTests (tests : TestM Unit) : IO UInt32 := do
  let ((), report) ← tests.run {}
  IO.println s!"{report.passed} passed, {report.failed.size} failed"
  return if report.failed.isEmpty then 0 else 1

/-- The folder with the tests of Knuth and of e-TeX, which is the first argument if there is one. -/
def referenceFolder (arguments : List String) : IO System.FilePath := do
  let folder : System.FilePath := arguments.headD "references"
  unless ← folder.isDir do
    throw <| .userError s!"There is no folder `{folder}`. `lake exe fetch-references` downloads the files for this test."
  return folder

def run (command : String) (arguments : Array String) (directory : Option System.FilePath := none) :
    IO String := do
  let output ← IO.Process.output { cmd := command, args := arguments, cwd := directory }
  if output.exitCode != 0 then
    throw (.userError s!"{command} exited with {output.exitCode}: {output.stderr}{output.stdout}")
  return output.stdout

private unsafe def isAloneUnsafe (numbers : Array Nat) : Bool := isExclusiveUnsafe numbers

/-- Whether an array can change in its place, because nobody else has it and no other thread can get at it. -/
@[implemented_by isAloneUnsafe]
opaque isAlone (numbers : Array Nat) : Bool

/-- Bytes that look random but are the same on every run. -/
def noise (seed count : Nat) : ByteArray := Id.run do
  let mut state := seed.toUInt64 * 0x9e3779b97f4a7c15 + 1
  let mut bytes := ByteArray.emptyWithCapacity count
  for _ in [0:count] do
    state := state ^^^ (state <<< 13)
    state := state ^^^ (state >>> 7)
    state := state ^^^ (state <<< 17)
    bytes := bytes.push (state >>> 32).toUInt8
  return bytes

end Tests
