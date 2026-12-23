import Tests.Browser.Chrome
import Tests.Browser.Start
import Tests.TexLive

/-!
Runs the tests, one after the other, and builds what they need before that.

    lake test                      all that this computer can run
    lake test -- --texlive         only those that need the complete TeX Live
    lake test -- test-web zip.mjs  only these two

A test is a program in the lakefile whose name starts with `test-`, or a script in `Tests/Server`. Those that need something
which is missing here are left out, and the last lines say so.

Some take long, and only run when someone names them: `test-type1` and `test-tfm`, which read every font in TeX Live, and
`lake exe long-run MINUTES`, where people type in several browsers while the server is killed again and again.
-/

open System (FilePath)

namespace Tests.All

/-- What a test can need besides this project. -/
inductive Need where
  | node
  | chrome
  /-- To read all of its fonts, and to compare what our programs write with what its own do. -/
  | texLive
  /-- To stop the server after every change that it makes on the disk. Only Linux has it. -/
  | strace
deriving BEq

namespace Need

def all : List Need := [node, chrome, texLive, strace]

def name : Need → String
  | node => "Node.js"
  | chrome => "Google Chrome"
  | texLive => "the complete TeX Live"
  | strace => "strace"

private def runs (program : String) : IO Bool :=
  return (← (run program #["--version"]).toBaseIO) matches .ok _

/-- Whether it is missing on this computer. -/
def isMissing : Need → IO Bool
  | node => return !(← runs "node")
  | chrome => return !(← runs (← Browser.Chrome.findProgram))
  | texLive => return !(← isTexLiveComplete)
  | strace => return !(← runs "strace")

end Need

def needsOf (test : String) : Array Need :=
  if test == "push.mjs" then #[.node, .strace]
  else if test.endsWith ".mjs" then #[.node]
  else if ["test-browser", "test-end-to-end"].contains test then #[.chrome]
  else if ["test-bib", "test-biber", "test-bitmaps", "test-commands", "test-dvips", "test-externalize", "test-index", "test-latexmk",
    "test-lost-letters", "test-pdf-read", "test-pdf-write", "test-pygments", "test-shaping", "test-sources", "test-specials",
    "test-stay", "test-svg", "test-templates", "test-tfm", "test-type1", "test-virtual"].contains test then #[.texLive]
  else if test == "test-painting" then #[.chrome, .texLive]
  else #[]

/-- What only helps the tests: an engine that does as its input says, and what the scripts have in common. -/
def helpers : List String := ["test-leantex", "client.mjs", "clone.mjs", "codec.mjs", "edits.mjs", "lib.mjs", "repository.mjs"]

/-- The names of everything that the lakefile describes. -/
def targets : IO (Array String) :=
  return (← IO.FS.lines "lakefile.toml").filterMap fun line =>
    (line.dropPrefix? "name = \"").map (·.dropSuffix "\"" |>.copy)

/-- What only runs when someone names it. -/
def slow : List String := ["test-tfm", "test-type1"]

def tests : IO (Array String) := do
  let scripts := (← FilePath.readDir ("Tests" / "Server")).map (·.fileName) |>.filter (·.endsWith ".mjs")
  return ((← targets).filter (·.startsWith "test-") ++ scripts.qsortOrd).filter (!helpers.contains ·)

/-- Runs a program in this terminal. -/
def launch (program : String) (arguments : Array String := #[]) : IO Unit := do
  let code ← (← IO.Process.spawn { cmd := program, args := arguments }).wait
  unless code == 0 do throw <| .userError s!"{program} failed."

/-- Builds what these tests need, and downloads what is missing. Those that need TeX Live can do without the page, and so without
Emscripten. The others that need something get all that the first start makes, which is still building XeLaTeX when the page is there. -/
def prepare (tests : Array String) : IO Unit := do
  let needs := (tests.map needsOf).filter (!·.isEmpty)
  if needs.any (!·.contains .texLive) then
    launch "lake" (#["build"] ++ (← targets))
    IO.FS.withTempDir fun data => do
      let (typeproof, _) ← Browser.start data
      typeproof.kill
      discard typeproof.wait
  else
    launch "lake" (#["build"] ++ tests)
  unless needs.isEmpty do launch "lake" #["exe", "latex-format"]
  launch "lake" #["exe", "fetch-references"]

/-- Keeps a Mac from going to sleep before the tests are over. A test that is waiting then has waited too long when it wakes up. -/
def stayAwake : IO Unit := do
  if System.Platform.isOSX then
    discard <| IO.Process.spawn { cmd := "caffeinate", args := #["-i", "-w", toString (← IO.Process.getPID)] }

/-- Runs a test and says how it went. If it fails, shows what it wrote. -/
def passes (test : String) : IO Bool := do
  let command := if test.endsWith ".mjs" then #["node", s!"Tests/Server/{test}"] else #[s!".lake/build/bin/{test}"]
  let began ← IO.monoMsNow
  let { exitCode, stdout, .. } ← IO.Process.output {
    cmd := "sh", args := #["-c", "exec \"$@\" 2>&1", "sh"] ++ command, stdin := .null }
  let seconds := ((← IO.monoMsNow) - began + 500) / 1000
  if exitCode == 0 then IO.println s!"ok   {test}, {seconds} s" else IO.println s!"FAIL {test}, {seconds} s\n{stdout}"
  (← IO.getStdout).flush
  return exitCode == 0

end Tests.All

open Tests.All

def main (arguments : List String) : IO UInt32 := do
  let all ← tests
  let usual := all.filter (!slow.contains ·)
  let wanted ← match arguments with
    | [] => pure usual
    | ["--texlive"] => pure (usual.filter fun test => (needsOf test).contains .texLive)
    | names =>
      if let some name := names.find? (!all.contains ·) then
        IO.eprintln s!"There is no test {name}."
        return 2
      pure names.toArray
  let missing ← Need.all.filterM (·.isMissing)
  let (leftOut, chosen) := wanted.partition fun test => (needsOf test).any missing.contains
  stayAwake
  unless chosen.isEmpty do prepare chosen
  -- GitHub's computers stand still for a second or two now and then, and many of these tests measure how long people wait. So a test
  -- that fails there runs once more, and the log has both.
  let tries := if (← IO.getEnv "GITHUB_ACTIONS").isSome then 2 else 1
  let failed ← chosen.filterM fun test => return !(← (List.range tries).anyM fun _ => passes test)
  for need in missing do
    let tests := leftOut.filter fun test => (needsOf test).contains need
    unless tests.isEmpty do IO.println s!"Left out, because {need.name} is not here: {", ".intercalate tests.toList}"
  IO.println <| if failed.isEmpty then "No test failed." else s!"Failed: {", ".intercalate failed.toList}"
  return if failed.isEmpty && (arguments.isEmpty || leftOut.isEmpty) then 0 else 1
