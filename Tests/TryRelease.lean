import Tests.Browser.Person
import Tests.Server.Check
import Web.Starter

/-!
Tries a file that `lake exe release` has packed, as someone does who downloads it:

    lake exe try-release FILE             on this computer, with an empty home folder
    lake exe try-release FILE IMAGE...    in a container of each of these systems, such as `debian:13`, where nothing is installed

It unpacks the file, starts Typeproof, and writes a paper in Chrome that needs a package and fonts which are not there at first. If
Typeproof says what to install in the container, it does what it says. Then it starts Typeproof again and looks for the paper. On a
Mac, it treats the file as one that a browser has downloaded.
-/

open System (FilePath)
open Tests.Browser (Chrome Person)
open Tests.Server (Checks check)

namespace Tests.TryRelease

/-- A computer that Typeproof is tried on. The commands in its shell start in the home folder of someone who has just begun to use it. -/
structure Computer where
  /-- What runs a shell with a command, for that person or for whoever looks after the computer. -/
  shell : (isAdministrator : Bool) → Array String

def Computer.spawnArgs (computer : Computer) (command : String) (isAdministrator : Bool := false) : IO.Process.SpawnArgs :=
  let words := computer.shell isAdministrator ++ #[command]
  { cmd := words[0]!, args := words.drop 1 }

/-- Runs a command to its end and returns what it said, with its exit code. -/
def Computer.run (computer : Computer) (command : String) (isAdministrator : Bool := false) : IO (UInt32 × String) := do
  let { exitCode, stdout, stderr } ← IO.Process.output (computer.spawnArgs command isAdministrator)
  return (exitCode, stdout ++ stderr)

def Computer.mustRun (computer : Computer) (command : String) (isAdministrator : Bool := false) : IO Unit := do
  let (code, said) ← computer.run command isAdministrator
  unless code == 0 do throw <| .userError s!"`{command}` failed.\n{said}"

def docker (arguments : Array String) : IO String :=
  return (← IO.Process.run { cmd := "docker", args := arguments }).trimAscii.copy

/-- Uses a new container of a system until the end. It shares the network of this computer, so Chrome can stay outside. -/
def inContainer {α : Type} (image : String) (file : FilePath) (use : Computer → IO α) : IO α := do
  -- Without its privileges, bubblewrap could not make a sandbox in there.
  let container ← docker #["run", "--detach", "--rm", "--init", "--privileged", "--network", "host", image, "sleep", "3600"]
  let computer : Computer := { shell := fun isAdministrator =>
    #["docker", "exec", "--interactive"] ++
      (if isAdministrator then #[] else #["--user", "1000:1000", "--env", "HOME=/home/ada", "--workdir", "/home/ada"]) ++
      #[container, "/bin/sh", "-c"] }
  try
    computer.mustRun "mkdir -p /home/ada && chown 1000:1000 /home/ada" (isAdministrator := true)
    discard <| docker #["cp", file.toString, s!"{container}:/home/ada/typeproof.tar.gz"]
    use computer
  finally discard <| docker #["kill", container]

/-- Uses this computer with a home folder that is empty but for the file. -/
def here {α : Type} (file : FilePath) (use : Computer → IO α) : IO α :=
  IO.FS.withTempDir fun home => do
    IO.FS.writeBinFile (home / "typeproof.tar.gz") (← IO.FS.readBinFile file)
    use { shell := fun _ => #["/usr/bin/env", "-u", "XDG_DATA_HOME", s!"HOME={home}", "/bin/sh", "-c", "cd && eval \"$0\""] }

/-- What came of a start: the address, or else what Typeproof said before it ended. -/
inductive Outcome where
  | running (address : String)
  | ended (said : String)

/-- Shows the next line of what Typeproof says, and returns it. There is no other one if it is empty. -/
def hear (output : IO.FS.Handle) : IO String := do
  let line ← output.getLine
  unless line.isEmpty do
    IO.print s!"     {line}"
    (← IO.getStdout).flush
  return line

/-- Starts Typeproof and shows what it says, as long as it runs. -/
def start (computer : Computer) : IO Outcome := do
  let child ← IO.Process.spawn {
    computer.spawnArgs "echo $$ > process && exec typeproof-*/typeproof --port 0 2>&1" with stdout := .piped }
  let mut said := ""
  repeat
    let line ← hear child.stdout
    if line.isEmpty then break
    said := said ++ line
    if let [_, address] := line.trimAscii.copy.splitOn "Typeproof is running at " then
      discard <| IO.asTask (prio := .dedicated) do
        while !(← hear child.stdout).isEmpty do pure ()
        -- Lean 4.37 can abort if another program ends at the same moment as the one that has started it.
        discard child.wait
      return .running address
  discard child.wait
  return .ended said

def stop (computer : Computer) : IO Unit :=
  computer.mustRun "kill $(cat process) && while kill -0 $(cat process) 2>/dev/null; do sleep 0.1; done"

/-- The commands in what Typeproof says about something that is missing. -/
def commandsIn (said : String) : List String :=
  (said.splitOn "\n").filterMap fun line => (line.dropPrefix? "    ").map (·.copy)

/-- Checks once a second for some minutes whether something has happened. If `problems` says why it will not, there is no use in waiting. -/
def checkWithin (minutes : Nat) (name : String) (happened : IO Bool) (problems : IO (Option String) := pure none) : Checks Unit := do
  for _ in [0:60 * minutes] do
    if ← (try happened catch _ => pure false) then return ← check name true
    IO.sleep 1000
    if let some problems ← (try problems catch _ => pure none) then
      check name false
      return ← IO.println problems
  check name false

/-- What the page lists, if the last compile has ended with errors. While there is another one, it says so instead. -/
def errorsFor (person : Person) : IO (Option String) := do
  let listed ← person.apply "() => document.querySelector('[title=\"Show or hide the problems\"] .is-error') &&
    [...document.querySelectorAll('.log-list .problem')].map((problem) => `     ${problem.innerText.replaceAll('\\n', ' ')}`).join('\\n')"
  return listed.getStr?.toOption

def hasPage (person : Person) : IO Bool := do
  let hasInk ← person.apply "() => {
    const canvas = document.querySelector('.page canvas');
    const { data } = canvas.getContext('2d').getImageData(0, 0, canvas.width, canvas.height / 2);
    for (let i = 0; i < data.length; i += 4) if (data[i] < 128 && data[i + 3] > 127) return true;
    return false;
  }"
  return hasInk == true

def writePaper (chrome : Chrome) : Checks Unit := do
  let ada ← Person.signUp chrome "ada"
  ada.press "Start a project"
  ada.press "Name of the new project"
  ada.type "Our paper"
  ada.press "Create"
  checkWithin 1 "someone starts a project" (return (← ada.source) == Web.Starter.document "Our paper" "ada")
  ada.press "Compile"
  checkWithin 5 "the paper compiles without problems" (ada.reads "No problems") (errorsFor ada)
  checkWithin 1 "and its page is there" (hasPage ada)
  ada.goTo 1
  ada.type "\n\\usepackage{cleveref}"
  ada.goTo 11
  ada.type " \\textbullet"
  ada.press "Compile"
  let hasInstalled : IO Bool :=
    return (← ada.reads "No problems") && (← ada.source).contains "\\textbullet" && !(← ada.reads "Installing")
  checkWithin 10 "a package and fonts that were missing are installed" hasInstalled (errorsFor ada)
  checkWithin 1 "and the page is there again" (hasPage ada)

def findPaper (chrome : Chrome) : Checks Unit := do
  let ada : Person := { name := "ada", chrome }
  ada.press "Name"
  ada.type "ada"
  ada.press "Password"
  ada.type "the password of ada"
  ada.press "Sign in"
  ada.press "Our paper"
  checkWithin 1 "the paper is still there" (return (← ada.source).contains "\\usepackage{cleveref}")

/-- On a Mac, marks what was unpacked as a browser does, and then does what our README says about that. -/
def allowDownload (computer : Computer) : IO Unit := do
  unless (← computer.run "uname").2.startsWith "Darwin" do return
  let some command := (← IO.FS.lines "README.md").find? (·.startsWith "xattr ")
    | throw <| .userError "README.md does not say how to start what a browser has downloaded."
  computer.mustRun s!"xattr -wr com.apple.quarantine '0081;00000000;Safari;' typeproof-* && {command}"

/-- Starts Typeproof for the first time, after installing what it asks for if that may be done here. -/
def startFirst (computer : Computer) (mayInstall : Bool) : IO String := do
  match ← start computer with
  | .running address => return address
  | .ended said =>
    unless mayInstall do throw <| .userError "Typeproof did not start."
    for command in commandsIn said do
      -- A container has no `sudo`, and nobody to say yes. Rocky Linux takes that only from `-y` when it first sees a key.
      IO.println s!"     # {command}"
      let command := (command.replace "sudo " "").replace " install " " install -y "
      computer.mustRun s!"yes | ({command})" (isAdministrator := true)
    let .running address ← start computer | throw <| .userError "Typeproof did not start after everything was installed."
    return address

def tryOn (computer : Computer) (mayInstall : Bool) : Checks Unit := do
  computer.mustRun "tar xzf typeproof.tar.gz"
  allowDownload computer
  let began ← IO.monoMsNow
  let address ← startFirst computer mayInstall
  IO.println s!"     The first start took {((← IO.monoMsNow) - began + 500) / 1000} seconds with everything that was installed for it."
  let failed ← get
  let visit (address : String) (story : Chrome → Checks Unit) (failed : Nat) : IO Nat :=
    Chrome.visiting address fun chrome => do return (← (story chrome).run failed).2
  try set (← visit address writePaper failed) finally stop computer
  let again ← IO.monoMsNow
  let .running address ← start computer | throw <| .userError "Typeproof did not start a second time."
  check "the next start takes a few seconds" ((← IO.monoMsNow) - again < 10000)
  try set (← visit address findPaper (← get)) finally stop computer

end Tests.TryRelease

open Tests.TryRelease

def main (arguments : List String) : IO UInt32 := do
  let file :: images := arguments | IO.eprintln "Usage: lake exe try-release FILE [IMAGE...]"; return 2
  let countFailures (mayInstall : Bool) (computer : Computer) : IO Nat := return (← (tryOn computer mayInstall).run 0).2
  let mut failed := 0
  if images.isEmpty then failed ← here file (countFailures false)
  for image in images do
    IO.println image
    failed := failed + (← inContainer image file (countFailures true))
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
