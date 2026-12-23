import Net.ProcessMemory

/-!
Running a program on files from people we do not know. It gets no network, nothing from the server's
environment, and only the files it is given. It is stopped once it takes too much of anything. While it
runs, it can ask the server for something in writing, or tell it something.

The server must not look into a folder as long as such a program can write to it, because a link there could lead anywhere.
-/

namespace Net.Sandbox

open System (FilePath)

/-- A program of the operating system that confines others. -/
inductive Tool where
  /-- `sandbox-exec`, part of macOS. -/
  | seatbelt
  /-- `bwrap`, which Linux distributions package as bubblewrap. -/
  | bubblewrap

def Tool.path : Tool → FilePath
  | .seatbelt => "/usr/bin/sandbox-exec"
  | .bubblewrap => "/usr/bin/bwrap"

def Tool.find? : IO (Option Tool) :=
  [Tool.seatbelt, .bubblewrap].findM? (·.path.pathExists)

/-- All that a program can reach. Paths must be absolute and lead through no symbolic links. -/
structure Access where
  program : FilePath
  /-- Files, and folders with everything in them. -/
  readable : Array FilePath
  /-- The folder that the program starts in and can write to, if there is one. -/
  writable : Option FilePath := none

structure Limits where
  seconds : Nat := 240
  /-- Bytes of memory. -/
  memory : Nat := 2 * 1024 * 1024 * 1024
  /-- Bytes the program may print. -/
  output : Nat := 1024 * 1024
  /-- Bytes in the writable folder. -/
  files : Nat := 256 * 1024 * 1024

inductive Ending where
  | exited (code : UInt32)
  /-- The server did not want to go on. -/
  | stopped
  | tooSlow
  | tooMuchMemory
  | tooMuchOutput
  | tooManyFiles
deriving Repr, BEq

/-- Whether the program came to its own end. -/
def Ending.isExit : Ending → Bool
  | .exited _ => true
  | _ => false

/--
How a program ended that has this exit code. The kernel ends one that goes over the limits it enforces
with SIGXCPU or SIGXFSZ, and 128 is added to the number of a signal.
-/
def Ending.ofCode : UInt32 → Ending
  | 152 => .tooSlow
  | 153 => .tooManyFiles
  | code => .exited code

structure Outcome where
  ending : Ending
  /-- What the program printed, up to the limit. -/
  output : ByteArray
  /-- How long the program waited for answers, in milliseconds. That does not count towards its limit. -/
  waited : Nat

/-- What a program can say to the server, in lines on its standard error. -/
structure Listener where
  /-- What a line starts with if the rest is a question. -/
  question : String
  /-- The line that the program gets on its standard input. -/
  answer : String → BaseIO String
  /-- What a line starts with if the rest is news. -/
  news : String
  hear : String → BaseIO Unit

/-- Tells when the time of a program is over. It stands still while the server works on an answer. -/
private structure Clock where
  deadline : Nat
  /-- How long it has stood still so far, in milliseconds. -/
  waited : Nat := 0
  /-- When it stopped, if it stands still. -/
  stopped : Option Nat := none

private def Clock.isOver (clock : Clock) (now : Nat) : Bool :=
  clock.stopped.isNone && clock.deadline + clock.waited < now

/--
A macOS sandbox profile. Besides its own files a program needs to read `/` itself to start,
`/dev/urandom` for Lean's random numbers, how many processors there are, without which Lean runs no
tasks, and how large a page of memory is, for `getpagesize`. It can change what is in its folder, but not put
something else in the place of that folder. Paths are passed as parameters, so none needs quoting.
-/
private def profile (access : Access) : String :=
  let readable := (List.range access.readable.size).map fun i => s!" (subpath (param \"READABLE{i}\"))"
  "\n".intercalate <| [
    "(version 1)",
    "(deny default)",
    "(allow process-exec (literal (param \"PROGRAM\")))",
    "(allow sysctl-read (sysctl-name \"hw.ncpu\") (sysctl-name \"hw.pagesize\") (sysctl-name \"hw.pagesize_compat\"))",
    s!"(allow file-read* (literal \"/\") (literal \"/dev/urandom\") (literal (param \"PROGRAM\")){String.join readable})"] ++
    if access.writable.isNone then [] else [
      "(allow file-read* (subpath (param \"WRITABLE\")))",
      "(allow file-write-create file-write-data file-write-unlink",
      "  (require-all (subpath (param \"WRITABLE\")) (require-not (literal (param \"WRITABLE\")))))"]

private def confine (access : Access) : Tool → Array String
  | .seatbelt =>
    let readable := access.readable.mapIdx fun i path => #["-D", s!"READABLE{i}={path}"]
    let writable := access.writable.toArray.map fun path => #["-D", s!"WRITABLE={path}"]
    #["-D", s!"PROGRAM={access.program}"] ++ writable.flatten ++ readable.flatten ++ #["-p", profile access]
  | .bubblewrap =>
    let libraries := #["/lib", "/lib64", "/usr/lib", "/usr/lib64"]
    #["--unshare-all", "--die-with-parent", "--cap-drop", "ALL", "--dev", "/dev"] ++
      libraries.flatMap (fun path => #["--ro-bind-try", path, path]) ++
      (access.readable.push access.program).flatMap
        (fun path => #["--ro-bind", path.toString, path.toString]) ++
      access.writable.toArray.flatMap (fun path => #["--bind", path.toString, path.toString]) ++
      -- What is left of the root is in memory, where no limit would count what is written to it.
      #["--remount-ro", "/dev", "--remount-ro", "/"]

/-- A program is reached through pipes only. -/
abbrev pipes : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .piped }

/--
Starts a program. It gets `processorTime` in seconds for all of its life.

The shell sets the limits that the kernel enforces and becomes `env`, which clears what the shell
added to the environment and becomes the sandbox, which becomes the program.
-/
def spawn (tool : Tool) (access : Access) (limits : Limits) (processorTime : Nat) (args : Array String) :
    IO (IO.Process.Child pipes) :=
  let script := "ulimit -c 0 && ulimit -t \"$1\" && ulimit -f \"$2\" && shift 2 && exec \"$@\""
  -- The shell of macOS counts file sizes in units of 1024 bytes. Others follow POSIX.
  let block := if System.Platform.isOSX then 1024 else 512
  IO.Process.spawn {
    toStdioConfig := pipes
    cmd := "/bin/sh"
    args := #["-c", script, "sh", toString processorTime, toString (limits.files / block),
      "/usr/bin/env", "-i", tool.path.toString] ++ confine access tool ++
      #[access.program.toString] ++ args
    cwd := access.writable.getD "/"
    inheritEnv := false
    setsid := true }

/-- The space that a folder takes up. Even an empty file or folder in it takes a block of the disk. -/
private partial def spaceOf (folder : FilePath) : IO Nat := do
  let mut space := 0
  for entry in ← folder.readDir do
    try
      let metadata ← entry.path.symlinkMetadata
      space := space + 4096 + metadata.byteSize.toNat
      if metadata.type == .dir then space := space + (← spaceOf entry.path)
    catch
      | .noFileOrDirectory .. => pure ()
      | error => throw error
  return space

/--
Makes a folder safe to use after a confined program has written to it. Only regular files and folders
stay, and all of them can be read and removed. A link could lead anywhere, and a pipe has no end.
-/
partial def cleanUp (folder : FilePath) : IO Unit := do
  IO.setAccessRights folder { user := { read := true, write := true, execution := true } }
  for entry in ← folder.readDir do
    match (← entry.path.symlinkMetadata).type with
    | .dir => cleanUp entry.path
    | .file => IO.setAccessRights entry.path { user := { read := true, write := true } }
    | _ => IO.FS.removeFile entry.path

/-- Reads until the end or until there is more than `limit`, and tells which it was. -/
partial def readUpTo (pipe : IO.FS.Handle) (limit : Nat) (read : ByteArray := .empty) :
    IO (ByteArray × Bool) := do
  let piece ← pipe.read 65536
  if piece.isEmpty then return (read, false)
  let read := read ++ piece
  if limit < read.size then return (read.extract 0 limit, true)
  readUpTo pipe limit read

/-- Reads a line, or the first part of it if it is longer than any that means something. -/
partial def readLine (pipe : IO.FS.Handle) (line : ByteArray := .empty) : IO ByteArray := do
  -- To read more bytes at once would wait until there are as many.
  let byte ← pipe.read 1
  let line := line ++ byte
  if byte.isEmpty || byte == "\n".toUTF8 || line.size == 4096 then return line
  readLine pipe line

/-- Listens to a program until it ends. Returns what else is on its standard error like `readUpTo`. -/
private partial def listen (errors answers : IO.FS.Handle) (listener : Listener) (clock : IO.Ref Clock)
    (limit : Nat) (read : ByteArray := .empty) : IO (ByteArray × Bool) := do
  let line ← readLine errors
  if line.isEmpty then return (read, false)
  let said (start : String) : Option String :=
    (String.fromUTF8? line).bind (·.dropPrefix? start) |>.map fun words => (words.dropSuffix "\n").copy
  if let some question := said listener.question then
    let stopped ← IO.monoMsNow
    clock.modify ({ · with stopped })
    let answer ← listener.answer question
    let ended ← IO.monoMsNow
    clock.modify fun clock => { clock with waited := clock.waited + (ended - stopped), stopped := none }
    -- The program may have been stopped meanwhile.
    discard <| (do answers.putStrLn answer; answers.flush : IO Unit).toBaseIO
    listen errors answers listener clock limit read
  else if let some news := said listener.news then
    listener.hear news
    listen errors answers listener clock limit read
  else
    let read := read ++ line
    if limit < read.size then return (read.extract 0 limit, true)
    listen errors answers listener clock limit read

/--
Runs a program to its end or to a limit, and cleans up the folder that it could write to. Every few
milliseconds, `goesOn` says whether it may go on. This blocks, so it belongs on a thread of its own.

If the server stops the program while it works on an answer, this does not wait for that work to end.
-/
partial def run (tool : Tool) (access : Access) (limits : Limits) (args : Array String)
    (listener : Listener := { question := "\n", answer := fun _ => return "", news := "\n", hear := fun _ => return })
    (goesOn : BaseIO Bool := return true) : IO Outcome := do
  -- The kernel's limit is for the case that the server ends first.
  let child ← spawn tool access limits (processorTime := 2 * limits.seconds) args
  let clock ← IO.mkRef { deadline := (← IO.monoMsNow) + limits.seconds * 1000 : Clock }
  let printing ← IO.asTask (prio := .dedicated) (readUpTo child.stdout limits.output)
  let listening ← IO.asTask (prio := .dedicated) <|
    listen child.stderr child.stdin listener clock limits.output
  let stop (ending : Ending) : BaseIO Ending := do
    -- This fails if the program has just ended by itself.
    discard child.kill.toBaseIO
    discard child.wait.toBaseIO
    return ending
  let rec watch (nextLook : Nat) : IO Ending := do
    if let some code ← child.tryWait then return .ofCode code
    unless ← goesOn do return ← stop .stopped
    let now ← IO.monoMsNow
    if (← clock.get).isOver now then return ← stop .tooSlow
    for reading in [printing, listening] do
      if (← IO.hasFinished reading) && reading.get matches .ok (_, true) then
        return ← stop .tooMuchOutput
    if now < nextLook then
      IO.sleep 10
      watch nextLook
    else
      if let some folder := access.writable then
        if limits.files < (← spaceOf folder) then return ← stop .tooManyFiles
      if limits.memory < (← memoryOf #[child.pid]).getD child.pid 0 then return ← stop .tooMuchMemory
      watch (now + 500)
  try
    let ending ← try watch 0 catch error => discard <| stop .tooSlow; throw error
    if ending == .stopped then return { ending, output := .empty, waited := 0 }
    let (printed, _) ← IO.ofExcept printing.get
    let (errors, _) ← IO.ofExcept listening.get
    return { ending, output := printed ++ errors, waited := (← clock.get).waited }
  finally access.writable.forM cleanUp

end Net.Sandbox
