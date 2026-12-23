import Net.InputFolder
import Net.Sandbox
import Packages.Installer
import Std.Sync.Channel
import Std.Sync.Mutex
import Tex.Orders

/-!
An engine that stays after a pass through a document, so that it can go on from what it knows when the text changes. `Tex.Order`
and `Tex.Report` are what the server and the engine say to each other.

It can only read the folders of the document. What it makes comes through a pipe, and the server puts it where it belongs. So the
server can work in these folders while the engine is there, and nobody who breaks into it can lead the server out of them.
-/

namespace Net

open Compiler (Version)
open System (FilePath)

namespace Engine

/-- What comes through the pipe belongs to the next report that has a number. Until that is here, it is kept aside. -/
private structure Arrivals where
  /-- The files, each with the path where it belongs and the place where it is. -/
  files : Array (String × FilePath) := #[]
  /-- The paths of files that have to go. -/
  gone : Array String := #[]
  /-- How much space the files take. -/
  size : Nat := 0

private def Arrivals.find? (arrivals : Arrivals) (path : String) : Option FilePath := arrivals.files.toList.lookup path

private def Arrivals.discard (arrivals : Arrivals) : IO Unit := do
  for (_, place) in arrivals.files do Store.Disk.remove place

/-- Puts everything where it belongs in a folder. What would be outside of it is left out. -/
private def Arrivals.unpack (arrivals : Arrivals) (folder : FilePath) : IO Unit := do
  let isInside (path : String) : Bool := (path.splitOn "/").all Collab.nameAllowed
  for path in arrivals.gone do
    if isInside path then Store.Disk.remove (folder / path)
  for (path, place) in arrivals.files do
    if isInside path then
      let target := folder / path
      if let some parent := target.parent then IO.FS.createDirAll parent
      IO.FS.rename place target
  arrivals.discard

/-- A page with the latest text. -/
structure Page where
  /-- The number of the order that it has come for. -/
  order : Nat
  /-- The number of the last whole pass. The page takes the place of the one with this number in the PDF of that. -/
  pass : Nat
  number : Nat
  /-- How many errors there are up to its end that the last whole pass did not have. -/
  errors : Nat
  /-- Whether there will be another one in place of the next page, because text has moved from one to the other. -/
  hasMore : Bool
  /-- The page as a PDF of its own, and where everything on it was read. These files are gone once this is handled. -/
  pdf : Option FilePath
  sources : Option FilePath
  /-- Which text of a file it was made from. -/
  versionOf : String → Option Version

/-- Who asks for pages. -/
structure Viewer where
  see : Page → BaseIO Unit
  /-- Each place has its page, or an error has ended the search. The engine can take the next order now. Until there is one, it
  goes on with pages that have to change with those that came. An older engine only says that it is done. -/
  free : BaseIO Unit
  /-- There will be no more pages for this order. `isCut` tells whether some may be missing, because they take too long or because
  the engine has ended. -/
  finish : (isCut : Bool) → BaseIO Unit

/-- Who asks for a whole pass. -/
structure Listener where
  /-- Gets a file that the engine misses, and tells whether it is in a TeX tree now. -/
  answer : String → BaseIO Bool
  /-- Hears how many pages are done. -/
  hear : Nat → BaseIO Unit
  /-- Gets a page that still had to change with others when the pass began. It takes its place in the last whole PDF. -/
  see : Page → BaseIO Unit

/-- A `page` that is under way. -/
private structure Glimpse where
  number : Nat
  /-- When it was ordered, in milliseconds. -/
  began : Nat
  viewer : Viewer
  versionOf : String → Option Version
  /-- Whether the next one can come. -/
  isFree : Bool := false

/-- A `finish` that is under way. -/
private structure Pass where
  number : Nat
  listener : Listener
  versionOf : String → Option Version
  /-- The exit code and the files, or `none` if nothing comes of it. -/
  made : IO.Promise (Option (UInt32 × Arrivals))
  /-- Whether it waits for a file that it misses. -/
  isWaiting : Bool := false

private structure State where
  /-- The next one can come if all of these are free. -/
  glimpses : Array Glimpse := #[]
  pass : Option Pass := none
  /-- Whether the server works in the folders, or waits for that. No `page` starts meanwhile. -/
  isClaimed : Bool := false
  /-- Hears when a `page` can start again. -/
  whenFree : Option (BaseIO Unit) := none
  /-- The texts that have come after the last `finish`. For a `page`, they stand in for files. -/
  texts : Std.HashMap String Version := ∅
  /-- The number of the last pass that has made a PDF. Its pages are those that a `page` takes the place of. -/
  last : Option Nat := none
  /-- Until when a `finish` goes on before the next `page` interrupts it. -/
  rests : Nat := 0
  /-- When it was last heard of, and when someone last looked how much memory it has, in milliseconds. -/
  heard : Nat
  measured : Nat := 0
  hasEnded : Bool := false
  /-- Whether that is as it should be. If not, this may say why. -/
  isDismissed : Bool := false
  problem : Option String := none

end Engine

structure Engine where
  private mk ::
  /-- What it works on, and with what. For anything else, there has to be another one. -/
  version : String
  /-- The files of the project, as it has them. -/
  input : Compiler.InputFolder
  /-- How many packages had been installed when it last read what is in the TeX trees. -/
  packages : IO.Ref Nat
  /-- What it has asked for in vain. It asks for each file only once. -/
  missed : IO.Ref Packages.Missed
  /-- The name of its PDF. -/
  private product : String
  private child : IO.Process.Child Sandbox.pipes
  private limits : Sandbox.Limits
  /-- The folder for what is not in its place yet. -/
  private aside : FilePath
  /-- What is on its way to it. -/
  private orders : Std.CloseableChannel.Sync ByteArray
  private state : Std.Mutex Engine.State
  /-- How many bytes of memory it had when someone last looked. -/
  memory : IO.Ref Nat

namespace Engine

def hasEnded (engine : Engine) : BaseIO Bool :=
  engine.state.atomically (return (← get).hasEnded)

/-- Whether it is of any use. It may be about to end. -/
def isAlive (engine : Engine) : BaseIO Bool := do
  let { hasEnded, isDismissed, problem, .. } ← engine.state.atomically get
  return !hasEnded && !isDismissed && problem.isNone

/-- When it last got an order or worked on one, in milliseconds. -/
def lastUse (engine : Engine) : BaseIO Nat :=
  engine.state.atomically (return (← get).heard)

/-- Ends it. Whatever it works on comes to nothing. -/
def dismiss (engine : Engine) : BaseIO Unit := do
  engine.state.atomically (modify ({ · with isDismissed := true }))
  discard engine.child.kill.toBaseIO

/-- Ends it because something is wrong with it. -/
private def fail (engine : Engine) (problem : String) : BaseIO Unit := do
  engine.state.atomically (modify ({ · with problem := some problem }))
  discard engine.child.kill.toBaseIO

/-! ## Listening to it -/

/-- Takes in a file that follows a report. -/
private partial def receive (engine : Engine) (arrivals : Arrivals) (path : String) (size : Nat) (place : FilePath) :
    IO Arrivals := do
  -- Even an empty file takes a block of the disk.
  let taken := arrivals.size + size + 4096
  if engine.limits.files < taken then
    throw <| .userError s!"it made more than {engine.limits.files / 1048576} MB of files"
  let file ← IO.FS.Handle.mk place .write
  let rec copy (left : Nat) : IO Unit := do
    if left == 0 then return
    let piece ← engine.child.stdout.read (min left 65536).toUSize
    if piece.isEmpty then throw <| .userError "it ended in the middle of a file"
    file.write piece
    copy (left - piece.size)
  copy size
  file.flush
  return { arrivals with files := arrivals.files.push (path, place), size := taken }

/-- Tells the engine something. After its end, nobody reads that any more. -/
private def send (engine : Engine) (order : Tex.Order) (text : ByteArray := .empty) : BaseIO Unit :=
  discard <| engine.orders.trySend ((order.line ++ "\n").toUTF8 ++ text)

/-- Gets a file that the engine misses. Meanwhile, others can have it make pages. -/
private def provide (engine : Engine) (pass : Pass) (name : String) : BaseIO Unit := do
  let note (isWaiting : Bool) : BaseIO Unit := do
    let now ← IO.monoMsNow
    engine.state.atomically <| modify fun state => { state with
      heard := now
      pass := state.pass.map fun last => if last.number == pass.number then { last with isWaiting } else last }
  note true
  let answer : BaseIO Unit := do
    let isInstalled ← pass.listener.answer name
    note false
    engine.send (.answer name isInstalled)
  discard <| BaseIO.asTask (prio := .dedicated) answer

/-- After so many milliseconds, an engine gives up on a `page`, and says `ready` as if all were there. -/
private def patience : Nat := 5000

/-- Handles a report that has a number, with the files that belong to it. -/
private def handle (engine : Engine) (report : Tex.Report) (arrivals : Arrivals) : IO Unit := do
  let now ← IO.monoMsNow
  let { glimpses, pass, last, .. } ← engine.state.atomically <| modifyGet fun state => (state, { state with heard := now })
  let glimpse := glimpses.find? fun { number, .. } => report.order? == some number
  let pass := pass.filter fun { number, .. } => report.order? == some number
  let rest (state : State) (began : Nat) : State := { state with rests := now + (now - began) }
  let endGlimpse : BaseIO Unit := do
    let some { number, began, viewer, isFree, .. } := glimpse | return
    engine.state.atomically <| modify fun state =>
      let state := { state with glimpses := state.glimpses.filter (·.number != number) }
      if isFree then state else rest state began
    viewer.finish (isCut := !isFree && (report matches .dropped _ || began + patience ≤ now))
  match report with
  | .shown order number errors hasMore =>
    let viewer? := (glimpse.map fun { viewer, versionOf, .. } => (viewer.see, versionOf)) <|>
      pass.map fun { listener, versionOf, .. } => (listener.see, versionOf)
    if let (some (see, versionOf), some pass) := (viewer?, last) then
      see {
        order, pass, number, errors, hasMore, versionOf
        pdf := arrivals.find? "page.pdf", sources := arrivals.find? "page.sources" }
  | .free _ =>
    if let some { number, began, viewer, .. } := glimpse then
      let note (last : Glimpse) : Glimpse := { last with isFree := last.isFree || last.number == number }
      engine.state.atomically <| modify fun state => rest { state with glimpses := state.glimpses.map note } began
      viewer.free
  | .ready _ => endGlimpse
  | .done _ code =>
    if let some { number, made, .. } := pass then
      let hasPdf := (arrivals.find? engine.product).isSome
      -- The files have to be in their places before a `page` can start.
      engine.state.atomically <| modify fun state => { state with
        pass := none, last := if hasPdf then some number else state.last, isClaimed := true }
      made.resolve (some (code.toUInt32, arrivals))
      return
  | .dropped _ =>
    endGlimpse
    if let some { made, .. } := pass then
      engine.state.atomically (modify ({ · with pass := none }))
      made.resolve none
  | .progress _ pages => if let some { listener, .. } := pass then listener.hear pages
  | .missing _ name => if let some pass := pass then engine.provide pass name
  | .file .. | .gone _ => return
  arrivals.discard

/-- Listens until the engine ends. `count` numbers the files that have come so far. -/
private partial def listen (engine : Engine) (count : Nat := 0) (arrivals : Arrivals := {}) : IO Unit := do
  let line ← Sandbox.readLine engine.child.stdout
  if line.isEmpty then return
  match (String.fromUTF8? line).bind fun line => Tex.Report.ofLine? (line.dropSuffix "\n").copy with
  | some (.file path size) =>
    engine.listen (count + 1) (← engine.receive arrivals path size (engine.aside / toString count))
  | some (.gone path) => engine.listen count { arrivals with gone := arrivals.gone.push path }
  | some report =>
    engine.handle report arrivals
    engine.listen count
  | none => engine.listen count arrivals

/-- Passes on what the server has to say. If the engine does not read it, nobody waits for that but this. -/
private def write (engine : Engine) : IO Unit := do
  for piece in engine.orders do
    engine.child.stdin.write piece
    engine.child.stdin.flush

/-- Reads everything, and returns the first of it. -/
private partial def overhear (pipe : IO.FS.Handle) (said : ByteArray := .empty) : IO ByteArray := do
  let piece ← pipe.read 1024
  if piece.isEmpty then return said
  overhear pipe (if said.size < 4096 then said ++ piece else said)

/-- Clears up after its end. `hearEnd` hears what was wrong with it, before anyone who waits for the engine. -/
private def conclude (engine : Engine) (problem : Option String) (said : Task (Except IO.Error ByteArray))
    (hearEnd : Option String → BaseIO Unit) : BaseIO Unit := do
  discard engine.child.kill.toBaseIO
  let exit := match ← engine.child.wait.toBaseIO with
    | .ok code => s!"it ended with code {code}"
    | .error error => toString error
  let said := (String.fromUTF8Lossy (said.get.toOption.getD .empty)).trimAscii.copy
  let last ← engine.state.atomically <| modifyGet fun state =>
    (state, { state with hasEnded := true, glimpses := #[], pass := none, whenFree := none })
  discard engine.orders.close.toBaseIO
  discard (IO.FS.removeDirAll engine.aside).toBaseIO
  let reasons := ((last.problem <|> problem).getD exit) :: if said.isEmpty then [] else [said]
  hearEnd (if last.isDismissed then none else some (": ".intercalate reasons))
  last.pass.forM (·.made.resolve none)
  for { viewer, isFree, .. } in last.glimpses do viewer.finish (isCut := !isFree)
  last.whenFree.forM id

/-- What an engine starts with. -/
structure Setting where
  tool : Sandbox.Tool
  access : Sandbox.Access
  limits : Sandbox.Limits
  args : Array String
  version : String
  input : Compiler.InputFolder
  packages : Nat
  product : String

private def make (setting : Setting) (aside : FilePath) : IO Engine := do
  let { tool, access, limits, args, version, input, packages, product } := setting
  IO.FS.createDirAll aside
  -- Each order has a time limit, but all of them together have none. This is for one that outlives the server.
  let child ← Sandbox.spawn tool access limits (processorTime := 24 * 60 * 60) args
  return {
    version, child, limits, aside, input, product
    packages := ← IO.mkRef packages
    missed := ← IO.mkRef #[]
    orders := ← Std.CloseableChannel.Sync.new
    state := ← Std.Mutex.new { heard := ← IO.monoMsNow }
    memory := ← IO.mkRef 0 }

/-- Starts an engine. `aside` is a new folder for what comes from it. When it has ended, `hearEnd` hears what was wrong with it, if
anything was.

On Linux, a sandbox ends together with the thread that has started it, and not only with the server. So the one that listens to
the engine starts it, too. -/
def start (setting : Setting) (aside : FilePath) (hearEnd : Option String → BaseIO Unit) : IO Engine := do
  let started ← IO.Promise.new
  let live : BaseIO Unit := do
    let made ← (make setting aside).toBaseIO
    started.resolve made
    let .ok engine := made | return
    discard <| IO.asTask (prio := .dedicated) engine.write
    let said ← IO.asTask (prio := .dedicated) (overhear engine.child.stderr)
    let problem ← match ← engine.listen.toBaseIO with
      | .ok () => pure none
      | .error error =>
        -- That is no fault of the engine, and the next one can stay.
        if Store.Disk.isFull error then engine.dismiss
        pure (some (toString error))
    engine.conclude problem said hearEnd
  discard <| BaseIO.asTask (prio := .dedicated) live
  IO.ofExcept (← IO.wait started.result!)

/-! ## Whole passes -/

/-- Waits until no `page` is under way. No other one starts before `release`. No `finish` can be under way. -/
private def claim (engine : Engine) : BaseIO Unit := do
  engine.state.atomically (modify ({ · with isClaimed := true }))
  let isIdle : BaseIO Bool := engine.state.atomically (return (← get).glimpses.isEmpty)
  if ← isIdle then return
  -- It may be at pages that are not urgent. The next pass shows them, too.
  engine.send .stop
  repeat
    if ← isIdle then return
    IO.sleep 2

private def release (engine : Engine) : BaseIO Unit := do
  let whenFree ← engine.state.atomically <| modifyGet fun state =>
    (state.whenFree, { state with isClaimed := false, whenFree := none })
  whenFree.forM id

/-- Makes the input folder have just these files, while the engine does not look. `made` is as in `InputFolder.fill`. -/
def refill (engine : Engine) (sources : Array Compiler.Source) (made : Int) : IO Unit := do
  engine.claim
  try engine.input.fill sources made
  finally engine.release

/-- How a pass has ended. -/
inductive Outcome where
  /-- With the exit code of a process that makes only this pass, with what that would have printed, and with the paths of the files
  that it would have written. -/
  | done (code : UInt32) (printed : ByteArray) (written : Array String)
  /-- It was stopped. -/
  | stopped
  /-- The engine has ended. -/
  | broken

/-- How long the engine may take to stop, in milliseconds. -/
private def longestStop : Nat := 3000

/-- Waits for a pass, and stops it once it is not to go on. Returns whether that was so. -/
private partial def await (engine : Engine) (pass : Pass) (goesOn : BaseIO Bool) (stopped : Option Nat := none) :
    BaseIO Bool := do
  if ← pass.made.isResolved then return stopped.isSome
  IO.sleep 5
  match stopped with
  | none =>
    if ← goesOn then engine.await pass goesOn else
      engine.send .stop
      engine.await pass goesOn (some (← IO.monoMsNow))
  | some since =>
    if since + longestStop < (← IO.monoMsNow) then engine.fail "it did not stop"
    engine.await pass goesOn stopped

/--
Goes through the document once and puts what comes of it into the output folder. Every few milliseconds, `goesOn` says whether that
is still wanted. This blocks, so it belongs on a thread of its own.
-/
def finish (engine : Engine) (number : Nat) (output : FilePath) (listener : Listener) (goesOn : BaseIO Bool) : IO Outcome := do
  let made ← IO.Promise.new
  engine.claim
  let folder ← engine.input.versions.get
  let pass : Pass := { number, listener, versionOf := (folder[·]?), made }
  let isThere ← engine.state.atomically do
    if (← get).hasEnded then return false
    modify ({ · with pass := some pass, texts := ∅, heard := ← IO.monoMsNow })
    return true
  unless isThere do return .broken
  engine.send (.finish number [])
  engine.release
  let isStopped ← engine.await pass goesOn
  match pass.made.result?.get.join with
  | none =>
    if isStopped && !(← engine.hasEnded) then return .stopped
    -- There was no reason to give up.
    engine.fail "it did not finish a pass"
    return .broken
  | some (code, arrivals) =>
    try
      let (terminal, files) := arrivals.files.partition fun (path, _) => path.endsWith ".terminal"
      let printed ← terminal[0]?.elim (pure .empty) fun (_, place) => do
        (← IO.FS.Handle.mk place .read).read engine.limits.output.toUSize
      { arrivals with files := terminal }.discard
      match ← ({ arrivals with files }.unpack output).toBaseIO with
      | .ok () => return .done code printed (files.map (·.1))
      | .error error =>
        engine.fail (toString error)
        return .broken
    finally engine.release

/-! ## Pages -/

/-- What a file has while people type. -/
structure Text where
  path : String
  version : Version
  text : Unit → String

/-- What becomes of an order for pages. -/
inductive Reply where
  | taken
  /-- It can be taken at that time, in milliseconds. If there is none, whoever asks is told. -/
  | later (time : Option Nat)
  /-- This engine cannot make pages, or not before it has gone through the document. -/
  | never

/--
Asks for the pages with some places. The engine looks at the files in the input folder, except for `texts`, which take the place
of some. A file is left out if there is no way to write its name in a line. If the pages cannot be made yet, `whenFree` is told
when to ask again. A pass goes on for at least as long as the last pages took before the next ones interrupt it. If the server
`isBusy`, everything else does, too.
-/
def page (engine : Engine) (number : Nat) (places : List Tex.Place) (texts : Array Text) (isBusy : Bool)
    (viewer : Viewer) (whenFree : BaseIO Unit) : BaseIO Reply := do
  let now ← IO.monoMsNow
  let folder ← engine.input.versions.get
  engine.state.atomically do
    let state ← get
    if state.hasEnded || state.last.isNone then return .never
    if state.isClaimed || state.glimpses.any (!·.isFree) then
      set { state with whenFree := some whenFree }
      return .later none
    if (isBusy || state.pass.isSome) && now < state.rests then return .later state.rests
    let mut seen := state.texts
    let versionIn (texts : Std.HashMap String Version) (path : String) : Option Version :=
      texts[path]? <|> folder[path]?
    for { path, version, text } in texts do
      unless !Tex.Line.fits path || versionIn seen path == some version do
        let bytes := (text ()).toUTF8
        engine.send (.text path bytes.size) bytes
        seen := seen.insert path version
    let versionOf := versionIn seen
    engine.send (.page number (places.filter (Tex.Line.fits ·.path)))
    set { state with texts := seen, glimpses := state.glimpses.push { number, began := now, viewer, versionOf }, heard := now }
    return .taken

/-! ## Looking after it -/

/-- The longest that a `page` may take, in milliseconds. The engine itself should end it much earlier. -/
private def longestPage : Nat := 15000

/-- Ends the engine if an order takes too long. Returns since when it has nothing to do, if that is so. -/
def check (engine : Engine) : BaseIO (Option Nat) := do
  let now ← IO.monoMsNow
  let { glimpses, pass, heard, .. } ← engine.state.atomically get
  if glimpses.any (·.began + longestPage < now) then engine.fail "it did not finish a page"
  if pass.any (!·.isWaiting) && heard + (engine.limits.seconds + 10) * 1000 < now then
    engine.fail "it was silent for too long"
  return if glimpses.isEmpty && pass.isNone then some heard else none

/-- Looks how much memory some engines have, and ends those with too much of it. -/
def measure (engines : Array Engine) : BaseIO Unit := do
  let now ← IO.monoMsNow
  -- What has had nothing to do since the last look has as much as then.
  let engines ← engines.filterM fun engine => engine.state.atomically do
    let { glimpses, pass, heard, measured, .. } ← modifyGet fun state => (state, { state with measured := now })
    return !glimpses.isEmpty || pass.isSome || measured ≤ heard
  if engines.isEmpty then return
  let .ok sizes ← (Sandbox.memoryOf (engines.map (·.child.pid))).toBaseIO | return
  for engine in engines do
    let some size := sizes[engine.child.pid]? | continue
    engine.memory.set size
    if engine.limits.memory < size then engine.fail s!"it used more than {engine.limits.memory / 1048576} MB of memory"

end Engine

end Net
