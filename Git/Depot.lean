import Git.Fetching
import Git.History
import Git.Receiving
import Store.Journal

/-!
The repository of a project on the disk. A file has all objects, one after another, as the entries of a pack. It only
grows. A log says which objects there are and which commit is the last one, and what is not in the log yet does not count.
-/

namespace Git

open Store
open System (FilePath)

/-- A repository that is open. Only one thread at a time may use it. -/
structure Depot where
  private mk ::
  private folder : ProjectFolder
  private log : Journal Repository Addition

namespace Depot

private def objects (folder : ProjectFolder) : FilePath := folder.git / "objects"

def openAt (folder : ProjectFolder) : IO Depot := do
  unless ← folder.git.pathExists do
    IO.FS.createDir folder.git
    Store.Disk.syncPath folder.path
  return { folder, log := ← Journal.openAt (folder.git / "log") {} Repository.add }

def close (depot : Depot) : BaseIO Unit :=
  depot.log.close

/-- Opens the repository of a project for `work`. -/
def within {α : Type} (folder : ProjectFolder) (work : Depot → IO α) : IO α := do
  let depot ← openAt folder
  try work depot finally depot.close

def repository (depot : Depot) : BaseIO Repository :=
  depot.log.value

/-- All objects of the repository. -/
def shelf (depot : Depot) : IO Shelf := do
  let { size, objects := known, .. } ← depot.repository
  let path := objects depot.folder
  let entries ← if size == 0 then pure .empty else IO.FS.readBinFile path
  if entries.size < size then throw <| .userError s!"{path} is shorter than {size} bytes"
  -- What follows was written for something that did not happen in the end.
  let entries := if entries.size == size then entries else entries.extract 0 size
  return { folder := depot.folder, entries, objects := known }

/-- Writes what is new on a shelf, except for the first bytes if those are there already. Until the log has it, it does not count. -/
private def store (depot : Depot) (shelf : Shelf) (already : Nat := 0) : IO Unit := do
  if already < shelf.added.size then
    let file ← Disk.AppendFile.openAt (objects depot.folder) (shelf.entries.size + already)
    try file.append (shelf.added.extract already shelf.added.size) finally file.close

/-- Drops objects that the log does not have in the end. -/
private def tidy (depot : Depot) : IO Unit := do
  (← Disk.AppendFile.openAt (objects depot.folder) (← depot.repository).size).close

/-- Keeps what is new. -/
def keep (depot : Depot) (shelf : Shelf) (addition : Addition) : IO Unit := do
  depot.store shelf
  unless ← depot.log.change addition do throw <| .userError "the repository has changed in the meantime"

/-- Makes commits for everything that is in none yet. Returns the last commit and the name of the branch. -/
def catchUp (depot : Depot) (now : Collab.Time) : IO (Option Id × String) := do
  let repository ← depot.repository
  let (addition?, shelf) ← (History.catchUp repository (← TreeLog.readAll depot.folder.tree) now).run (← depot.shelf)
  if let some addition := addition? then depot.keep shelf addition
  let { head, branch, .. } ← depot.repository
  return (head, branch)

/-- Answers someone who wants to have commits. -/
def fetch (depot : Depot) (request : Fetch) : IO FetchAnswer := do
  let some head := (← depot.repository).head | return { lines := Wire.line "ERR This project has no files yet.".toUTF8 }
  (request.answer head).run' (← depot.shelf)

/-- Names a few things, and counts the others. -/
private def listed (names : Array String) : String :=
  let names := (names.extract 0 5).toList ++ if names.size ≤ 5 then [] else [s!"{names.size - 5} more"]
  " and ".intercalate (([", ".intercalate names.dropLast].filter (· != "")) ++ names.getLast?.toList)

/-- Says which files are not here exactly as they are in the commit. -/
private def noteOf (prepared : Prepared) : List String :=
  let { relined, respelled, .. } := prepared
  let lines := if relined.isEmpty then []
    else [s!"Line ends are always LF here, so {listed relined} {if relined.size == 1 then "has" else "have"} changed."]
  let names := if respelled.isEmpty then []
    else [s!"Accented letters in names are always single characters here, so {
      if respelled.size == 1 then "the name of" else "the names of"} {listed respelled} {
      if respelled.size == 1 then "has" else "have"} changed."]
  match relined.size + respelled.size with
  | 0 => []
  | count => lines ++ names ++ [s!"Run `git pull` to get {if count == 1 then "it" else "them"}."]

/--
Takes what someone pushes. `carryOut` does in the project what a push asks for, or says what stands against it. It gets something that
turns what comes of that into what the log of the repository is to have, so that both can get onto the disk in one step. Returns what to
answer, or `none` if this is no push.
-/
def receive (depot : Depot) (body : ByteArray) (user : Collab.UserId) (time : Collab.Time)
    (carryOut : Push → (Pushed → IO Batch.Part) → IO (Except Refusal Unit)) : IO (Option ByteArray) := do
  let some request := PushRequest.parse? body | return none
  if request.commands.isEmpty then return some .empty
  let repository ← depot.repository
  let (chosen, others) := choose repository request.commands
  let others := others.map fun (command, reason) => (command.name, some reason)
  let some (command, branch) := chosen | return request.report others []
  let refuse (refusal : Refusal) : ByteArray :=
    request.report ((command.name, some refusal.reason) :: others) refusal.sentences
  let (outcome, shelf) ← ((prepare repository body request.pack command user time).run.run (← depot.shelf) : IO _)
  match outcome with
  | .error refusal => return refuse refusal
  | .ok prepared =>
    let ((), shelf) ← (prepared.shelve command.new).run shelf
    let keep (pushed : Pushed) : IO Batch.Part := do
      let (addition, all) ← (complete repository pushed command.new branch).run shelf
      depot.store all (already := shelf.added.size)
      let some part ← depot.log.part? #[addition] | throw <| .userError "the repository has changed in the meantime"
      return part
    -- People can go on in the project while the objects are written.
    let result ← match ← (depot.store shelf).toBaseIO with
      | .ok () => carryOut prepared.push keep
      | .error error => .error <$> Refusal.unsaved depot.folder.path error
    match result with
    | .error refusal =>
      for path in prepared.written do Disk.remove path
      depot.tidy
      return refuse refusal
    | .ok () => return request.report ((command.name, none) :: others) (noteOf prepared)

end Depot

end Git
