import Git.Depot
import Net.Gzip
import Net.Http
import Net.Room

/-!
What `git` gets when it clones, pulls and pushes. It asks for each over HTTP, first for the last commit. Then it asks for
everything that it lacks, or sends what the project lacks.
-/

namespace Net

open Collab
open Git (Depot Fetch FetchAnswer Wire.advertisement Wire.banded Wire.flush)
open Net.Http (Action Response Stream)
open Std.Async
open Std.Http (Request)
open Store (Grant)

/-- The repositories of all projects. -/
structure Clones where
  private mk ::
  private rooms : Rooms
  /-- Only one thread at a time may work on a repository. -/
  private locks : Std.Mutex (Std.HashMap ProjectId (Std.Mutex Unit))

namespace Clones

def new (rooms : Rooms) : BaseIO Clones :=
  return { rooms, locks := ← Std.Mutex.new ∅ }

/-- Works on the repository of a project. -/
private def withDepot {α : Type} (clones : Clones) (project : ProjectId) (work : Depot → IO α) : Async α := blocking do
  let fresh ← Std.Mutex.new ()
  let lock ← clones.locks.atomically <| modifyGet fun locks =>
    match locks[project]? with
    | some lock => (lock, locks)
    | none => (fresh, locks.insert project fresh)
  lock.atomically do
    clones.rooms.mend project
    Depot.within (clones.rooms.folderOf project) work

/-- What `git` asks for or answers has a type of its own. -/
private def respond (kind : String) (body : ByteArray := .empty) : Response :=
  (Response.ofBytes s!"application/x-git-{kind}" body).withHeader (.mk "cache-control") "no-cache"

/-- What everyone can do here. -/
private def usual : List String := ["side-band-64k", "object-format=sha1", "agent=typeproof"]

/-- Says which commit is the last one, after making commits for everything that is in none yet. -/
def offer (clones : Clones) {project : ProjectId} (_grant : Grant project .viewer) : Async Response := do
  let time ← now
  let (head, branch) ← clones.withDepot project (·.catchUp time)
  let abilities := usual ++ ["multi_ack", "multi_ack_detailed", "thin-pack", "shallow", "allow-tip-sha1-in-want",
    "allow-reachable-sha1-in-want"] ++ if head.isSome then [s!"symref=HEAD:refs/heads/{branch}"] else []
  return respond "upload-pack-advertisement" <|
    Wire.advertisement "git-upload-pack" branch head abilities (readsHead := true)

/-- Sends an answer with the pack that belongs to it. If the client can tell the pack from other things, it `isBanded`. -/
private def send (answer : FetchAnswer) (isBanded : Bool) (send : ByteArray → Async Unit) : Async Unit := do
  send answer.lines
  let some { count, pieces } := answer.parcel | return
  let pack (hasher : Store.Sha1.Hasher) (piece : IO ByteArray) : Async Store.Sha1.Hasher := do
    let (hasher, bytes) ← blocking do
      let bytes ← piece
      return (hasher.add bytes, if isBanded then Wire.banded .data bytes else bytes)
    send bytes
    return hasher
  let hasher ← pack {} (return Git.packStart count)
  let hasher ← pieces.foldlM pack hasher
  discard <| pack {} (return hasher.finish)
  if isBanded then send Wire.flush

/-- The largest request for commits. It names some of those that the client has. -/
private def largestFetch : Nat := 4 * 1024 * 1024

/-- The body of a request. `git` packs what is long. -/
private def bodyOf (head : Request.Head) (body : ByteArray) (most : Nat) : Option ByteArray :=
  match (head.headers.get? .contentEncoding).map (·.value) with
  | none => some body
  | some "gzip" | some "x-gzip" => gunzip? body most
  | some _ => none

/-- Gives the client what it lacks. -/
def fetch (clones : Clones) {project : ProjectId} (_grant : Grant project .viewer) (head : Request.Head) : Action :=
  .exchange largestFetch fun body => do
    let refuse (problem : String) : Stream :=
      { response := respond "upload-pack-result", produce := fun send => send (Git.Wire.line s!"ERR {problem}".toUTF8) }
    let some body := bodyOf head body (4 * largestFetch) | return refuse "That request is damaged."
    match Fetch.parse body with
    | .error problem => return refuse problem
    | .ok request =>
      let answer ← clones.withDepot project (·.fetch request)
      let isBanded := request.abilities.contains "side-band-64k"
      return { response := respond "upload-pack-result", produce := Clones.send answer isBanded }

/-- Says which commit a push has to follow. Whatever is in no commit yet does not stand against a push, so none are made. -/
def expect (clones : Clones) {project : ProjectId} (_grant : Grant project .editor) : Async Response := do
  let { head, branch, .. } ← clones.withDepot project fun depot => depot.repository
  return respond "receive-pack-advertisement" <|
    Wire.advertisement "git-receive-pack" branch head (usual ++ ["report-status", "ofs-delta", "delete-refs"])

/-- Takes what someone pushes. -/
def push (clones : Clones) {project : ProjectId} (grant : Grant project .editor) (head : Request.Head) : Action :=
  let answer (result : Option ByteArray) : Response :=
    match result with
    | some result => respond "receive-pack-result" result
    | none => .text "That is not a request of git.\n" .badRequest
  .readBody Git.largestPush (refuse := some fun start => return answer (Git.refuseLarge start)) fun body => do
    let some body := bodyOf head body Git.largestPush | return answer none
    let time ← now
    return answer (← clones.withDepot project (·.receive body grant.user time (clones.rooms.push grant)))

end Clones

end Net
