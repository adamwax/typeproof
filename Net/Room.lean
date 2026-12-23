import Std.Data.HashMap
import Std.Sync.Mutex
import Std.Sync.Semaphore
import Biber.Unicode
import Collab
import Git.Push
import Latex.Index
import Net.Basic
import Net.Edition
import Net.Labels
import Net.Preview
import Net.Speller
import Net.WebSocket.Connection
import Pdf.Sources
import Store.Accounts
import Store.CommentLog
import Store.DocumentFile
import Store.Notes
import Store.ProjectFolder
import Store.TreeLog

/-!
The people who work on a project at the same time.

A project that someone has open has a room: a thread that handles everything that happens in it, so
nothing here needs a lock. The thread takes all that is waiting, puts the new edits on the disk with
one sync per file, and only then tells anyone about them. So no edit that a client has seen can be lost.

What a room holds must stay on its own thread. Lean copies a value whenever it changes if another
thread could reach it, and a document's log is long.
-/

namespace Net

open Collab
open Store (AccountChange Accounts Batch.Part Batch.append Batch.finish CommentLog DocumentFile Grant Journal ProjectFolder TreeLog
  randomHex)
open Std.Async
open System (FilePath)

namespace Room

/-- Identifies one client for as long as it is connected. -/
abbrev VisitorId := Nat

private structure Visitor where
  user : UserId
  /-- What it was last told that this person may do. What they may do by now is for the accounts to say. -/
  role : Role
  connection : WebSocket.Connection
  /-- Marks the edits that this client made, so it can find them again after losing its connection. -/
  session : SessionId
  /-- The main file whose PDF the server keeps up to date for this client, and how many minutes its clock is ahead of UTC. -/
  follows : Option (DocId × Option Int) := none
  /-- Whether the last compile has found something that this client hears of once the text has rested. -/
  isUnaware : Bool := false
  /-- The PDF that it has: the main file, and the address. -/
  pdf : Option (DocId × String) := none
  /-- How many pages were on its screen before those of the last pass came. -/
  length : Nat := 0
  /-- The pages that it has in place of some in that PDF, by their numbers. -/
  pages : Std.HashMap Nat FreshPage := ∅
  /-- Since when new pages do not fit into that PDF, in milliseconds. -/
  stuck : Option Nat := none
  /-- What it has asked about words, as long as that may not be answered yet: when it is, and how much work it is. -/
  questions : List (Task Unit × Nat) := []
  /-- Where this person is in the project, as this client shows it. -/
  presence : Presence := {}
  /-- The later somebody has done something with this client, the higher that is. -/
  used : Nat := 0

/-- The pages of a main file that this client has in place of some in the PDF. -/
private def Visitor.pagesOf (visitor : Visitor) (root : DocId) : Array FreshPage :=
  if visitor.pdf.any (·.1 == root) then visitor.pages.valuesArray else #[]

/-- Whether something would disappear from this client's screen with the last PDF of a main file. -/
private def Visitor.loses (visitor : Visitor) (root : DocId) (preview : Preview) : Bool :=
  visitor.pdf.any (·.2 != preview.pdf) && preview.lacks (visitor.pagesOf root)

/-- Whether some of that has not been ordered yet for the last PDF. -/
private def Visitor.awaits (visitor : Visitor) (root : DocId) (preview : Preview) : Bool :=
  visitor.pdf.any (·.2 != preview.pdf) && preview.awaits (visitor.pagesOf root)

/-- Whether new pages can take their places in the PDF of a main file that this client has. If the last one has another number of
pages, most of them would come in the place of another page. -/
private def Visitor.fits (visitor : Visitor) (root : DocId) (preview : Preview) : Bool :=
  visitor.pdf.any fun (shown, pdf) => shown == root && (pdf == preview.pdf || visitor.length == preview.length)

/--
What the log calls a client's session. Clients put their session into the ids of the files they make,
so everyone in the project can see it, and it must not count for anyone else. No user's name has a `/`.
-/
private def sessionOf (user : UserId) (session : SessionId) : SessionId :=
  s!"{user}/{session}"

/-- A file of the project, for downloading. -/
structure File where
  name : String
  content : Compiler.Content
  /-- The one of its text, if it is a text. -/
  revision : Revision := 0

/-- All of a project at one moment. -/
structure Contents where
  tree : FileTree
  /-- The main file, if someone chose one. -/
  root : Option DocId
  /-- In the order of `tree.files`. -/
  files : Array Compiler.Source
  /-- What the project has learned. -/
  words : List String

private abbrev Answer (α : Type) := IO.Promise (Except String α)

private inductive Request where
  | join (id : VisitorId) (user : UserId) (connection : WebSocket.Connection)
  | leave (id : VisitorId)
  | message (id : VisitorId) (message : ClientMessage) (handled : IO.Promise Unit)
  /-- A client has sent a message that asks for more than its role allows. -/
  | refuse (id : VisitorId) (message : ClientMessage) (reason : String) (handled : IO.Promise Unit)
  | addFile (user : UserId) (parent : Option DocId) (name : String) (content : ByteArray)
      (answer : Answer DocId)
  /-- Someone has uploaded something in the place of a file. If both are texts, `edit` is what that changes in the one that the
  file had at a revision. -/
  | replaceFile (user : UserId) (doc : DocId) (content : ByteArray) (edit : Option (Revision × Op)) (answer : Answer DocId)
  | readFile (doc : DocId) (answer : Answer File)
  | readAll (answer : Answer Contents)
  /-- Someone has pushed with `git`. What comes of it gives what the repository is to `keep`. The answer can be what stands against it. -/
  | push (push : Git.Push) (keep : Git.Pushed → IO Batch.Part) (answer : Answer (Except Git.Refusal Unit))
  /-- The compile that is running says something. If that is a PDF, `known` is resolved once people know of it. -/
  | heard (news : Compiler.News) (known : IO.Promise Unit)
  /-- The compile that was running is done. -/
  | compiled (result : Compiler.Result)
  /-- An engine shows a page of a main file for an order. If only its number is there, it has new errors. -/
  | seen (root : DocId) (order number : Nat) (page : Option FreshPage)
  /-- Each place of an order for pages has its page, or an error has ended the search. The engine can take the next one. -/
  | found (root : DocId) (order : Nat)
  /-- An engine is done with an order for pages, or has cut it short because they take too long. -/
  | looked (root : DocId) (order : Nat) (isCut : Bool)
  /-- An engine can take such an order again. -/
  | free
  /-- Something may be due that nobody asks for. -/
  | wake
  /-- Someone may have another role now, or be a new member. -/
  | reassign (user : UserId)
  | expel (user : UserId)
  | rename (name : String)
  /-- Disconnects everyone. The answer comes when the room has let go of all files. -/
  | close (closed : IO.Promise Unit)
deriving Inhabited

/-- What waits for a room that is running. -/
private structure Mailbox where
  /-- The latest is first. -/
  requests : List Request
  arrived : Std.Condvar

end Room

/-- The rooms of the projects that someone has open. -/
structure Rooms where
  private mk ::
  /-- The folder that has one folder for each project. -/
  private folder : FilePath
  private accounts : Journal Accounts AccountChange
  private compiler : Compiler
  private speller : Speller
  /-- Limits how many compiles run at once, in all projects together. -/
  private compileSlots : Std.Semaphore
  /-- When a compile last found no free slot. -/
  private crowded : IO.Ref (Option Nat)
  /-- The compiles that nobody waits for. They can make way for others. -/
  private spare : Std.Mutex (Array (IO.Ref Compiler.Need))
  /-- The last changes that are known without looking at the disk. -/
  private changes : IO.Ref (Std.HashMap ProjectId LastChange)
  private mailboxes : Std.Mutex (Std.HashMap ProjectId Room.Mailbox)
  /-- Held while something is finished during which the server was killed. -/
  private mending : Std.Mutex Unit

def Rooms.new (folder : FilePath) (accounts : Journal Accounts AccountChange) (compiler : Compiler)
    (dictionaries : Packages.Dictionaries) (compilesAtOnce : Nat) : BaseIO Rooms :=
  return {
    folder, accounts, compiler
    speller := ← Speller.new dictionaries
    compileSlots := ← Std.Semaphore.new compilesAtOnce
    crowded := ← IO.mkRef none
    spare := ← Std.Mutex.new #[]
    changes := ← IO.mkRef ∅
    mailboxes := ← Std.Mutex.new ∅
    mending := ← Std.Mutex.new () }

/-- Project ids are made by the server and are safe as file names. -/
def Rooms.folderOf (rooms : Rooms) (project : ProjectId) : ProjectFolder :=
  { path := rooms.folder / project }

/-- Gets the folder of a project ready before anyone opens the files in it: finishes a push during which the server was killed, and
makes the folders that are missing, because many programs leave out empty ones when they copy the data. -/
def Rooms.mend (rooms : Rooms) (project : ProjectId) : IO Unit :=
  rooms.mending.atomically do
    let folder := rooms.folderOf project
    for inner in folder.folders do
      unless ← inner.isDir do IO.FS.createDir inner
    Batch.finish folder.path

namespace Room

private structure LiveDocument where
  document : Document
  file : DocumentFile
  /-- The revision of the last snapshot. -/
  saved : Revision
  /-- Who has it open. -/
  readers : Array VisitorId := #[]

/-- A compile that has not ended yet. -/
private structure Wanted where
  root : DocId
  /-- How many minutes the clock of whoever asked first is ahead of UTC, if that is known. -/
  utcOffset : Option Int
  /-- Who waits for it. Nobody does if the server compiles by itself. -/
  visitors : Array VisitorId := #[]
  need : IO.Ref Compiler.Need
  /-- Whether to forget what earlier compiles have left behind. -/
  startsOver : Bool := false
  /-- Whether the last one who waited for it has stopped it. -/
  isDeclined : Bool := false
  /-- Whether it takes in all of the text. If the server starts it while people type, it only has what they see on the pages, and
  what those have typed who have `rested`. -/
  isWhole : Bool := true
  /-- The sessions that have rested although LaTeX stumbles over what they have typed. Once one of them goes on, nobody needs
  it. -/
  rested : List SessionId := []
  /-- Whether it only has what is on the pages, and what has rested. Then everybody can have the PDF, whatever flaws it has. -/
  isForAll : Bool := false
  /-- When it started, which files there were then, and the paths of those that have changed since. -/
  began : Nat := 0
  files : Std.HashMap DocId PageText := ∅
  changed : Array String := #[]
  /-- What it said last about the package that it waits for, and about how far it is. -/
  installing : Option String := none
  progress : Option Progress := none

private structure State where
  tree : TreeLog
  /-- The main file that someone chose. It may have been deleted since. -/
  root : Option DocId
  visitors : Std.HashMap VisitorId Visitor := ∅
  /-- Where all others think that everyone is who is here, in the order in which they have come. -/
  people : Array (UserId × Presence) := #[]
  /-- The colours of the members, as everyone knows them who is here. -/
  colours : List (UserId × Nat) := []
  /-- How often somebody has moved or written something. -/
  uses : Nat := 0
  documents : Std.HashMap DocId LiveDocument := ∅
  /-- What to send once every edit is in its log. -/
  outgoing : Array (WebSocket.Connection × ByteArray) := #[]
  /-- The first is running. The others are what people wait for. -/
  compiles : Array Wanted := #[]
  /-- The PDFs of the main files that were compiled since the room opened. -/
  editions : Std.HashMap DocId Edition := ∅
  /-- The last of these PDFs, with the pages that are newer. -/
  previews : Std.HashMap DocId Preview := ∅
  /-- The files of pages, each with the time since when nobody has the page any more. -/
  pageFiles : Std.HashMap String (Option Nat) := ∅
  /-- When a `wake` comes, if one is on its way. -/
  wakes : Option Nat := none
  /-- What was written down last about pages. -/
  logged : String := ""
  /-- Names the commands that the last compile found, if there was one. -/
  commands : Option String
  /-- What the project has learned, with the latest word at the end. -/
  words : List String
  /-- What files have that others write about, and at which revision. For a file that nobody has open, it is the last. -/
  indexes : Std.HashMap DocId (Revision × FileIndex) := ∅
  /-- What people say about the text, once anyone has said something. -/
  comments : Option CommentLog
  /-- Where that text is. For a file that nobody has open, some edits can be missing. -/
  places : Whereabouts
  /-- Whether the disk lacks a place that does not follow from the edits. -/
  hasMoved : Bool := false
  /-- Until then, nothing is saved that can wait, because the disk has just failed to. -/
  rests : Nat := 0

/-- Where a room is. -/
private structure Place where
  rooms : Rooms
  project : ProjectId

private def Place.folder (place : Place) : ProjectFolder :=
  place.rooms.folderOf place.project

private def Place.removePages (place : Place) : IO Unit := do
  if ← place.folder.pages.pathExists then IO.FS.removeDirAll place.folder.pages

/--
Hands a request to the room if it is running. If it is not and there is an `opening`, puts the request
into a new mailbox with that signal and returns `true`. The caller then has to start the room.
-/
private def Place.post (place : Place) (request : Request) (opening : Option Std.Condvar := none) :
    BaseIO Bool :=
  place.rooms.mailboxes.atomically do
    match (← get)[place.project]?, opening with
    | some mailbox, _ =>
      modify (·.insert place.project { mailbox with requests := request :: mailbox.requests })
      mailbox.arrived.notifyOne
      return false
    | none, some arrived =>
      modify (·.insert place.project { requests := [request], arrived })
      return true
    | none, none => return false

/--
Takes all requests that wait, once there are any. A room that `mayEnd` does not wait for them: if
there are none, its mailbox goes, and so the next request starts a new room.
-/
private def Place.take (place : Place) (arrived : Std.Condvar) (mayEnd : Bool) :
    BaseIO (Array Request) :=
  let waiting := return ((← get)[place.project]?.map (·.requests)).getD []
  place.rooms.mailboxes.atomicallyOnce arrived (return mayEnd || !(← waiting).isEmpty) do
    let requests ← waiting
    modify fun mailboxes =>
      if requests.isEmpty then mailboxes.erase place.project
      else mailboxes.insert place.project { requests := [], arrived }
    return requests.toArray.reverse

/-- The work of handling requests. A thrown string is a refusal, and is told to whoever asked. -/
private abbrev Work := ExceptT String (ReaderT Place (StateRefT State IO))

private def tellAll (ids : Array VisitorId) (message : ServerMessage) : Work Unit := do
  let bytes := encode message
  let visitors := (← get).visitors
  let connections := ids.filterMap fun id => visitors[id]?.map (·.connection)
  modify fun state => { state with outgoing := state.outgoing ++ connections.map (·, bytes) }

private def tell (id : VisitorId) (message : ServerMessage) : Work Unit :=
  tellAll #[id] message

private def tellEveryone (message : ServerMessage) : Work Unit := do
  tellAll (← get).visitors.keysArray message

private def listed (numbers : Array Nat) : String := ", ".intercalate (numbers.map toString).toList

/-- Writes down what becomes of the pages of a main file, for whoever wants to know what they wait for. -/
private def logPages (root : DocId) (event : String) : Work Unit := do
  let { rooms, project } ← read
  let { tree, logged, .. } ← get
  if rooms.compiler.logsPages && logged != event then
    modify ({ · with logged := event })
    let name := ((← tree.value).path root).getD root
    Store.note s!"{← IO.monoMsNow} {project} {name}: {event}"

/-- Does something with files that may fail, and notes why. -/
private def try? {α : Type} (action : IO α) (problem : String := "") : Work (Option α) := do
  match ← action.toBaseIO with
  | .ok value => return some value
  | .error error =>
    Store.note s!"project {(← read).project}: {problem}{error}"
    return none

/-- How long it takes before anything is saved again that can wait, after that has failed, in milliseconds. -/
private def saveRest : Nat := 10000

/-- Saves something that nobody waits for, and that can be made again from the logs. Returns whether that worked. -/
private def saveSoon (action : IO Unit) : Work Bool := do
  let now ← IO.monoMsNow
  if now < (← get).rests then return false
  let isSaved := (← try? action).isSome
  unless isSaved do modify ({ · with rests := now + saveRest })
  return isSaved

/-- Notes that someone has changed files at some paths of the project. A PDF that was made from them is out of date. -/
private def noteChange (user : UserId) (time : Time) (paths : List String) (isEdit : Bool := false) : Work Unit := do
  let { rooms, project } ← read
  let change := { user, time }
  rooms.changes.modify (·.insert project change)
  unless isEdit do discard <| try? ((rooms.folderOf project).writeLastChange change)
  let now ← IO.monoMsNow
  modify fun state => { state with
    editions := state.editions.map fun _ edition => edition.change paths now
    compiles := state.compiles.modify 0 fun running =>
      { running with changed := running.changed ++ paths.filter (!running.changed.contains ·) } }

private def put (doc : DocId) (live : LiveDocument) : Work Unit :=
  modify fun state => { state with documents := state.documents.insert doc live }

private def nameOf (doc : DocId) : Work String := do
  match (← (← get).tree.value).nodes[doc]? with
  | some { name, kind := .file, .. } => return name
  | _ => throw "That file is not in this project."

/--
Does something with files that nothing else in the room depends on. If it fails, only whoever asked for
it is told, so that one damaged file keeps nobody from the others.
-/
private def attempt {α : Type} (problem : String) (action : IO α) : Work α := do
  let some value ← try? action s!"{problem} " | throw problem
  return value

private def cannotRead (name : String) : String :=
  s!"The server could not read {name}."

private def noRevision : String := "The file has no such revision."

/-- Reads the edits of a document since a revision that is from before the last snapshot. -/
private def readHistory (doc : DocId) (live : LiveDocument) : Work LiveDocument := do
  let problem := s!"The server could not read the history of {← nameOf doc}."
  let live := { live with document := ← attempt problem (live.file.withHistory live.document) }
  put doc live
  return live

/-! ### Who is here -/

/-- Where everyone is who is here, in the order in which they have come. Whoever has several windows is where they have last done
something. -/
private def State.present (state : State) : Array (UserId × Presence) :=
  let visitors := (state.visitors.toArray.qsort (·.1 < ·.1)).map (·.2)
  let last : Std.HashMap UserId Visitor := visitors.foldl (init := ∅) fun last visitor =>
    if last[visitor.user]?.any (visitor.used < ·.used) then last else last.insert visitor.user visitor
  (visitors.foldl (init := (#[], last)) fun (people, last) { user, .. } =>
    match last[user]? with
    | some { presence, .. } => (people.push (user, presence), last.erase user)
    | none => (people, last)).1

/-- Tells some of those who have a file open where the carets of some people are in it. Nobody hears of their own. -/
private def tellCarets (ids : Array VisitorId) (doc : DocId) (people : Array (UserId × Presence)) : Work Unit := do
  let { visitors, .. } ← get
  for (user, presence) in people do
    if let { doc := some other, caret := some caret } := presence then
      if other == doc then
        tellAll (ids.filter fun id => visitors[id]?.any (·.user != user)) (.cursor doc user caret)

/-- Tells everyone who is here and in which file, and whoever has a file open where the carets are in it, as far as they do not know.
A `newcomer` knows nothing yet. -/
private def tellPeople (newcomer : Option VisitorId := none) : Work Unit := do
  let state ← get
  let (before, now) := (state.people, state.present)
  if newcomer.isNone && before == now then return
  modify ({ · with people := now })
  let files (people : Array (UserId × Presence)) := people.map fun (user, { doc, .. }) => (user, doc)
  let message := ServerMessage.people (files now).toList
  if files before != files now then tellEveryone message else newcomer.forM (tell · message)
  let known := Std.HashMap.ofList before.toList
  for (user, presence) in now do
    if known[user]? != some presence then
      if let some doc := presence.doc then
        tellCarets ((state.documents[doc]?.map (·.readers)).getD #[]) doc #[(user, presence)]

/-- Tells everyone which colours the members have, if that has changed. A `newcomer` knows nothing yet. -/
private def tellColours (newcomer : Option VisitorId := none) : Work Unit := do
  let { rooms, project } ← read
  let colours := (← rooms.accounts.value).coloursIn project
  if colours == (← get).colours then newcomer.forM (tell · (.colours colours))
  else
    modify ({ · with colours })
    tellEveryone (.colours colours)

/-- Takes in where somebody says that they are. Others can have changed the text since that revision, or the file can be gone. -/
private def takePlace (id : VisitorId) (doc? : Option DocId) (caret? : Option (Revision × Nat)) : Work Unit := do
  let { tree, documents, .. } ← get
  let { nodes, .. } ← tree.value
  let doc? := doc?.filter fun doc => nodes[doc]?.any (·.kind == .file)
  let caret : Option Nat := do
    let { document, readers, .. } ← documents[← doc?]?
    let (revision, position) ← caret?
    guard (readers.contains id && document.start ≤ revision)
    return min document.text.length <| (document.since revision).foldl (fun position { op, .. } => shift op position .before) position
  modify fun state =>
    let uses := state.uses + 1
    { state with uses, visitors := state.visitors.modify id ({ · with presence := { doc := doc?, caret }, used := uses }) }

/-- Takes everybody's caret along with an edit, by the same rules as the clients. -/
private def moveCarets (doc : DocId) (entry : Entry) : Work Unit :=
  modify fun state =>
    let { author, session, .. } := entry.origin
    let uses := state.uses + 1
    { state with
      uses
      people := state.people.map fun (user, presence) => (user, presence.follow doc entry.op (user == author))
      visitors := state.visitors.map fun _ visitor =>
        let isTheirs := visitor.session == session
        { visitor with
          presence := visitor.presence.follow doc entry.op isTheirs
          used := if isTheirs then uses else visitor.used } }

/-! ### Who hears of comments -/

/-- Those of some clients who may comment. The others hear of no comment at all. -/
private def commenters (ids : Array VisitorId) : Work (Array VisitorId) := do
  let { rooms, project } ← read
  let accounts ← rooms.accounts.value
  let { visitors, .. } ← get
  return ids.filter fun id => visitors[id]?.any fun { user, .. } => (accounts.role? user project).any (·.covers .commenter)

/-- Tells some clients something about a file. Only those who may comment hear what people suggest. -/
private def tellOfFile (ids : Array VisitorId) (message : ServerMessage) : Work Unit := do
  let knowing ← commenters ids
  tellAll knowing message
  let others := ids.filter (!knowing.contains ·)
  unless others.isEmpty do tellAll others message.withoutSuggestions

/-- Tells someone everything that people say, with the file that each comment is in now, if they may know and there is anything. -/
private def tellAllComments (id : VisitorId) : Work Unit := do
  let { comments, places, .. } ← get
  let some log := comments | return
  let discussions ← log.value
  let all := places.all.toList.filterMap fun (id, doc, _) =>
    discussions[id]?.map fun { comment, .. } => (id, some { comment with doc })
  tellAll (← commenters #[id]) (.comments true all)

/-- Tells the clients of someone what their role is now, unless they know. -/
private def tellRole (user : UserId) : Work Unit := do
  let { rooms, project } ← read
  let some role := (← rooms.accounts.value).role? user project | return
  for (id, visitor) in (← get).visitors do
    if visitor.user == user && visitor.role != role then
      modify fun state => { state with visitors := state.visitors.modify id ({ · with role }) }
      tell id (.role role)
      unless visitor.role.covers .commenter do tellAllComments id

/-- Tells some clients what these comments are now, and those who have their file open where they are. -/
private def tellComments (names : Array CommentId) : Work Unit := do
  if names.isEmpty then return
  let { comments, places, documents, visitors, .. } ← get
  let some log := comments | return
  let discussions ← log.value
  let found := places.all.filter fun (id, _) => names.contains id
  let current := found.toList.filterMap fun (id, doc, _) =>
    discussions[id]?.map fun { comment, .. } => (id, some { comment with doc })
  let gone := names.toList.filterMap fun id => if discussions.contains id then none else some (id, none)
  tellAll (← commenters visitors.keysArray) (.comments false (current ++ gone))
  for (id, doc, mark) in found do
    if let (some mark, some live) := (mark, documents[doc]?) then
      tellAll (← commenters live.readers) (.marks doc live.document.revision [(id, mark)])

/-- Tells someone who has just opened a file, or `resumes` it, where all comments in it are. -/
private def tellMarks (id : VisitorId) (doc : DocId) (resumes : Bool) : Work Unit := do
  let { comments, places, documents, .. } ← get
  if comments.isNone && !resumes then return
  let some live := documents[doc]? | return
  let marks := (places.files[doc]?.map (·.marks)).getD #[]
  tellAll (← commenters #[id]) (.marks doc live.document.revision marks.toList)

/-- Does something with the places of the comments. Those that it returns are at a place that does not follow from the edits. -/
private def movePlaces (change : Whereabouts → Discussions → Whereabouts × Array CommentId) : Work Unit := do
  let some log := (← get).comments | return
  let places := (← get).places
  -- While the room holds the places too, they are shared, and would be copied.
  modify ({ · with places := {} })
  let (places, moved) := change places (← log.value)
  modify fun state => { state with places, hasMoved := state.hasMoved || !moved.isEmpty }
  tellComments moved

private def document (doc : DocId) : Work LiveDocument := do
  let name ← nameOf doc
  if let some live := (← get).documents[doc]? then return live
  let folder := (← read).folder
  let upload := folder.upload doc
  if ← upload.pathExists then
    discard <| liftExcept <| ProjectFolder.textOf (← attempt (cannotRead name) (IO.FS.readBinFile upload))
    throw "That file cannot be edited."
  let (document, file) ← attempt (cannotRead name) (DocumentFile.openAt (folder.document doc))
  let live := { document, file, saved := document.start }
  put doc live
  let some places := (← get).places.files[doc]? | return live
  if places.revision = document.revision && places.later.isEmpty then return live
  let live ← if document.start ≤ places.revision then pure live else readHistory doc live
  movePlaces fun all discussions => all.catchUp discussions doc live.document
  return live

/-- A document with its edits since a revision, which may be from before the last snapshot. -/
private def documentSince (doc : DocId) (since : Option Revision) : Work LiveDocument := do
  let live ← document doc
  if since.all (live.document.start ≤ ·) then return live
  readHistory doc live

/-- Tells everyone who has a file open about an edit of it. -/
private def announce (doc : DocId) (revision : Revision) (entry : Entry) (readers : Array VisitorId) :
    Work Unit := do
  let visitors := (← get).visitors
  let (own, others) := readers.partition fun id =>
    visitors[id]?.any (·.session == entry.origin.session)
  -- What a client hears depends only on whether the edit is its own.
  for group in [own, others] do
    if let some visitor := group[0]?.bind (visitors[·]?) then
      tellOfFile group (entry.announce doc revision visitor.session)

/-- Tells everyone about an edit that a document has just accepted, and takes the carets and the comments along with it. -/
private def spread (doc : DocId) (document : Document) (entry : Entry) (readers : Array VisitorId) : Work Unit := do
  announce doc document.revision entry readers
  moveCarets doc entry
  movePlaces fun places discussions => places.edit discussions doc document

/-- Puts an edit that a document has just taken at the end of its log. If that fails, because the disk is full, say, the
document goes back to what is there, and this returns `false`. Nobody has heard of the edit by then. -/
private def keep (doc : DocId) (live : LiveDocument) (entry : Entry) : Work Bool := do
  if (← try? (live.file.add entry)).isSome then return true
  -- Whoever opens a log takes all of it for certain.
  live.file.sync
  live.file.close
  modify fun state => { state with documents := state.documents.erase doc }
  let (document, file) ← DocumentFile.openAt ((← read).folder.document doc)
  put doc { document, file, saved := document.start, readers := live.readers }
  return false

/-- Notes that someone has made an edit of a file. -/
private def noteEdit (doc : DocId) (entry : Entry) : Work Unit := do
  let path := (← (← get).tree.value).path doc
  let { author, time, .. } := entry.origin
  noteChange author time (if entry.op.isNothing then [] else path.toList) (isEdit := true)

/--
Hands a message about a file to its document, and tells everyone what comes of it. A client that
`opens` the file hears about all edits of it from now on.
-/
private def discuss (id : VisitorId) (visitor : Visitor) (message : ClientMessage) (doc : DocId)
    (since : Option Revision := none) (edit : Option Submission := none) (opens := true) (nothing := noRevision) : Work Unit := do
  let { document, file, saved, readers } ← documentSince doc since
  let readers := if opens && !readers.contains id then readers.push id else readers
  let origin := { author := visitor.user, session := visitor.session, time := ← now }
  let excess := edit.bind document.draft.excess?
  -- While the room holds the document too, it is shared, and an edit would copy its whole log.
  modify fun state => { state with documents := state.documents.erase doc }
  let resumes := message matches .resume ..
  let (document, reply) := if excess.isNone then document.receive doc origin message else (document, none)
  let live : LiveDocument := { document, file, saved, readers }
  put doc live
  if let some { messages, entry } := reply then
    if message matches .openDoc _ then tellCarets #[id] doc (← get).people
    for message in messages do tellOfFile #[id] message
    if let some entry := entry then
      if ← keep doc live entry then
        noteEdit doc entry
        spread doc document entry readers
      else if edit.isSome then tell id (.postponed doc)
      else throw s!"The server could not save {← nameOf doc}."
    if resumes then tellCarets #[id] doc (← get).people
    if opens && !(message matches .submit ..) then tellMarks id doc resumes
  else if let some reason := excess then
    tell id (.refused doc reason)
    tellCarets #[id] doc (← get).people
    tellOfFile #[id] (.snapshot doc document.revision document.text.toString document.draft.review)
    tellMarks id doc resumes
  else if opens then
    put doc { live with readers := readers.filter (· != id) }
    tell id (.differs doc)
  else throw nothing

/-- The most edits that somebody can have missed who asks what has changed in a file that they do not have open. They are about to open
it, and that waits until this is worked out. -/
private def mostMissed : Nat := 5000

/-- Tells someone what has changed in a file since a revision. What is not in memory any more is read from the log, but not what was
before, because a file can have a long history. -/
private def tellChangesSince (id : VisitorId) (visitor : Visitor) (doc : DocId) (since : Revision) : Work Unit := do
  let { document, readers, .. } ← document doc
  if !readers.contains id && since + mostMissed < document.revision then throw noRevision
  if document.start ≤ since then discuss id visitor (.readChanges doc since) doc (opens := false)
  else
    let path := (← read).folder.document doc
    let entries? ← attempt s!"The server could not read the history of {← nameOf doc}." (DocumentFile.readSince path since)
    let some entries := entries? | throw noRevision
    tellOfFile #[id] (.changes doc since (Document.combine entries 0 entries.size))

private def noChange : String :=
  "That name is taken or not allowed, or the file or folder is gone."

/-- The paths where one of two trees has a file that the other does not have there. -/
private def difference (before after : FileTree) : List String :=
  let (before, after) := (before.files, after.files)
  let (old, new) := (Std.HashSet.ofList before, Std.HashSet.ofList after)
  (before.filter (!new.contains ·) ++ after.filter (!old.contains ·)).map (·.2)

/-- Checks a new name, and puts letters and their marks together in it, as in what people type. A Mac may keep them apart, and
then two names look the same. -/
private def named (name : String) : Work String := do
  let name := Biber.Unicode.nfc name
  if let some problem := nameProblem? name then throw problem
  return name

/-- Goes on with a change that someone wants, unless it gives something a name or a path that nothing new can have. -/
private def spelled (change : TreeChange) : Work TreeChange := do
  let change ← match change with
    | .create doc node => pure (.create doc { node with name := ← named node.name })
    | .rename doc name => pure (.rename doc (← named name))
    | change => pure change
  let before ← (← get).tree.value
  let problem? := (before.change change).bind fun after =>
    if let .create doc _ := change then before.lengthProblem? after [doc] else before.lengthProblem? after
  if let some problem := problem? then throw problem
  return change

/-- Takes in that a main file was chosen, which is on the disk already. -/
private def takeRoot (root : DocId) : Work Unit := do
  modify ({ · with root := some root })
  tellEveryone (.root root)

private def setRoot (root : DocId) : Work Unit := do
  discard <| nameOf root
  attempt "The server could not save that choice." ((← read).folder.writeRoot root)
  takeRoot root

/-- Tells everyone about changes of the files and folders that have been made. If someone chose a file as the main one, what takes its
place is that too. -/
private def tellChanges (user : UserId) (time : Time) (before : FileTree) (changes : Array TreeChange) : Work Unit := do
  noteChange user time (difference before (← (← get).tree.value))
  for change in changes do
    if let .rename doc _ := change then modify fun state => { state with indexes := state.indexes.erase doc }
    tellEveryone (.treeChanged user change)
    if let .replace old new := change then
      if (← get).root == some old then
        -- The file is in its place already, whether or not this can be saved.
        try setRoot new catch _ => pure ()

private def makeChange (user : UserId) (time : Time) (change : TreeChange) : Work Unit := do
  let tree := (← get).tree
  let before ← tree.value
  unless ← attempt "The server could not save that change." (tree.change { change, made := some (user, time) }) do throw noChange
  tellChanges user time before #[change]

private def changeTree (user : UserId) (change : TreeChange) : Work Unit := do
  let change ← spelled change
  match change with
  | .create doc _ | .replace _ doc =>
    let folder := (← read).folder
    let isUsed := (← DocumentFile.existsAt (folder.document doc)) || (← (folder.upload doc).pathExists)
    if isUsed || !ProjectFolder.idAllowed doc then throw "That file needs another id."
  | _ => pure ()
  makeChange user (← now) change

/-- Adds a word to those that the project has learned, or takes it out again. -/
private def learnWord (word : String) (isLearned : Bool) : Work Unit := do
  unless ProjectFolder.wordAllowed word do throw "A project can only learn words."
  let words := (← get).words
  if words.contains word == isLearned then return
  if isLearned && ProjectFolder.mostWords ≤ words.length then
    throw s!"A project can learn at most {ProjectFolder.mostWords} words."
  let words := if isLearned then words ++ [word] else words.erase word
  attempt "The server could not save the words of this project." ((← read).folder.writeWords words)
  modify ({ · with words })
  tellEveryone (.learnedWords words)

/-! ### What people say -/

/-- The log of what people say, unless the disk does not let it begin. It begins when somebody says something. -/
private def commentLog? : Work (Option CommentLog) := do
  if let some log := (← get).comments then return some log
  let log? ← try? (CommentLog.openAt (← read).folder.comments)
  modify ({ · with comments := log? })
  return log?

/-- Finds the words that a new comment is about. The edits that led to them are on the disk then. -/
private def wordsAt (doc : DocId) (revision : Revision) (span : Span) : Work Excerpt := do
  let live ← documentSince doc (some revision)
  live.file.sync
  let some text := live.document.textAt revision | throw "The file has no such revision."
  unless span.start < span.stop && span.stop ≤ text.length do throw "Select the words that the comment is about."
  if Comment.longest < span.length then
    throw s!"A comment can be about at most {Comment.longest} characters."
  return .of text span

/-- Does something with a comment, and tells everyone who may know. Returns `false` if that cannot be saved. -/
private def comment (user : UserId) (id : DeedId) (name : CommentId) (deed : Deed) : Work Bool := do
  let some log ← commentLog? | return false
  let { rooms, project } ← read
  let isOwner := (← rooms.accounts.value).role? user project == some .owner
  unless ← liftExcept ((← log.value).check user isOwner id name deed) do return true
  let about ← match deed with
    | .start doc revision span _ => wordsAt doc revision span
    | _ => pure default
  let entry := { id, comment := name, user, time := ← now, deed, about }
  let some isDone ← try? (log.change entry) | return false
  unless isDone do throw "That comment has changed meanwhile."
  if let .start doc revision span _ := deed then
    let { document, .. } ← document doc
    modify fun state => { state with places := state.places.start doc document revision name span }
  unless (← log.value).contains name do modify fun state => { state with places := state.places.remove name }
  tellComments #[name]
  return true

/-- Puts on the disk where the comments are. -/
private def saveMarks : Work Unit := do
  if ← saveSoon (CommentLog.writeMarks (← read).folder.marks (← get).places) then modify ({ · with hasMoved := false })

/-! ### Compiling -/

/-- Where clients get a PDF. -/
private def addressOf (pdf : FilePath) : Work String :=
  return s!"/api/projects/{(← read).project}/pdfs/{pdf.fileName.getD ""}"

/-- The name of a file with an address, for the log. -/
private def nameAt (address : String) : String := (address.splitOn "/").getLast!

private def pdfIn? : ServerMessage → Option String
  | .compiled _ _ pdf => pdf
  | .pages pdf _ => some pdf
  | _ => none

/-- Shows the newer pages of a main file to those of some clients who follow it and lack them. They take their places in the PDF
that each of them has. Whoever has one that they do not fit into waits for the next one. They leave out what is in the last PDF as
well, so everybody hears where that is. The last page comes first. So a line that has moved on is on two pages for a moment, and
not on none. -/
private def showPages (root : DocId) (ids : Array VisitorId) : Work Unit := do
  let { previews, visitors, .. } ← get
  let some preview := previews[root]? | return
  for id in ids do
    let some visitor := visitors[id]? | continue
    let some (_, pdf) := visitor.pdf | continue
    if !visitor.follows.any (·.1 == root) then continue
    let missing := preview.ownPages.filter fun page => visitor.pages[page.number]?.all (·.build != page.build)
    if missing.isEmpty then continue
    let missing := missing.qsort (·.number > ·.number)
    let numbers := listed (missing.map (·.number))
    if visitor.fits root preview then
      logPages root s!"client {id} gets page {numbers}"
      for { number, build, .. } in missing do
        tell id (.page pdf number s!"/api/projects/{(← read).project}/pages/{build}.pdf" preview.pdf)
      let pages := missing.foldl (fun pages page => pages.insert page.number page) visitor.pages
      modify fun state => { state with visitors := state.visitors.modify id ({ · with pages }) }
    else logPages root s!"client {id} has a PDF of another length, so page {numbers} would be in the wrong place"

/-- Shows everybody the newer pages of a main file. Until people hear of a PDF, its pages wait for each other. -/
private def showAll (root : DocId) : Work Unit := do
  let { previews, visitors, .. } ← get
  if previews[root]?.any (·.hold.isNone) then showPages root visitors.keysArray

/-- Tells some clients what a compile of a main file has made. Whoever does not have the PDF yet gets its newer pages first. -/
private def present (root : DocId) (ids : Array VisitorId) (message : ServerMessage) : Work Unit := do
  if let some pdf := pdfIn? message then
    let { visitors, previews, .. } ← get
    let late := ids.filter fun id => visitors[id]?.any (·.pdf != some (root, pdf))
    let preview? := previews[root]?.filter (·.pdf == pdf)
    let turn (visitor : Visitor) : Visitor :=
      { visitor with pdf := some (root, pdf), length := (preview?.map (·.length)).getD 0, pages := ∅, stuck := none }
    modify fun state => { state with visitors := late.foldl (·.modify · turn) state.visitors }
    unless late.isEmpty do logPages root s!"client {listed late} gets {nameAt pdf}"
    if preview?.isSome then showPages root late
  tellAll ids message

/-- Tells some clients what came of a compile. After an error that LaTeX cannot get past, the others still have the last PDF on
screen, so these get it, too, unless they would lose something. -/
private def presentOutcome (root : DocId) (ids : Array VisitorId) (outcome : ServerMessage) : Work Unit := do
  let { visitors, previews, .. } ← get
  if let (none, some preview) := (pdfIn? outcome, previews[root]?) then
    let without := ids.filter fun id => visitors[id]?.any fun visitor =>
      visitor.pdf != some (root, preview.pdf) && !visitor.loses root preview
    present root without (.pages preview.pdf preview.isDraft)
  present root ids outcome

/-- How many of the last PDFs are kept, besides those that someone has on screen. -/
private def maxPdfs : Nat := 20

private def removeOldPdfs : Work Unit := do
  let { visitors, editions, previews, .. } ← get
  let inUse := visitors.valuesArray.filterMap (·.pdf.map (·.2)) ++ editions.valuesArray.filterMap (·.outcome.bind pdfIn?) ++
    previews.valuesArray.map (·.pdf)
  let folder := (← read).folder
  let builds := (← folder.pdfs.readDir).filterMap fun entry => entry.fileName.dropSuffix? ".pdf"
  let builds ← builds.mapM fun build => return (build.copy, (← (folder.pdf build.copy).metadata).modified)
  let newestFirst := builds.qsort fun x y => y.2 < x.2
  for (build, _) in newestFirst.extract maxPdfs do
    unless inUse.contains (← addressOf (folder.pdf build)) do
      if ← (folder.sources build).pathExists then IO.FS.removeFile (folder.sources build)
      IO.FS.removeFile (folder.pdf build)

/-- All files of the project, some of them without some edits. -/
private def sourcesOf (tree : FileTree) (without : Std.HashMap DocId (List Placed) := ∅) : Work (Array Compiler.Source) := do
  let folder := (← read).folder
  let documents := (← get).documents
  tree.files.toArray.mapM fun (doc, path) => do
    let upload := folder.upload doc
    if documents[doc]?.isNone && (← upload.pathExists) then
      return { path, content := .file upload, version := { name := doc } }
    let document ← match documents[doc]? with
      | some live => pure live.document
      | none => attempt (cannotRead path) (DocumentFile.read (folder.document doc))
    let whole : Variant := { revision := document.revision }
    let part? : Option (Variant × Text × Op) := do
      let left ← without[doc]?
      let text := Variant.trim { whole with lacks := left.map (·.revision) }
      let (content, missing, _) ← document.read text
      return (text, content, missing)
    let (text, content, missing) := part?.getD (whole, document.text, [])
    return { path, content := .text content.toString, version := { name := doc, text, missing := .pure missing } }

/-- Puts a PDF of a project with the others, and beside it where everything in it was read. -/
private def keepPdf (folder : ProjectFolder) (files : Array Compiler.Source) (made : FilePath) (sources : Option ByteArray) :
    IO FilePath := do
  let build ← randomHex 16
  IO.FS.rename made (folder.pdf build)
  if let some sources := sources.bind Pdf.Sources.decode? then
    let versions : Std.HashMap String Compiler.Version :=
      files.foldl (init := ∅) fun versions { path, version, .. } => versions.insert path version
    Store.Disk.write (folder.sources build) (identify sources (versions[·]?)).encode
  return folder.pdf build

/-- Puts a page with the others, unless it has new errors. It has come for a `change`. Without one, a whole pass has shown it, and
no later PDF lacks anything that is on it. -/
private def keepPage (folder : ProjectFolder) (page : Engine.Page) (change? : Option Preview.Change) : IO (Option FreshPage) := do
  let { pass, number, errors := 0, pdf := some pdf, sources, hasMore, versionOf, .. } := page | return none
  let build ← randomHex 16
  IO.FS.createDirAll folder.pages
  let sources := (← sources.mapM IO.FS.readBinFile).bind Pdf.Sources.decode?
  if let some sources := sources then
    Store.Disk.write (folder.pages / s!"{build}.sources") (identify sources versionOf).encode
  let newer := change?.elim #[] (·.on sources)
  IO.FS.rename pdf (folder.pages / s!"{build}.pdf")
  return some { pass, number, newer, hasMore, build }

/-- Hands a page from an engine to the room. -/
private def Place.see (place : Place) (root : DocId) (change? : Option Preview.Change) (page : Engine.Page) : BaseIO Unit := do
  let kept ← (keepPage place.folder page change?).toBaseIO
  discard <| place.post (.seen root page.order page.number kept.toOption.join)

private def revise (root : DocId) (change : Edition → Edition) : Work Unit :=
  modify fun state => { state with editions := state.editions.insert root (change (state.editions.getD root {})) }

private def revisePreview (root : DocId) (change : Preview → Preview) : Work Unit :=
  modify fun state => { state with previews := state.previews.modify root change }

/-- Everyone who follows a main file and does not wait for a compile. -/
private def followersOf (root : DocId) : Work (Array VisitorId) := do
  let { visitors, compiles, .. } ← get
  return visitors.fold (init := #[]) fun found id visitor =>
    let isWaiting := compiles.any (·.visitors.contains id)
    if visitor.follows.any (·.1 == root) && !isWaiting then found.push id else found

/-- Ends a compile, wherever it is. `set` could get lost while the compile looks. -/
private def _root_.Net.Compiler.cut (need : IO.Ref Compiler.Need) : BaseIO Unit := need.modify fun _ => .nothing

/-- Takes a slot for a compile, if there is a free one. -/
private def _root_.Net.Rooms.takeSlot (rooms : Rooms) : BaseIO Bool := do
  let isFree ← rooms.compileSlots.tryAcquire
  unless isFree do rooms.crowded.set (← IO.monoMsNow)
  return isFree

/-- Whether there were too few slots for all compiles not long ago. -/
private def _root_.Net.Rooms.isCrowded (rooms : Rooms) (now : Nat) : BaseIO Bool :=
  return (← rooms.crowded.get).any (now < · + Edition.patience)

/-- Ends a compile that nobody waits for, if there is one, so that another one can start. -/
private def _root_.Net.Rooms.makeWay (rooms : Rooms) : BaseIO Unit := do
  let other? ← rooms.spare.atomically do
    let all ← get
    set all.pop
    return all.back?
  if let some need := other? then Compiler.cut need

/-- Keeps a compile from making way for others, because someone waits for it, or because it is done. -/
private def _root_.Net.Rooms.keep (rooms : Rooms) (need : IO.Ref Compiler.Need) : BaseIO Unit :=
  rooms.spare.atomically do set (← (← get).filterM fun other => return !(← other.ptrEq need))

/-- Starts compiling the first root file in the queue. The result comes back as a request. If nobody waits for it, there
has to be a slot for it already. -/
private def startCompile : Work Unit := do
  let some wanted := (← get).compiles[0]? | return
  let { root, utcOffset, need, startsOver, visitors, isWhole, rested, .. } := wanted
  let began ← IO.monoMsNow
  let time ← Net.now
  let place ← read
  let { compiler, compileSlots, spare, .. } := place.rooms
  let folder := place.folder
  let { documents, previews, editions, .. } ← get
  let tree ← (← get).tree.value
  let documents := documents.toArray.map fun (doc, live) => (doc, live.document)
  let without := if isWhole then ∅ else previews[root]?.elim ∅ (·.leftOut documents (editions.getD root {}).shows rested)
  let left := without.valuesArray.flatMap (·.toArray)
  logPages root <| s!"a compile starts{if visitors.isEmpty then "" else s!" for client {listed visitors}"}" ++
    if left.isEmpty then "" else s!", without {left.size} edits"
  revise root (·.start startsOver ((left.map (·.origin.time)).toList.min?.map (began + · - time)))
  let prepared ← ExceptT.lift <| ExceptT.run <| show Work _ from do
    let some path := tree.path root | throw "That file is not in this project."
    return (path, ← sourcesOf tree without)
  let files : List (DocId × PageText) := match prepared with
    | .ok (_, sources) => sources.toList.map fun { path, version, .. } => (version.name, { path, made := version.text })
    -- That would go wrong again if nothing changes.
    | .error _ => documents.toList.map fun (doc, document) => (doc, { path := "", made := { revision := document.revision } })
  let changed := without.keysArray.filterMap tree.path
  modify fun state => { state with compiles := state.compiles.set! 0 { wanted with began, files := .ofList files, changed } }
  tellAll (← followersOf root) .compiling
  let tell (news : Compiler.News) : BaseIO Unit := do
    let promise ← IO.Promise.new
    let known := promise.result?
    discard <| place.post (.heard news promise)
    if news matches .pages .. then discard (IO.wait known)
  -- What could not be had is worth another try when someone asks for a compile, but not each time that the server starts one by itself.
  -- While the disk is full, it does so every few seconds.
  let missed ← IO.mkRef (if visitors.isEmpty then (editions.getD root {}).missed else #[])
  let compiler := { compiler with packages := compiler.packages.map (Packages.Installer.remembering · missed) }
  let run : IO Compiler.Result := do
    match prepared with
    | .error reason => return .failed reason
    | .ok (path, files) =>
      try
        compiler.compile (folder.compile root) files path (keepPdf folder files) tell (place.see root none) utcOffset need.get
          startsOver
      catch error =>
        Store.note s!"a compile failed: {error}"
        return if Store.Disk.isFull error then .full else .failed "The server could not compile this project."
  let hasSlot := visitors.isEmpty
  if hasSlot then spare.atomically (modify (·.push need))
  let compile : Async Unit := do
    unless hasSlot do
      unless ← place.rooms.takeSlot do
        place.rooms.makeWay
        await (← compileSlots.acquire)
    let result ← try blocking run finally
      place.rooms.keep need
      compileSlots.release
    discard <| place.post (.compiled { result with missed := ← missed.get })
  discard compile.asTask

/-- Decides how much of the running compile is wanted. One that nobody waits for makes way for the others, and it ends with
the pass in which the text changes. If it is for somebody who has rested, it does not matter what the others type. -/
private def judge : Work Unit := do
  let { compiles, editions, documents, .. } ← get
  let some running := compiles[0]? | return
  let { root, visitors, need, isDeclined, rested, files, .. } := running
  let followers ← followersOf root
  let hasGoneOn := rested.any fun session => files.any fun doc page =>
    documents[doc]?.any fun live => (page.lastEdit? live.document session).isSome
  let judgement : Compiler.Need :=
    if !visitors.isEmpty then .everything
    else if isDeclined || 1 < compiles.size || followers.isEmpty || hasGoneOn then .nothing
    else if rested.isEmpty && editions[root]?.any (·.outdated.isSome) then .thisPass
    else .everything
  -- What was cut may have ended by now.
  need.modify fun old => if old == .nothing then old else judgement

/-- Someone waits no longer for any compile. -/
private def withdraw (id : VisitorId) : Work Unit := do
  let without (wanted : Wanted) : Wanted := { wanted with visitors := wanted.visitors.filter (· != id) }
  modify fun state =>
    let compiles := state.compiles.map without
    { state with compiles := compiles.extract 0 1 ++ (compiles.extract 1).filter (!·.visitors.isEmpty) }

/-- Someone stops all compiles. One that others want goes on. -/
private def decline (id : VisitorId) : Work Unit := do
  if let some running := (← get).compiles[0]? then
    let isDeclined := running.visitors == #[id] && (← followersOf running.root).isEmpty
    modify fun state => { state with compiles := state.compiles.modify 0 ({ · with isDeclined }) }
  withdraw id

/-- Tells someone who waits for the compile that is running how far it is. -/
private def catchUp (id : VisitorId) : Work Unit := do
  let some running := (← get).compiles[0]? | return
  if running.visitors.contains id then
    if running.installing.isSome then tell id (.installing running.installing)
    if let some progress := running.progress then tell id (.progress progress)

/-- Compiles a root file for someone, who then waits for nothing else any more. -/
private def requestCompile (id : VisitorId) (root : DocId) (utcOffset : Option Int) : Work Unit := do
  discard <| nameOf root
  let startsOver := (← get).editions[root]?.any (·.isDubious)
  withdraw id
  let compiles := (← get).compiles
  -- The one that is running may lack the latest changes.
  let isLate ← match compiles[0]? with
    | some running => if running.changed.isEmpty then pure ((← running.need.get) == .nothing) else pure true
    | none => pure false
  let first := if isLate then 1 else 0
  match (compiles.extract first).findIdx? (·.root == root) with
  | some index =>
    let joined := compiles.modify (first + index) fun wanted => { wanted with visitors := wanted.visitors.push id }
    modify ({ · with compiles := joined })
    if let (0, some running) := (first + index, joined[0]?) then (← read).rooms.keep running.need
  | none =>
    let wanted : Wanted := { root, utcOffset, visitors := #[id], need := ← IO.mkRef .everything, startsOver }
    modify ({ · with compiles := compiles.push wanted })
  if compiles.isEmpty then startCompile else catchUp id

/-- Keeps the PDF of a main file up to date for someone from now on. -/
private def follow (id : VisitorId) (root : DocId) (utcOffset : Option Int) : Work Unit := do
  discard <| nameOf root
  modify fun state => { state with
    visitors := state.visitors.modify id ({ · with follows := some (root, utcOffset), isUnaware := false }) }
  let edition := (← get).editions.getD root {}
  let showLast (isEnough : Preview → Bool) : Work Unit := do
    let { previews, visitors, .. } ← get
    let some preview := previews[root]?.filter isEnough | return
    if visitors[id]?.any (·.pdf != some (root, preview.pdf)) then present root #[id] (.pages preview.pdf preview.isDraft)
  match edition.current? with
  | some outcome =>
    withdraw id
    presentOutcome root #[id] outcome
  | none =>
    requestCompile id root utcOffset
    -- Until that is done, the last PDF will do if it has the latest pages.
    showLast fun preview =>
      preview.pass.isSome && preview.hold.isNone && preview.broken.isNone && (preview.isForAll || edition.isGood preview.flaws)

private def unfollow (id : VisitorId) : Work Unit :=
  modify fun state => { state with visitors := state.visitors.modify id ({ · with follows := none }) }

private def tellCommands (ids : Array VisitorId) : Work Unit := do
  if let some name := (← get).commands then
    tellAll ids (.commands s!"/api/projects/{(← read).project}/commands/{name}")

/-- Keeps the commands that a compile found, and tells everyone if they are not the same as before. -/
private def keepCommands (list : ByteArray) : Work Unit := do
  let name := ProjectFolder.nameOfCommands list
  if (← get).commands == some name then return
  attempt "The server could not save the list of commands." ((← read).folder.writeCommands list)
  modify ({ · with commands := some name })
  tellCommands (← get).visitors.keysArray

/-- What others can write about in a file, and the revision at which it is so. -/
private def indexOf (doc : DocId) (path : String) : Work (Revision × FileIndex) := do
  let { indexes, documents, .. } ← get
  let live := documents[doc]?
  if let some index := indexes[doc]? then
    if live.all (·.document.revision == index.1) then return index
  let folder := (← read).folder
  let document ← match live with
    | some { document, .. } => pure document
    | none => attempt (cannotRead path) (DocumentFile.read (folder.document doc))
  let index := (document.revision, Latex.index path document.text.toString)
  modify fun state => { state with indexes := state.indexes.insert doc index }
  return index

private def readIndex (id : VisitorId) (known : List (DocId × Revision)) : Work Unit := do
  let known := Std.HashMap.ofList known
  let files := (← (← get).tree.value).files.filter fun (_, path) => Latex.hasIndex path
  let indexes ← files.filterMapM fun (doc, path) => do
    let (revision, index) ← try indexOf doc path catch _ => return none
    return if known[doc]? == some revision then none else some (doc, revision, index)
  tell id (.index indexes)

/-- How long a compile waits before it goes on after a pass, so that the pages come first that the PDF lacks, in milliseconds. -/
private def longestHold : Nat := 1000

private def hear (news : Compiler.News) (known : IO.Promise Unit) : Work Unit := do
  let { compiles, previews, .. } ← get
  let some running := compiles[0]? | return
  let { root, visitors, began, files, isForAll, .. } := running
  let everyone := visitors ++ (← followersOf root)
  let note (change : Wanted → Wanted) : Work Unit :=
    modify fun state => { state with compiles := state.compiles.modify 0 change }
  match news with
  | .installing installing =>
    note ({ · with installing })
    tellAll everyone (.installing installing)
  | .progress progress =>
    note ({ · with progress })
    let isLong := began + Edition.calm ≤ (← IO.monoMsNow)
    tellAll (if isLong then everyone else visitors) (.progress progress)
  | .pages pdf length isDraft flaws pass =>
    logPages root s!"pass {pass.elim "" toString} has made {pdf.fileName.getD ""} with {length} pages and {flaws} flaws"
    let now ← IO.monoMsNow
    let hold := some (now + longestHold, known)
    let preview : Preview := { pass, pdf := ← addressOf pdf, length, isDraft, flaws, isForAll, files, hold }
    let preview := previews[root]?.elim preview preview.after
    let settle (visitor : Visitor) : Visitor :=
      if visitor.pdf.all (·.1 != root) then visitor else
        let visitor := { visitor with length := visitor.pages.fold (fun length number _ => max length number) visitor.length }
        { visitor with stuck := if visitor.fits root preview then none else visitor.stuck <|> some now }
    modify fun state => { state with
      previews := state.previews.insert root preview, visitors := state.visitors.map fun _ => settle }

/-- Takes in what came of a compile. Whoever waits for it hears of it at once. -/
private def finishCompile (result : Compiler.Result) : Work Unit := do
  let some done := (← get).compiles[0]? | return
  modify fun state => { state with compiles := state.compiles.extract 1 }
  let { root, visitors, files, changed, isDeclined, rested, .. } := done
  let followers ← followersOf root
  let now ← IO.monoMsNow
  let isCut := (← done.need.get) == .nothing
  logPages root s!"the compile has ended after {now - done.began} ms{if isCut then ", because nobody needs it" else ""}"
  if done.installing.isSome || done.progress.isSome then tellAll followers (.installing none)
  if isCut then
    unless isDeclined do revise root (·.abandon now)
    -- It made way for another one just when someone asked for it.
    unless visitors.isEmpty do
      let again := { done with need := ← IO.mkRef .everything, changed := #[], installing := none, progress := none }
      modify fun state => { state with compiles := #[again] ++ state.compiles }
  else
    let outcome := .compiled result.succeeded result.log (← result.pdf.mapM addressOf)
    presentOutcome root visitors outcome
    if result.pdf.isNone && !result.isFull then revisePreview root (·.miss files)
    let preview? := (← get).previews[root]?
    revise root (·.finish result outcome changed now (preview?.bind (·.broken)) (isAwaited := !rested.isEmpty))
    unless visitors.isEmpty do revise root (·.tell)
    -- Nobody should take an error for mended only because the last pass did without it.
    let isUnaware := result.isSettled && (result.pdf.isNone || preview?.all (!·.isBehindPasses))
    let news := followers.map (·, isUnaware) ++ visitors.map (·, false)
    modify fun state => { state with
      visitors := news.foldl (fun all (id, isUnaware) => all.modify id ({ · with isUnaware })) state.visitors }
    removeOldPdfs
    if let some list := result.commands then
      -- After an error that LaTeX cannot get past, the list lacks what comes after it.
      if result.succeeded || result.pdf.isSome || (← get).commands.isNone then
        try keepCommands list catch _ => pure ()
  unless (← get).compiles.any (·.root == root) do
    -- If no pass and no order brings the next page any more, no page has to wait for that.
    revisePreview root fun preview => if preview.order.isSome then preview else preview.releaseAll
    showAll root
  startCompile

/-- Makes sure that the room wakes up by a certain time. -/
private def wakeAt (time : Nat) : Work Unit := do
  unless (← get).wakes.any (· ≤ time) do
    modify ({ · with wakes := some time })
    let place ← read
    let pause := time - (← IO.monoMsNow)
    let wake : Async Unit := do
      sleep (.ofNat pause)
      discard <| place.post .wake
    discard wake.asTask

/-! ### Pages while people type -/

/-- How long someone has a PDF that new pages do not fit into, in milliseconds. Most people are done with a command by then. -/
private def longestStandstill : Nat := 2000

/-- Tells people of the last PDF of a main file who do not have it yet. Whoever waits for the compile hears of it in any case, and
the others unless something would disappear that they have on screen. For them, new pages take their places in the PDF that
they have. If they do not fit into that, everything stands still, so nobody waits for long then. -/
private def publish (root : DocId) : Work Unit := do
  let now ← IO.monoMsNow
  revisePreview root (·.release now)
  let { previews, editions, compiles, visitors, .. } ← get
  let some preview := previews[root]? | return
  let waiting := if preview.hold.isSome then (compiles[0]?.map (·.visitors)).getD #[] else #[]
  let isGood := preview.isForAll || editions[root]?.any (·.isGood preview.flaws)
  let others := (← followersOf root).filter fun id => isGood && visitors[id]?.any fun visitor =>
    !visitor.loses root preview || visitor.stuck.any (· + longestStandstill ≤ now)
  let late := (waiting ++ others).filter fun id => visitors[id]?.any (·.pdf != some (root, preview.pdf))
  present root late (.pages preview.pdf preview.isDraft)
  showPages root visitors.keysArray
  if let some (_, known) := preview.hold then
    known.resolve ()
    revisePreview root ({ · with hold := none })

/-- Takes in a page that an engine has made, and shows it to everyone who follows its document. -/
private def takePage (root : DocId) (order number : Nat) (page : Option FreshPage) : Work Unit := do
  let now ← IO.monoMsNow
  match page with
  | none =>
    logPages root s!"order {order}: page {number} has new errors"
    revisePreview root (·.flaw order number now)
  | some page =>
    modify fun state => { state with pageFiles := state.pageFiles.insert page.build none }
    logPages root s!"order {order}: page {number} after pass {page.pass}{if page.hasMore then " waits for the next one" else ""}"
    if (← get).previews[root]?.any (·.pass.any (· ≤ page.pass)) then
      revisePreview root (·.add order page now)
      showAll root

/-- Takes in that the next order for pages can come. -/
private def freePages (root : DocId) (number : Nat) : Work Unit := do
  let some preview := (← get).previews[root]? | return
  let some order := preview.order.filter (·.number == number) | return
  let now ← IO.monoMsNow
  logPages root s!"order {number} is free after {now - order.began} ms"
  revisePreview root (·.free (isCut := false) now)

/-- Takes in that an engine is done with an order for pages. -/
private def finishPages (root : DocId) (number : Nat) (isCut : Bool) : Work Unit := do
  let some preview := (← get).previews[root]? | return
  let some order := preview.order.filter (·.number == number) | return
  let now ← IO.monoMsNow
  logPages root s!"order {number} has ended after {now - order.began} ms{if isCut then ", and some pages may be missing" else ""}"
  let isCompiling := (← get).compiles.any (·.root == root)
  revisePreview root (·.finish isCut now isCompiling)
  let { previews, visitors, .. } ← get
  -- Before people hear of a PDF, there is an order for each file of which it lacks something that they have seen.
  let isComing := previews[root]?.any fun preview => preview.hold.isSome && visitors.valuesArray.any (·.awaits root preview)
  if order.isWhole && !isComing then publish root else showAll root

/-- Orders the pages of a main file whose text has changed. Returns whether some are still to come. -/
private def orderPages (root : DocId) (preview : Preview) (now : Nat) : Work Bool := do
  if preview.pass.isNone then return false
  if preview.order.any (!·.isFree) then return true
  if let some debt := preview.debt?.filter (now < ·) then
    wakeAt debt
    return true
  let { documents, editions, .. } ← get
  let documents := documents.toArray.map fun (doc, live) => (doc, live.document)
  let time ← Net.now
  let (change?, due?) := preview.change? documents (editions.getD root {}).shows time
  due?.forM fun due => wakeAt (now + (due - time))
  let some change := change? | return preview.order.isSome
  let place ← read
  let some engines := place.rooms.compiler.engines | return false
  let some engine ← engines.find? (place.folder.compile root) | return false
  let number ← engines.next
  let post (request : Request) : BaseIO Unit := discard (place.post request)
  let viewer : Engine.Viewer := {
    see := place.see root (some change)
    free := post (.found root number)
    finish := fun isCut => post (.looked root number isCut) }
  match ← engine.page number change.places change.texts (← place.rooms.isCrowded now) viewer (post .free) with
  | .taken =>
    let places := change.places.map fun { path, position } => s!"{path} at {position}"
    let left := (change.texts.map (·.version.text.lacks.length)).sum
    logPages root <| s!"order {number} for {if places.isEmpty then "what is left" else ", ".intercalate places}" ++
      if left == 0 then "" else s!", without {left} edits"
    revisePreview root (·.start number change now)
    return true
  | .later time =>
    logPages root <| time.elim "an order waits until the engine is free" fun time =>
      s!"an order waits until {time}, so that the pass goes on"
    time.forM wakeAt
    return true
  | .never => return false

/-- Keeps the pages of a main file up to date while someone follows it, and sees to it that people hear of its PDF. -/
private def look (root : DocId) (now : Nat) : Work Unit := do
  let some last := (← get).previews[root]? | return
  let released := last.release now
  if released.waiting.size < last.waiting.size then
    revisePreview root fun _ => released
    showAll root
  let seen := (← get).visitors.valuesArray.flatMap (·.pagesOf root)
  if released.hold.isSome && released.isReady seen then publish root
  let { previews, visitors, .. } ← get
  let some preview := previews[root]? | return
  ((preview.waiting.filterMap (·.limit)).filter (now < ·)).toList.min?.forM wakeAt
  let followers := visitors.valuesArray.filter (·.follows.any (·.1 == root))
  let isComing ← if followers.isEmpty then pure false else orderPages root preview now
  let limit? : Option Nat := match preview.hold with
    | some (deadline, _) => if isComing then deadline else now
    | none => (followers.filterMap (·.stuck)).toList.min?.map (· + longestStandstill)
  let some limit := limit? | return
  if now < limit then wakeAt limit else publish root

/-- How long the files of a page stay that nobody has any more, in milliseconds. A browser may be about to fetch them. -/
private def pageStay : Nat := 10000

/-- Removes the files of pages that others have taken the place of. -/
private def clearPages (now : Nat) : Work Unit := do
  let { pageFiles, visitors, previews, .. } ← get
  let shown := visitors.valuesArray.flatMap (·.pages.valuesArray) ++
    previews.valuesArray.flatMap fun { pages, waiting, .. } => pages ++ waiting.map (·.page)
  let inUse := Std.HashSet.ofArray (shown.map (·.build))
  let folder := (← read).folder.pages
  let mut kept := ∅
  for (build, since?) in pageFiles do
    let since? := if inUse.contains build then none else some (since?.getD now)
    if since?.any (· + pageStay ≤ now) then
      for extension in ["pdf", "sources"] do discard (Store.Disk.remove (folder / s!"{build}.{extension}")).toBaseIO
    else
      since?.forM fun since => wakeAt (since + pageStay)
      kept := kept.insert build since?
  modify ({ · with pageFiles := kept })

/-! ### Compiling without being asked -/

/-- Tells the followers of a main file what came of the last compile if they do not know yet. -/
private def tellNews (root : DocId) (edition : Edition) (now : Nat) : Work Unit := do
  let some outcome := edition.outcome | return
  let { visitors, previews, .. } ← get
  -- Whoever would lose something waits for the next compile, which takes in all that was typed.
  let waits (visitor : Visitor) : Bool :=
    previews[root]?.any fun preview => pdfIn? outcome == preview.pdf && visitor.loses root preview
  let unaware := (← followersOf root).filter fun id => visitors[id]?.any fun visitor => visitor.isUnaware && !waits visitor
  if unaware.isEmpty then return
  if now < edition.told then wakeAt edition.told
  else
    present root unaware outcome
    revise root (·.tell)
    modify fun state => { state with
      visitors := unaware.foldl (fun all id => all.modify id ({ · with isUnaware := false })) state.visitors }

/-- How long a compile that is due waits for an order for pages to be done that came before, in milliseconds. That tells whether
someone is in the middle of a command. If something is on no page until the engine has made the next one, it waits for that, too. -/
private def longestDoubt : Nat := 300

/-- Compiles without being asked if a PDF that someone follows has been out of date for long enough. Everything that people
wait for comes first. -/
private def keepUp (now : Nat) : Work Unit := do
  let { editions, previews, compiles, visitors, documents, .. } ← get
  let tree ← (← get).tree.value
  let place ← read
  let rooms := place.rooms
  let isCrowded ← rooms.isCrowded now
  let time ← Net.now
  let documents := documents.toArray.map fun (doc, live) => (doc, live.document)
  let followed := visitors.valuesArray.filterMap (·.follows)
  let due ← editions.toArray.filterMapM fun (root, edition) => do
    let some (_, utcOffset) := followed.find? (·.1 == root) | return none
    if (tree.path root).isNone then return none
    -- Without an engine that stays, nobody sees anything new before there is another PDF.
    let engine? ← rooms.compiler.engines.bindM (·.find? (place.folder.compile root))
    let preview? := previews[root]?.filter fun preview => preview.pass.isSome && engine?.isSome
    let halts := (preview?.elim [] (·.stumblers documents edition.shows)).map fun (session, last) => (session, now + last - time)
    let pages? : Option Edition.Pages := preview?.map fun preview => {
      halts := halts.map (·.2), hasNews := preview.hasNews documents edition.isAbout edition.shows
      isUrgent := visitors.valuesArray.any fun visitor => visitor.follows.any (·.1 == root) && visitor.stuck.isSome }
    let some due := edition.due? isCrowded pages? | return none
    let order? := (preview?.bind (·.order)).filter (·.began < due)
    let isWhole := (edition.whole? isCrowded pages?).any (· ≤ now)
    let rested := (halts.filter (·.2 + Edition.calm ≤ now)).map (·.1)
    let start (need : IO.Ref Compiler.Need) : Wanted :=
      { root, utcOffset, need, isWhole, rested, startsOver := edition.lacksRoom, isForAll := pages?.isSome }
    let debt := (preview?.bind (·.debt?)).getD 0
    return some (max (max due debt) (order?.elim 0 (·.began + longestDoubt)), start)
  let some (time, start) := (due.qsort (·.1 < ·.1))[0]? | return
  if now < time then wakeAt time
  else match compiles[0]? with
    | none =>
      if ← rooms.takeSlot then
        modify ({ · with compiles := #[start (← IO.mkRef .everything)] })
        startCompile
      else wakeAt (now + Edition.pauses.1)
    | some running =>
      if running.visitors.isEmpty then
        let limit := running.began + (editions.getD running.root {}).limit
        if now < limit then wakeAt limit else Compiler.cut running.need

/-- Does everything that nobody has to ask for. -/
private def attend : Work Unit := do
  judge
  let now ← IO.monoMsNow
  for root in (← get).previews.keys do look root now
  for (root, edition) in (← get).editions do tellNews root edition now
  keepUp now
  clearPages now

/-- How many minutes a clock is ahead of UTC, if that can be. No clock on Earth is a day ahead of it or behind it. -/
private def plausible (utcOffset : Option Int) : Option Int := utcOffset.filter (·.natAbs < 24 * 60)

/-- How much one visitor can ask about words before the server has answered. A letter counts one. -/
private def mostWork : Nat := 1000000

/-- Tells someone what the dictionaries say, after everything that they have asked before. The room goes on meanwhile, so nobody
waits for a dictionary that has to be downloaded. -/
private def lookUp (id : VisitorId) (visitor : Visitor) (language : Language) (work : Nat)
    (answer : List Spell.Dictionary → ServerMessage) : Work Unit := do
  let waiting ← visitor.questions.filterM fun (answered, _) => return !(← IO.hasFinished answered)
  if mostWork < work + (waiting.map (·.2)).sum then throw "The server is still looking up other words."
  let before := (waiting.head?.map (·.1)).getD (.pure ())
  let answered ← (← read).rooms.speller.ask language before fun dictionaries =>
    visitor.connection.send (encode (answer dictionaries))
  modify fun state => { state with
    visitors := state.visitors.insert id { visitor with questions := (answered, work) :: waiting } }

/-- Goes on with the session of a client that has lost its connection. -/
private def takeSession (id : VisitorId) (visitor : Visitor) (session : SessionId) : Work Visitor := do
  if session.isEmpty then throw "A session has a name."
  let session := sessionOf visitor.user session
  modify fun state => { state with visitors := state.visitors.modify id ({ · with session }) }
  return { visitor with session }

/-- Why nobody gets to see a comment on a text that only its writer has. -/
private def textIsGone : String := "The text that this is about is gone."

private def receive (id : VisitorId) (visitor : Visitor) (message : ClientMessage) : Work Unit := do
  if let some doc := message.touched? then
    let isOpen := (← get).documents[doc]?.any (·.readers.contains id)
    -- For a file that is gone there is another answer.
    if !isOpen && (← (← get).tree.value).nodes.contains doc then
      return ← tell id (if let .comment deed .. := message then .settled deed (some textIsGone) else .differs doc)
  match message with
  | .join _ | .ping => return
  | .openDoc doc => discuss id visitor message doc
  | .submit doc base edit => discuss id visitor message doc (since := base) (edit := edit)
  | .resume session doc revision fingerprint sent =>
    let visitor ← takeSession id visitor session
    discuss id visitor (.resume visitor.session doc revision fingerprint sent) doc (since := revision) (edit := sent)
  | .readHistory doc => discuss id visitor message doc (since := some 0) (opens := false)
  | .readChanges doc since => tellChangesSince id visitor doc since
  | .readRevision doc revision | .restore doc revision =>
    discuss id visitor message doc (since := revision) (opens := false)
  | .accept doc _ | .reject doc _ =>
    discuss id visitor message doc (opens := false) (nothing := "Somebody has decided about that already.")
  | .reopen doc revision =>
    discuss id visitor message doc (since := some (revision - 1)) (opens := false)
      (nothing := "That cannot be taken back any more.")
  | .place doc caret => takePlace id doc caret
  | .compile root utcOffset => do
    tell id .heard
    requestCompile id root (plausible utcOffset)
  | .stop => do
    tell id .heard
    decline id
  | .follow (some root) utcOffset => do
    tell id .heard
    follow id root (plausible utcOffset)
  | .follow none _ => unfollow id
  | .changeTree change => changeTree visitor.user change
  | .setRoot root => setRoot root
  | .readIndex known => readIndex id known
  | .checkWords language words =>
    lookUp id visitor language (words.foldl (· + ·.utf8ByteSize + 1) 0) fun dictionaries =>
      .misspelled language words (words.filter (!Spell.isRightInText dictionaries ·))
  | .suggestWords language word =>
    lookUp id visitor language 10000 fun dictionaries => .suggestions language word (Spell.suggest dictionaries word)
  | .learnWord word isLearned => learnWord word isLearned
  | .comment deed name what => do
    match ← ExceptT.lift (ExceptT.run (comment visitor.user deed name what)) with
    | .ok true => tell id (.settled deed none)
    | .ok false => tell id (.postponed none)
    | .error reason => tell id (.settled deed (some reason))

/-- Answers a message that asks for more than its sender may do. A page that learns of its role later would think of another
reason. -/
private def turnDown (id : VisitorId) (visitor : Visitor) (message : ClientMessage) (reason : String) : Work Unit := do
  tellRole visitor.user
  match message with
  -- Whoever writes a comment waits for the answer to exactly this one.
  | .comment deed .. => tell id (.settled deed (some reason))
  | .submit doc .. => refuseEdit doc
  | .resume session doc revision fingerprint (some _) =>
    let visitor ← takeSession id visitor session
    let { document, .. } ← documentSince doc (some revision)
    -- The file can have the edit already, from before the connection was lost.
    if (document.since revision).any (·.origin.session == visitor.session) then
      discuss id visitor (.resume visitor.session doc revision fingerprint none) doc (since := revision)
    else refuseEdit doc
  | _ => throw reason
where
  refuseEdit (doc : DocId) : Work Unit := do
    discard <| nameOf doc
    tell id (.refused doc reason)
    discuss id visitor (.openDoc doc) doc

/-! ## What someone uploads -/

/-- What someone uploads belongs to no session, so everyone hears of it, and the history has it as a version of its own. -/
private def uploadBy (user : UserId) : Work Origin :=
  return { author := user, session := "", time := ← now }

/-- Puts a new file on the disk, and then makes the `change` that brings it into the project. -/
private def storeFile (user : UserId) (content : ByteArray) (change : DocId → TreeChange) : Work DocId := do
  let doc ← randomHex 16
  let change ← spelled (change doc)
  if ((← (← get).tree.value).change change).isNone then throw noChange
  let folder := (← read).folder
  let origin ← uploadBy user
  attempt "The server could not save that file." do
    if let some path ← folder.write doc origin content then
      Store.Disk.syncAll (#[path] ++ path.parent.toArray)
  makeChange user origin.time change
  return doc

/-- Finds the folder that a path goes to from another one, and makes those on the way that are not there yet. -/
private def folderAt (user : UserId) (parent : Option DocId) (names : List String) : Work (Option DocId) :=
  names.foldlM (init := parent) fun parent name => do
    match ((← (← get).tree.value).children parent).find? (·.2.name == name) with
    | some (folder, { kind := .folder, .. }) => return some folder
    | some _ => throw s!"“{name}” is a file here, so nothing can be in it."
    | none => do
      let folder ← randomHex 16
      makeChange user (← now) (← spelled (.create folder { parent, name, kind := .folder }))
      return some folder

/-- Puts a new file into a folder, or further down if its name is a path from there. A path that ends in a slash only leads to a folder.
Returns what is at the path then. -/
private def addFile (user : UserId) (parent : Option DocId) (path : String) (content : ByteArray) : Work DocId := do
  let names := path.splitOn "/"
  let folders ← names.dropLast.mapM named
  let isFolder := path.endsWith "/"
  let name ← if isFolder then pure "" else named (names.getLastD "")
  match ← folderAt user parent folders, isFolder with
  | some folder, true => return folder
  | folder, _ => storeFile user content (.create · { parent := folder, name, kind := .file })

/-- What a file is after an edit by someone who has pushed or uploaded a text and has not seen what others suggest in it. The edit is one
of the text as it was at a revision, or as it is now. Everything but this edit is on the disk then. -/
private def amended (doc : DocId) (origin : Origin) (op : Op) (base : Option Revision := none) : Work (LiveDocument × Entry) := do
  let live ← documentSince doc base
  live.file.sync
  let { document, .. } := live
  -- What nobody suggests anything in has a log that older servers can read, too.
  let effect := if document.draft.review.isEmpty then default else .merged
  let (document, some entry) := document.submit origin (base.getD document.revision) op effect
    | throw s!"The server could not change {← nameOf doc}."
  return ({ live with document }, entry)

/-- Takes in what `amended` gives, once the edit is on the disk. -/
private def takeAmended (doc : DocId) (live : LiveDocument) (entry : Entry) : Work Unit := do
  put doc live
  noteEdit doc entry
  spread doc live.document entry live.readers

/-- The file that is where `doc` was. Others can have replaced that since someone began to upload something for it. -/
private def heirOf (doc : DocId) : Work DocId := do
  let isThere (doc : DocId) : Work Bool := return (← (← get).tree.value).nodes.contains doc
  if ← isThere doc then return doc
  let entries ← attempt "The server could not read the changes of the files." (TreeLog.readAll (← read).folder.tree)
  let heir := entries.foldl (init := doc) fun heir { change, .. } =>
    if let .replace old new := change then if old == heir then new else heir else heir
  unless ← isThere heir do throw "Someone has deleted this file meanwhile. Upload it again if the project still needs it."
  return heir

/-- Puts what someone has uploaded in the place of a file. A text stays the same document, and what others have written in it since
the revision of `edit` stays too. Anything else is a new file, and Git still needs the old one. -/
private def replaceFile (user : UserId) (doc : DocId) (content : ByteArray) (edit : Option (Revision × Op)) : Work DocId := do
  let heir ← heirOf doc
  match edit.filter fun _ => heir == doc with
  | some (base, op) =>
    -- If nothing is different, there is nothing to do.
    unless op.isNothing do
      let (live, entry) ← amended doc (← uploadBy user) op base
      unless ← keep doc live entry do throw s!"The server could not save {← nameOf doc}."
      live.file.sync
      takeAmended doc live entry
    return doc
  | none => storeFile user content (.replace heir ·)

/-! ## What someone pushes with `git` -/

/-- Reads a file, with who has changed it since a revision. -/
private def readCurrent (doc : DocId) (since : Revision) : Work Git.Current := do
  if ← ((← read).folder.upload doc).pathExists then return .upload
  let { document, .. } ← documentSince doc since
  let changed := (document.since since).foldl (init := none) fun changed entry =>
    if entry.isSilent then changed
    else Git.Owed.join changed (some { authors := [entry.origin.author], time := entry.origin.time })
  return .text document.text.toString document.revision changed

/-- Carries a push out, unless something stands against it. In one step, all of that gets onto the disk, with what the repository is to
`keep` of it, or nothing does. -/
private def takePush (push : Git.Push) (keep : Git.Pushed → IO Batch.Part) : Work (Except Git.Refusal Unit) := do
  let { rooms, project } ← read
  let folder := rooms.folderOf project
  let entries ← attempt "The server could not read the changes of the files." (TreeLog.readAll folder.tree)
  let { tree, root, .. } ← get
  let before ← tree.value
  let plan ← push.plan before entries readCurrent
  unless plan.problems.isEmpty do return .error (push.refusal plan.problems)
  let time ← now
  let edits ← plan.edits.mapM fun (doc, op) => return (doc, ← amended doc { author := push.user, session := "", time } op)
  let main? := push.main.filter fun _ => root.all (!plan.tree.nodes.contains ·)
  let parts : IO (Array Batch.Part) := do
    -- As long as there is no such file, this counts for nothing.
    main?.forM folder.writeRoot
    let mut parts := edits.map fun (_, live, entry) => live.file.part entry
    unless plan.changes.isEmpty do
      let some part ← tree.part? (plan.changes.map ({ change := ·, made := some (push.user, time) }))
        | throw <| .userError "the changes of the files do not apply"
      parts := parts.push part
    return parts.push (← keep (push.outcome plan entries))
  let saved ← match ← parts.toBaseIO with
    | .ok parts => Batch.append folder.path parts
    | .error error => pure (.error error)
  if let .error error := saved then return .error (← Git.Refusal.unsaved folder.path error)
  for (doc, live, entry) in edits do takeAmended doc live entry
  unless plan.changes.isEmpty do tellChanges push.user time before plan.changes
  main?.forM takeRoot
  return .ok ()

/-- Reads a file. Its text is on the disk then, so nothing else can get that revision. -/
private def loadFile (doc : DocId) : Work File := do
  let name ← nameOf doc
  let folder := (← read).folder
  let upload := folder.upload doc
  let document ← match (← get).documents[doc]? with
    | some live => do
      live.file.sync
      pure live.document
    | none =>
      if ← upload.pathExists then return { name, content := .file upload }
      attempt (cannotRead name) (DocumentFile.read (folder.document doc))
  return { name, content := .text document.text.toString, revision := document.revision }

private def notMember : String :=
  "You are not a member of this project any more."

private def remove (id : VisitorId) : Work Unit := do
  withdraw id
  modify fun state => { state with
    visitors := state.visitors.erase id
    documents := state.documents.map fun _ live =>
      { live with readers := live.readers.filter (· != id) } }

private def dismiss (which : Visitor → Bool) (reason : String) : Work Unit := do
  for (id, visitor) in (← get).visitors do
    if which visitor then
      visitor.connection.close 1008 reason
      remove id

/-- Runs `work` and gives its result, or the reason for refusing it, to `tell`. -/
private def answering {α : Type} (work : Work α) (tell : Except String α → Work Unit) : Work Unit := do
  tell (← ExceptT.lift (ExceptT.run work))

private def answer (id : VisitorId) (message : ClientMessage) (work : Work Unit) : Work Unit :=
  answering work fun
    | .ok () => return
    | .error reason => do
      let some doc := message.edited? | tell id (.failed reason)
      let isGone := !(← (← get).tree.value).nodes.contains doc
      -- What keeps the server from reading a file can pass.
      tell id (if isGone then .refused doc reason else .postponed doc)

private def handle : Request → Work Unit
  | .join id user connection => do
    let { rooms, project } ← read
    -- Someone who was removed after getting the grant has already been expelled, before coming in.
    let some role := (← rooms.accounts.value).role? user project | connection.close 1008 notMember
    let session ← randomHex 16
    modify fun state => { state with
      visitors := state.visitors.insert id { user, role, connection, session := sessionOf user session } }
    let tree ← (← get).tree.value
    tell id (.session session)
    tell id (.joined user tree.files)
    tell id (.role role)
    tell id (.tree tree.nodes.toList)
    tell id (.learnedWords (← get).words)
    tellColours (newcomer := id)
    tellAllComments id
    if let some root := (← get).root then
      if tree.nodes.contains root then tell id (.root root)
    tellCommands #[id]
    tellPeople (newcomer := id)
  | .leave id => remove id
  | .message id message _ => do
    let some visitor := (← get).visitors[id]? | return
    answer id message (receive id visitor message)
  | .refuse id message reason _ => do
    let some visitor := (← get).visitors[id]? | return
    answer id message (turnDown id visitor message reason)
  | .addFile user parent name content answer =>
    answering (addFile user parent name content) fun result => answer.resolve result
  | .replaceFile user doc content edit answer =>
    answering (replaceFile user doc content edit) fun result => answer.resolve result
  | .readFile doc answer => answering (loadFile doc) fun result => answer.resolve result
  | .readAll answer => do
    let tree ← (← get).tree.value
    let { root, words, .. } ← get
    answering (return { tree, root, files := ← sourcesOf tree, words }) fun result => answer.resolve result
  | .push push keep answer => answering (takePush push keep) fun result => answer.resolve result
  | .heard news known => hear news known
  | .compiled result => finishCompile result
  | .seen root order number page => takePage root order number page
  | .found root order => freePages root order
  | .looked root order isCut => finishPages root order isCut
  | .free => return
  | .wake => modify ({ · with wakes := none })
  | .reassign user => do
    tellRole user
    tellColours
    tellEveryone .membersChanged
  | .expel user => do
    dismiss (·.user == user) notMember
    tellColours
    tellEveryone .membersChanged
  | .rename name => tellEveryone (.renamed name)
  | .close _ => do
    dismiss (fun _ => true) "This project was deleted."
    judge
    modify ({ · with compiles := #[] })
    let place ← read
    place.rooms.compiler.engines.forM (·.dismissIn place.folder.path)

/-- How many edits may follow a snapshot before there is a new one. As many older ones stay in memory, for clients that
are behind. -/
private def snapshotInterval : Nat := 500

/-- Sees to it that all new edits are on the disk, and then sends what is waiting. -/
private def commit : Work Unit := do
  for (_, live) in (← get).documents do live.file.sync
  if (← get).hasMoved then saveMarks
  for (connection, message) in (← get).outgoing do
    connection.send message
  modify ({ · with outgoing := #[] })

/-- Takes the snapshots that are due, and lets go of documents that nobody has open and no page still lacks something of. Whoever
opens one again needs only the edits after its snapshot, and so the disk has to know where the comments are by then. -/
private def tidy : Work Unit := do
  let tree ← (← get).tree.value
  let previews := (← get).previews.valuesArray
  let mut areMarksDue := false
  for (doc, live) in (← get).documents do
    let isMissed := previews.any (·.files[doc]?.any (·.isBroken))
    let isUnused := live.readers.isEmpty && !isMissed || !tree.nodes.contains doc
    let revision := live.document.revision
    if live.saved + (if isUnused then 1 else snapshotInterval) ≤ revision then
      if ← saveSoon (live.file.save live.document) then
        areMarksDue := areMarksDue || (← get).places.files.contains doc
        put doc { live with saved := revision, document := live.document.forget snapshotInterval }
    if isUnused then
      live.file.close
      modify fun state => { state with
        documents := state.documents.erase doc
        indexes := if state.indexes[doc]?.any (·.1 != revision) then state.indexes.erase doc else state.indexes }
  if areMarksDue then saveMarks

/-- Handles requests that arrived together. -/
private def handleAll (requests : Array Request) : Work Unit := do
  for request in requests do handle request
  tellPeople
  attend
  commit
  tidy

/-- Whether a room has to open for a request. The others are for whoever is in it already. -/
private def Request.opens : Request → Bool
  | .join .. | .message .. | .refuse .. | .addFile .. | .replaceFile .. | .readFile .. | .readAll .. | .push .. | .close .. => true
  | _ => false

/-- Lets go of whoever waits until a request is handled. -/
private def Request.finish : Request → BaseIO Unit
  | .message _ _ handled | .refuse _ _ _ handled => handled.resolve ()
  | .close closed => closed.resolve ()
  | _ => return

/-- Tells whoever is behind a request that it could not be handled. -/
private def Request.fail : Request → BaseIO Unit
  | .join _ _ connection => connection.close 1011 "The server could not open this project."
  | .addFile _ _ _ _ answer | .replaceFile _ _ _ _ answer => answer.resolve (.error "The server could not save the file.")
  | .readFile _ answer => answer.resolve (.error "The server could not read the file.")
  | .readAll answer => answer.resolve (.error "The server could not read the project.")
  | .push _ _ answer => answer.resolve (.error "The server could not save what was pushed.")
  | request => request.finish

private def State.release (state : State) : BaseIO Unit := do
  state.tree.close
  if let some log := state.comments then log.close
  for (_, live) in state.documents do live.file.close

/-- Goes on with the state of a room, or starts from what is on the disk. -/
private def openState (place : Place) : Option (IO.Ref State) → IO (IO.Ref State)
  | some state => return state
  | none => do
    -- The server may have ended while someone was here.
    place.removePages
    place.rooms.mend place.project
    let root ← place.folder.readRoot
    let commands := (← place.folder.readCommands).map ProjectFolder.nameOfCommands
    let words ← place.folder.readWords
    let tree ← TreeLog.openAt place.folder.tree
    try
      unless ← place.folder.comments.pathExists do
        return ← IO.mkRef { tree, root, commands, words, comments := none, places := {} }
      let comments ← CommentLog.openAt place.folder.comments
      let places ← CommentLog.readMarks place.folder.marks (← comments.value)
      IO.mkRef { tree, root, commands, words, comments := some comments, places }
    catch error =>
      tree.close
      throw error

/--
Handles requests that arrived together. Returns the state of the room, or `none` once nobody is in it,
and then all its files are closed.

If the disk fails in a way that leaves open what is on it, everyone is disconnected, and the room starts
over from what is there. Clients then resume, and send again what was lost.
-/
private def step (place : Place) (room : Option (IO.Ref State)) (requests : Array Request) :
    BaseIO (Option (IO.Ref State)) := do
  let giveUp (error : IO.Error) : BaseIO (Option (IO.Ref State)) := do
    Store.note s!"project {place.project} starts over: {error}"
    for request in requests do request.fail
    return none
  match ← (openState place room).toBaseIO with
  | .error error => giveUp error
  | .ok state =>
    let outcome ← ((handleAll requests).run place state).toBaseIO
    let { visitors, compiles, .. } ← state.get
    if let .error error := outcome then
      for (_, visitor) in visitors do
        visitor.connection.close 1011 "The server could not save this project."
      (← state.get).release
      return ← giveUp error
    let isEmpty := visitors.isEmpty && compiles.isEmpty
    if isEmpty then
      (← state.get).release
      discard place.removePages.toBaseIO
    for request in requests do request.finish
    return if isEmpty then none else some state

/-- Handles requests until nobody is in the room and nothing waits. -/
private partial def run (place : Place) (arrived : Std.Condvar) (room : Option (IO.Ref State)) :
    BaseIO Unit := do
  let requests ← place.take arrived (mayEnd := room.isNone)
  unless requests.isEmpty do
    run place arrived (← if room.isSome || requests.any (·.opens) then step place room requests else pure none)

/-- Hands a request to the room, and starts the room if it is not running. -/
private def request (rooms : Rooms) (project : ProjectId) (request : Request) : BaseIO Unit := do
  let place : Place := { rooms, project }
  let arrived ← Std.Condvar.new
  if ← place.post request (opening := some arrived) then
    discard <| BaseIO.asTask (prio := .dedicated) (run place arrived none)

end Room

namespace Rooms

variable (rooms : Rooms) {project : ProjectId}

/-- Lets a client in and tells it about the project. -/
def join (grant : Grant project .viewer) (id : Room.VisitorId) (connection : WebSocket.Connection) :
    BaseIO Unit :=
  Room.request rooms project (.join id grant.user connection)

def leave (project : ProjectId) (id : Room.VisitorId) : BaseIO Unit :=
  discard <| Room.Place.post { rooms, project } (.leave id)

/-- Hands on a message from a client that has joined, and returns once it is handled. -/
def send (id : Room.VisitorId) (message : ClientMessage) {needed : Role} (grant : Grant project needed)
    (_isEnough : needed = message.needs grant.user) : Async Unit := do
  let handled ← IO.Promise.new
  Room.request rooms project (.message id message handled)
  await handled

/-- Answers a message from a client that has joined and asks for more than its role allows. -/
def refuse (id : Room.VisitorId) (message : ClientMessage) (reason : String) (_grant : Grant project .viewer) : Async Unit := do
  let handled ← IO.Promise.new
  Room.request rooms project (.refuse id message reason handled)
  await handled

/-- Adds a file with this content. A text can then be edited; anything else is kept as it is. Its name can be a path, and the folders on
the way are made if they are not there. A path that ends in a slash only leads to a folder. -/
def addFile (grant : Grant project .editor) (parent : Option DocId) (name : String)
    (content : ByteArray) : Async (Except String DocId) := do
  let answer ← IO.Promise.new
  Room.request rooms project (.addFile grant.user parent name content answer)
  await answer

/-- Puts this content in the place of a file, and returns the file that has it then. If both are texts, `edit` is what that changes in
the one that the file had at a revision. -/
def replaceFile (grant : Grant project .editor) (doc : DocId) (content : ByteArray) (edit : Option (Revision × Op)) :
    Async (Except String DocId) := do
  let answer ← IO.Promise.new
  Room.request rooms project (.replaceFile grant.user doc content edit answer)
  await answer

def readFile (_grant : Grant project .viewer) (doc : DocId) : Async (Except String Room.File) := do
  let answer ← IO.Promise.new
  Room.request rooms project (.readFile doc answer)
  await answer

def readAll (_grant : Grant project .viewer) : Async (Except String Room.Contents) := do
  let answer ← IO.Promise.new
  Room.request rooms project (.readAll answer)
  await answer

/-- Does in the project what someone has pushed with `git`, in one step with what the repository is to `keep` of it, or says what
stands against that. Waits for it. -/
def push (_grant : Grant project .editor) (push : Git.Push) (keep : Git.Pushed → IO Batch.Part) : IO (Except Git.Refusal Unit) := do
  let answer ← IO.Promise.new
  Room.request rooms project (.push push keep answer)
  match ← IO.wait answer.result! with
  | .ok outcome => return outcome
  | .error problem => throw <| .userError problem

/-- Tells the clients of someone what their role is, if that has changed, and everyone that something is new about the members. -/
def reassign (project : ProjectId) (user : UserId) : BaseIO Unit :=
  discard <| Room.Place.post { rooms, project } (.reassign user)

/-- Disconnects someone who is no longer a member. -/
def expel (project : ProjectId) (user : UserId) : BaseIO Unit :=
  discard <| Room.Place.post { rooms, project } (.expel user)

/-- Tells everyone who has a project open about its new name. -/
def rename (project : ProjectId) (name : String) : BaseIO Unit :=
  discard <| Room.Place.post { rooms, project } (.rename name)

/-- The last change of a project, if it is known. -/
def lastChange (project : ProjectId) : IO (Option LastChange) := do
  if let some change := (← rooms.changes.get)[project]? then return change
  let kept ← (rooms.folderOf project).readLastChange
  rooms.changes.modifyGet fun changes =>
    -- Meanwhile, there may have been another one.
    match changes[project]?, kept with
    | none, some change => (some change, changes.insert project change)
    | change, _ => (change, changes)

/-- Disconnects everyone in a project, and returns once none of its files is in use. -/
def close (project : ProjectId) : Async Unit := do
  let closed ← IO.Promise.new
  Room.request rooms project (.close closed)
  await closed

end Rooms

end Net
