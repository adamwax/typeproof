import Collab
import Net.Attempts
import Net.Base64
import Net.Clones
import Net.Http
import Net.Room
import Net.Site
import Packages.Templates
import Store.NewPassword
import Store.ProjectZip

/-!
What the server answers to each request. Bodies use the same codec as the messages on the socket.
-/

namespace Net

open Collab
open Std.Async
open Std.Http (Header Request Status)
open Net.Http (Action Response)
open Store (AccountChange Accounts GitKey Grant Journal PasswordHash ProjectFolder hashOf randomHex)
open System (FilePath)

structure App where
  private mk ::
  /-- The folder that everything is kept in. -/
  private data : FilePath
  private accounts : Journal Accounts AccountChange
  private rooms : Rooms
  private clones : Clones
  private templates : Packages.Templates
  private site : Site
  /-- The names of this server, besides `localhost` and plain addresses. -/
  private names : List String
  /-- Passwords, by the name they were tried for. -/
  private logins : Attempts
  /-- Links that do not work, by who opened them. -/
  private guesses : Attempts
  /-- Limits how many passwords are hashed at once. -/
  private hashing : Std.Semaphore
  /-- Hashes of the passwords that `git` sent and that were right. It sends one with every request, and checking it properly
  takes a while. -/
  private recognized : Std.Mutex (Std.HashMap UserId (PasswordHash × String))
  /-- The open sockets of each login. -/
  private sockets : Std.Mutex (Std.HashMap String (Std.HashMap Room.VisitorId WebSocket.Connection))
  private nextVisitor : IO.Ref Room.VisitorId

/-- Who sent a request, and the hash of the token that shows it. -/
private structure Sender where
  user : UserId
  tokenHash : String

private def refuse (status : Status) (reason : String) : Response :=
  .text s!"{reason}\n" status

/-- Keeps other sites from showing or guessing at what an answer holds. -/
private def guarded (response : Response) : Response :=
  response
    |>.withHeader (.mk "x-content-type-options") "nosniff"
    |>.withHeader (.mk "cross-origin-resource-policy") "same-origin"

private def encoded {α : Type} [Codec α] (value : α) (status : Status := .ok) : Response :=
  Response.ofBytes "application/octet-stream" (encode value) status
    |>.withHeader (.mk "cache-control") "no-store"

private def done : Response :=
  { status := .noContent }

private def noProject : String :=
  "There is no such project, or you are not a member of it."

private def notAllowed : String :=
  "Your role in this project does not allow that."

private def tooManyTries (seconds : Nat) : Response :=
  (refuse .tooManyRequests s!"Too many tries. Wait {seconds} seconds.")
    |>.withHeader (.mk "retry-after") (toString seconds)

namespace App

/-! ## Who is asking -/

/--
Whether a request was sent to a name of this server. The owner of another site can make that site's
name lead to this computer, and then its pages would count as coming from here.
-/
private def isAddressed (app : App) (head : Request.Head) : Bool :=
  match (head.headers.getAll? .host).getD #[] |>.map Header.Host.parse with
  | #[some { host := .ipv4 _, .. }] | #[some { host := .ipv6 _, .. }] => true
  | #[some { host := .name name, .. }] =>
    name.val == "localhost" || name.val.endsWith ".localhost" || app.names.contains name.val
  | _ => false

/--
Whether a request comes from a page of this server, or from no page. Any page that is open in a
person's browser can send requests here, and if it is on another port of this computer the browser
even adds the cookie.
-/
private def isFromHere (head : Request.Head) : Bool :=
  match head.headers.getAll? .origin, head.headers.getAll? .host with
  | none, _ => true
  | some #[origin], some #[host] =>
    origin.value == s!"http://{host.value}" || origin.value == s!"https://{host.value}"
  | _, _ => false

private def cookieName : String := "typeproof"

private def tokenOf (head : Request.Head) : Option String :=
  ((head.headers.getAll? .cookie).getD #[]).findSome? fun cookies =>
    (cookies.value.splitOn ";").findSome? fun cookie =>
      (cookie.trimAscii.copy.dropPrefix? s!"{cookieName}=").map (·.copy)

private def isLoggedIn (app : App) (sender : Sender) : IO Bool :=
  return (← app.accounts.value).userOf? sender.tokenHash (← now) == some sender.user

private def senderOf (app : App) (head : Request.Head) : IO (Option Sender) := do
  let some tokenHash := (tokenOf head).map hashOf | return none
  return ((← app.accounts.value).userOf? tokenHash (← now)).map ({ user := ·, tokenHash })

/-! ## Accounts -/

/-- Adds when a project was last changed. If that cannot be read, the others can still be opened. -/
private def dated (app : App) (project : ProjectInfo) : IO ProjectInfo := do
  try return { project with changed := ← app.rooms.lastChange project.id }
  catch error =>
    Store.note s!"project {project.id}: cannot tell when it was changed: {error}"
    return project

/-- Someone and their projects. The one that was changed last comes first. -/
private def accountOf (app : App) (user : UserId) : Async Account := do
  let projects := (← app.accounts.value).projectsOf user
  let projects ← blocking (projects.mapM app.dated)
  let time (project : ProjectInfo) : Time := (project.changed.map (·.time)).getD 0
  return { user, projects := projects.mergeSort fun project other => time other ≤ time project }

private def cookie (head : Request.Head) (token : String) (lifetime : Time) : String :=
  -- A proxy in front of this server says whether the browser's side is encrypted.
  let isEncrypted := (head.headers.getAll? (.mk "x-forwarded-proto")).any (·.any (·.value == "https"))
  s!"{cookieName}={token}; Path=/; HttpOnly; SameSite=Strict; Max-Age={lifetime / 1000}" ++
    if isEncrypted then "; Secure" else ""

private def wrongPassword : Response :=
  refuse .unauthorized "That name and password do not belong together."

/-- Logs someone in who has shown that they know `password`, unless it has been replaced in the meantime. -/
private def logIn (app : App) (head : Request.Head) (user : UserId) (password : PasswordHash) : Async Response := do
  let token ← randomHex 32
  let login := { user, time := ← now }
  let isCurrent (accounts : Accounts) : Bool := accounts.passwords[user]? == some password
  unless ← blocking (app.accounts.change (.logIn (hashOf token) login) isCurrent) do return wrongPassword
  return (encoded (← app.accountOf user))
    |>.withHeader .setCookie (cookie head token Store.Login.lifetime)

private def hashingPassword {α : Type} (app : App) (work : IO α) : Async α := do
  await (← app.hashing.acquire)
  try blocking work finally app.hashing.release

private def register (app : App) (head : Request.Head) (credentials : Credentials) :
    Async Response := do
  if let some problem := Credentials.nameProblem? credentials.name <|> Credentials.passwordProblem? credentials.password then
    return refuse .unprocessableEntity problem
  let user := credentials.name
  let taken := refuse .conflict "That name is taken."
  if user ∈ (← app.accounts.value).passwords then return taken
  let password ← app.hashingPassword (PasswordHash.make credentials.password)
  unless ← blocking (app.accounts.change (.register user password)) do return taken
  app.logIn head user password

/-- Checks a name and a password. Returns the password as it is kept, or an answer that says why they are not taken. If they do not
belong together, that is `wrong`. -/
private def verify (app : App) (credentials : Credentials) (wrong : Response := wrongPassword) :
    Async (Except Response PasswordHash) := do
  let user := credentials.name
  let known := (← app.accounts.value).passwords[user]?
  if known.isSome then
    if let some seconds ← app.logins.begin user then return .error (tooManyTries seconds)
  -- An unknown name takes as long as a wrong password, so the time does not tell them apart.
  let password := known.getD .decoy
  -- `return` would compute this before that thread starts, on one of the few that answer everyone.
  unless ← app.hashingPassword (IO.lazyPure fun _ => password.accepts credentials.password) do return .error wrong
  app.logins.succeeded user
  return .ok password

private def checkPassword (app : App) (head : Request.Head) (credentials : Credentials) :
    Async Response := do
  match ← app.verify credentials with
  | .ok password => app.logIn head credentials.name password
  | .error response => return response

/-- Closes the sockets of all logins that have ended. -/
private def hangUp (app : App) (reason : String) : IO Unit := do
  let (accounts, now) := (← app.accounts.value, ← now)
  let ended ← app.sockets.atomically <| modifyGet fun sockets =>
    sockets.partition fun tokenHash _ => (accounts.userOf? tokenHash now).isNone
  for connection in ended.valuesArray.flatMap (·.valuesArray) do
    connection.close 1008 reason

private def logOut (app : App) (head : Request.Head) (sender : Sender) : Async Response := do
  discard <| blocking (app.accounts.change (.logOut sender.tokenHash))
  app.hangUp "You logged out."
  return done.withHeader .setCookie (cookie head "" 0)

/-- Gives someone the password that they want instead of theirs. After that, they are logged in only where they asked for it. -/
private def changePassword (app : App) (sender : Sender) (change : PasswordChange) : Async Response := do
  if let some problem := Credentials.passwordProblem? change.next then return refuse .unprocessableEntity problem
  let credentials := { name := sender.user, password := change.current }
  match ← app.verify credentials (wrong := refuse .forbidden "That is not the password that you have now.") with
  | .error response => return response
  | .ok known =>
    let password ← app.hashingPassword (PasswordHash.make change.next)
    let isCurrent (accounts : Accounts) : Bool := accounts.passwords[sender.user]? == some known
    unless ← blocking (app.accounts.change (.changePassword sender.user password sender.tokenHash) isCurrent) do
      return refuse .conflict "Your password was changed elsewhere in the meantime."
    app.hangUp "Your password was changed. Sign in with the new one."
    return done

private def logOutOthers (app : App) (sender : Sender) : Async Response := do
  discard <| blocking (app.accounts.change (.logOutOthers sender.user sender.tokenHash))
  app.hangUp "You were signed out from another browser."
  return done

/-- The most passwords for `git` that someone can have. -/
private def mostGitPasswords : Nat := 100

/-- Makes a password for `git`. This answer is the only one that ever holds it. -/
private def makeGitPassword (app : App) (user : UserId) (name : String) : Async Response := do
  let name := name.trimAscii.copy
  if name.isEmpty || GitPassword.longestName < name.length || name.any fun (c : Char) => decide (c.val < 32) then
    return refuse .unprocessableEntity s!"A password for Git has a name of 1 to {GitPassword.longestName} characters."
  let password ← Store.makeGitPassword
  let key : GitKey := { id := hashOf password, name, made := ← now, user }
  let hasRoom (accounts : Accounts) : Bool := (accounts.gitPasswordsOf user).length < mostGitPasswords
  unless ← blocking (app.accounts.change (.makeGitKey key) hasRoom) do
    return refuse .conflict s!"You have {mostGitPasswords} passwords for Git already. Take one of them back first."
  return encoded (password, key.toGitPassword) .created

/-- Gives someone the new password that waits for them, if there is one. -/
private def takePassword (app : App) : IO Unit := do
  let some (user, password) ← Store.NewPassword.waiting? app.data | return
  try
    discard <| app.accounts.change (.setPassword user password)
    app.logins.succeeded user
    app.hangUp "You have a new password. Sign in with it."
  finally Store.NewPassword.remove app.data

/-- Looks every second whether a new password waits for someone. -/
private def watchForPasswords (app : App) : Async Unit := do
  repeat
    sleep 1000
    try blocking app.takePassword
    catch error => Store.note s!"cannot set a new password: {error}"

/-! ## Projects -/

/-- Goes on with a name if a project can have it. -/
private def namingProject (name : String) (go : String → Async Response) : Async Response := do
  let name := name.trimAscii.copy
  if name.isEmpty || ProjectInfo.longestName < name.length || name.any fun (c : Char) => decide (c.val < 32) then
    return refuse .unprocessableEntity s!"A project has a name of 1 to {ProjectInfo.longestName} characters."
  go name

/-- Holds projects that are being made. What is still in it when the server starts can go. -/
private def unfinished (data : FilePath) : FilePath :=
  data / "unfinished"

/--
Makes a project whose folder `fill` creates and fills. That happens elsewhere before the project exists, so nothing is left of
it if something is wrong with what goes into it.
-/
private def makeProject (app : App) (user : UserId) (name : String)
    (fill : ProjectFolder → Origin → ExceptT String IO Unit) : Async Response :=
  namingProject name fun name => do
    let id ← randomHex 16
    let draft : ProjectFolder := { path := unfinished app.data / id }
    let folder := app.rooms.folderOf id
    let origin := { author := user, session := "", time := ← now }
    let changed := { user, time := origin.time }
    let outcome ← blocking do
      try
        let outcome ← (fill draft origin).run
        if outcome matches .ok _ then
          draft.writeLastChange changed
          IO.FS.rename draft.path folder.path
          try
            if let some projects := folder.path.parent then Store.Disk.syncPath projects
            discard <| app.accounts.change (.createProject id name user)
          catch error =>
            IO.FS.rename folder.path draft.path
            throw error
        return outcome
      finally
        if ← draft.path.pathExists then IO.FS.removeDirAll draft.path
    match outcome with
    | .ok () => return encoded ({ id, name, role := .owner, changed } : ProjectInfo) .created
    | .error reason => return refuse .unprocessableEntity reason

/-- Makes a project that starts with the files of a template. -/
private def startProject (app : App) (user : UserId) (template name : String) : Async Response :=
  app.makeProject user name fun folder origin => do
    let (files, main) ← app.templates.files template name.trimAscii.copy user
    Store.ProjectZip.make (files.toArray.map fun (path, content) => (path, pure content)) main folder origin

private def bytesOf : Compiler.Content → IO ByteArray
  | .text text => return text.toUTF8
  | .file path => IO.FS.readBinFile path

/-- Makes a project of their own for a member of another one, with its files and words as they are now. Its history stays
there. -/
private def copyProject (app : App) {project : ProjectId} (grant : Grant project .viewer) (name : String) : Async Response := do
  match ← app.rooms.readAll grant with
  | .error reason => return refuse .internalServerError reason
  | .ok { tree, root, files, words } =>
    if let some problem := FileTree.lengthProblem? ∅ tree then return refuse .unprocessableEntity problem
    let contents := (tree.files.toArray.zip files).map fun ((doc, _), { content, .. }) => (doc, bytesOf content)
    app.makeProject grant.user name fun folder origin => folder.fill tree root contents words origin

private def renameProject (app : App) {project : ProjectId} (_grant : Grant project .owner) (name : String) : Async Response :=
  namingProject name fun name => do
    unless ← blocking (app.accounts.change (.renameProject project name)) do return refuse .notFound noProject
    app.rooms.rename project name
    return done

/--
Deletes a project for everyone. Its folder is set aside, not removed, because nothing else could bring
the work of all its members back.
-/
private def deleteProject (app : App) {project : ProjectId} (_grant : Grant project .owner) :
    Async Response := do
  unless ← blocking (app.accounts.change (.deleteProject project)) do
    return refuse .notFound noProject
  app.rooms.close project
  blocking do
    let deleted := app.data / "deleted"
    IO.FS.createDirAll deleted
    IO.FS.rename (app.rooms.folderOf project).path (deleted / project)
  return done

private def setRole (app : App) {project : ProjectId} (_grant : Grant project .owner)
    (user : UserId) (role : Role) : Async Response := do
  unless user ∈ (← app.accounts.value).passwords do
    return refuse .notFound "Nobody has registered with that name."
  unless ← blocking (app.accounts.change (.setRole project user role)) do
    return refuse .conflict "A project needs an owner."
  app.rooms.reassign project user
  return done

private def removeMember (app : App) (project : ProjectId) (user : UserId) : Async Response := do
  if ((← app.accounts.value).role? user project).isNone then
    return refuse .notFound "There is no such member."
  unless ← blocking (app.accounts.change (.removeMember project user)) do
    return refuse .conflict "A project needs an owner."
  app.rooms.expel project user
  return done

/-! ## Links that let people in -/

/-- Turns a link on. If it is on already, it stays as it is, because people may have it. -/
private def makeLink (app : App) {project : ProjectId} (_grant : Grant project .owner) (role : Role) :
    Async Response := do
  if role == .owner then return refuse .unprocessableEntity "A link cannot make anyone an owner."
  let link : Link := { role, secret := ← randomHex 16 }
  if ← blocking (app.accounts.change (.invite { link with project })) then return encoded link .created
  let some link := (← app.accounts.value).link? project role
    | return refuse .conflict "Someone else changed that at the same time. Try again."
  return encoded link

/-- Turns a link off. Whoever came in through it stays. -/
private def removeLink (app : App) {project : ProjectId} (_grant : Grant project .owner) (role : Role) :
    Async Response := do
  discard <| blocking (app.accounts.change (.uninvite project role))
  return done

/-- Lets someone into the project that a link belongs to. -/
private def join (app : App) (sender : Sender) (secret : String) : Async Response := do
  let isOff := refuse .notFound "That link does not work any more. Ask for a new one."
  if let some seconds ← app.guesses.begin sender.user then return tooManyTries seconds
  let some { project, role, .. } := (← app.accounts.value).invitation? secret | return isOff
  app.guesses.takeBack sender.user
  unless ((← app.accounts.value).role? sender.user project).any (·.covers role) do
    unless ← blocking (app.accounts.change (.join secret sender.user)) do return isOff
    app.rooms.reassign project sender.user
  let some info := ((← app.accounts.value).projectsOf sender.user).find? (·.id == project) | return isOff
  return encoded (← blocking (app.dated info))

/-! ## Files -/

private def addFile (app : App) {project : ProjectId} (grant : Grant project .editor)
    (parent : Option DocId) (name : String) (content : ByteArray) : Async Response := do
  match ← app.rooms.addFile grant parent name content with
  | .ok doc => return encoded doc .created
  | .error reason => return refuse .conflict reason

/-- Puts what someone has uploaded in the place of a file, which was `file` when that began. What others have written since is not
theirs to take back, so a text is compared with the one that was there then. Answers with the file that has the content now, and with
what people should know about it. -/
private def replaceFile (app : App) {project : ProjectId} (grant : Grant project .editor) (doc : DocId) (file : Room.File)
    (content : ByteArray) : Async Response := do
  let (content, edit, notice) ← blocking do
    let (.text old, .ok (new, encoding)) := (file.content, ProjectFolder.successorOf content) | return (content, none, none)
    let notice := encoding.map fun encoding =>
      s!"“{file.name}” was not in UTF-8. It was read as {encoding}, so please check the accents."
    return (new.toUTF8, some (Git.Merge.edit old new), notice)
  match ← app.rooms.replaceFile grant doc content (edit.map (file.revision, ·)) with
  | .ok doc => return encoded (doc, notice)
  | .error reason => return refuse .conflict reason

/--
Lets the browser save something under this name. Files of a project can hold anything, so it must not take
one for a page of this server.
-/
private def downloaded (name mediaType : String) (content : ByteArray := .empty) : Response :=
  let name : Std.Http.URI.EncodedString Std.Http.Internal.Char.isUnreserved := .encode name
  Response.ofBytes mediaType content
    |>.withHeader (.mk "content-disposition") s!"attachment; filename*=UTF-8''{name}"
    |>.withHeader (.mk "content-security-policy") "sandbox; default-src 'none'"
    |>.withHeader (.mk "cache-control") "private, no-cache"

private def readFile (app : App) {project : ProjectId} (grant : Grant project .viewer)
    (doc : DocId) : Async Response := do
  match ← app.rooms.readFile grant doc with
  | .error reason => return refuse .notFound reason
  | .ok { name, content, .. } =>
    let mediaType := if content matches .text _ then "text/plain; charset=utf-8" else Site.mediaType name
    return downloaded name mediaType (← blocking (bytesOf content))

/-- The time on the clock of this computer, or in UTC if it does not say where it is. -/
private def clock : IO Std.Time.PlainDateTime := do
  try Std.Time.PlainDateTime.now
  catch _ => return (Std.Time.DateTime.ofTimestamp (← Std.Time.Timestamp.now) .UTC).toPlainDateTime

/-- Sends all files and folders of a project as a zip, one after another. -/
private def sendZip (app : App) {project : ProjectId} (grant : Grant project .viewer) : Async Action := do
  let some { name, .. } := (← app.accounts.value).projects[project]?
    | return .respond (guarded (refuse .notFound noProject))
  match ← app.rooms.readAll grant with
  | .error reason => return .respond (guarded (refuse .internalServerError reason))
  | .ok { tree, files, .. } =>
    let folders := tree.nodes.toList.toArray.filterMap fun (doc, node) =>
      if node.kind == .folder then (tree.path doc).map (s!"{·}/", none) else none
    let entries := folders ++ files.map fun { path, content, .. } => (path, some content)
    let entries := entries.qsort fun (one, _) (other, _) => one < other
    let outermost := Store.ProjectZip.wrapping (entries.map (·.1)) name
    let time := Store.Zip.timeOf (← clock)
    let produce (send : ByteArray → Async Unit) : Async Unit := do
      let mut writer : Store.Zip.Writer := { time }
      for (path, content?) in entries do
        let (next, piece) ← blocking do
          try
            let content ← content?.elim (pure .empty) bytesOf
            IO.ofExcept (writer.add (outermost ++ path) content)
          catch error =>
            Store.note s!"the zip of project {project} ends early, at {path}: {error}"
            throw error
        writer := next
        send piece
      send writer.finish
    return .stream { response := guarded (downloaded s!"{name}.zip" "application/zip"), produce }

/-- Lets the browser keep an answer that can never change. -/
private def forever (response : Response) : Response :=
  response.withHeader (.mk "cache-control") "private, max-age=31536000, immutable"

/-- Sends a PDF, or where everything in it was read. -/
private def readPdf (folder : FilePath) (name : String) : Async (Option Response) := do
  let [build, extension] := name.splitOn "." | return none
  unless build.all Char.isAlphanum do return none
  let kinds := [("pdf", "application/pdf"), ("sources", "application/octet-stream")]
  let some mediaType := kinds.lookup extension | return none
  try return some (Response.ofBytes mediaType (← blocking (IO.FS.readBinFile (folder / name))))
  catch _ => return none

/-- Sends the commands of the document. `name` has to be the one that they have now. -/
private def readCommands (app : App) {project : ProjectId} (_grant : Grant project .viewer) (name : String) :
    Async Response := do
  let missing := refuse .notFound "The document has other commands now."
  let some list ← blocking (app.rooms.folderOf project).readCommands | return missing
  unless ProjectFolder.nameOfCommands list == name do return missing
  return forever (Response.ofBytes "text/plain; charset=utf-8" list)

/-! ## The socket -/

/-- Handles a message from a client that has joined the project in `joined`, if any. -/
private def receive (app : App) (sender : Sender) (id : Room.VisitorId)
    (joined : IO.Ref (Option ProjectId)) (connection : WebSocket.Connection)
    (message : ClientMessage) : Async Unit := do
  unless ← app.isLoggedIn sender do
    connection.close 1008 "Log in again."
    return
  -- A role counts for each message from the moment when it changes, whether or not the page has heard of it yet.
  let accounts ← app.accounts.value
  let refuse (reason : String) : BaseIO Unit :=
    connection.send (encode (ServerMessage.failed reason))
  match message with
  | .ping => connection.send (encode ServerMessage.pong)
  | .join project =>
    let some grant := accounts.grant? sender.user project .viewer | refuse noProject
    if let some last ← joined.get then app.rooms.leave last id
    joined.set (some project)
    app.rooms.join grant id connection
  | message =>
    let some project ← joined.get | refuse "Join a project first."
    match granted : accounts.grant? sender.user project (message.needs sender.user) with
    | some grant => app.rooms.send id message grant (by rw [(Accounts.grant?_eq_some granted).1])
    | none => match accounts.grant? sender.user project .viewer with
      | some grant => app.rooms.refuse id message notAllowed grant
      | none => connection.close 1008 noProject

private def openSocket (app : App) (sender : Sender) : BaseIO Action := do
  let id ← app.nextVisitor.modifyGet fun next => (next, next + 1)
  let joined ← IO.mkRef (none : Option ProjectId)
  let isKept (keep : Std.HashMap Room.VisitorId WebSocket.Connection → _) : BaseIO Unit :=
    app.sockets.atomically <| modify fun sockets =>
      let kept : Std.HashMap _ _ := keep (sockets[sender.tokenHash]?.getD ∅)
      if kept.isEmpty then sockets.erase sender.tokenHash else sockets.insert sender.tokenHash kept
  return .openSocket largestMessage
    (fun connection => do
      isKept (·.insert id connection)
      return fun
        | .text _ => connection.close 1003 "Messages are binary."
        | .binary bytes => do
          match (decode bytes : Option ClientMessage) with
          | some message => app.receive sender id joined connection message
          | none => connection.close 1007 "That is not a message of this server.")
    (fun _ => do
      isKept (·.erase id)
      if let some project ← joined.get then app.rooms.leave project id)

/-- Has a page of another build load itself again. -/
private def turnAway : Action :=
  .openSocket largestMessage
    (fun connection => do
      connection.send (encode ServerMessage.outdated)
      connection.close 1000 "This page is outdated."
      return fun _ => pure ())
    (fun _ => pure ())

/-! ## Routes -/

private def largestUpload : Nat := Store.ProjectZip.largestFile * 1024 * 1024
private def largestZip : Nat := 256 * 1024 * 1024

/-- Reads a body in the codec and answers what it holds. -/
private def readBody {α : Type} [Codec α] (respond : α → Async Response) : Action :=
  .readBody 65536 fun bytes => do
    match (decode bytes : Option α) with
    | some value => return guarded (← respond value)
    | none => return guarded (refuse .badRequest "The body is malformed.")

/--
Goes on with a grant, or says why there is none. A project that someone is not a member of looks the
same to them as one that does not exist.
-/
private def granted (app : App) (user : UserId) (project : ProjectId) (needed : Role)
    (go : Grant project needed → Async Action) : Async Action := do
  let accounts ← app.accounts.value
  match accounts.grant? user project needed with
  | some grant => go grant
  | none =>
    let isMember := (accounts.role? user project).isSome
    return .respond <| guarded <|
      if isMember then refuse .forbidden notAllowed else refuse .notFound noProject

private def routeProject (app : App) (head : Request.Head) (sender : Sender) (project : ProjectId)
    (path : List String) : Async Action := do
  let answer (response : Async Response) : Async Action :=
    return .respond (guarded (← response))
  match head.method, path with
  | .delete, [] => app.granted sender.user project .owner fun grant => answer (app.deleteProject grant)
  | .put, ["name"] => app.granted sender.user project .owner fun grant => return readBody (app.renameProject grant)
  | .post, ["copy"] => app.granted sender.user project .viewer fun grant => return readBody (app.copyProject grant)
  | .get, ["members"] =>
    app.granted sender.user project .viewer fun _ => answer do
      return encoded ((← app.accounts.value).membersOf project)
  | .put, ["members", user] =>
    app.granted sender.user project .owner fun grant => return readBody (app.setRole grant user)
  | .delete, ["members", user] =>
    -- Anyone may leave.
    app.granted sender.user project (if user == sender.user then .viewer else .owner) fun _ =>
      answer (app.removeMember project user)
  | .get, ["links"] =>
    app.granted sender.user project .owner fun _ => answer do
      return encoded ((← app.accounts.value).linksOf project)
  | .post, ["links", role] =>
    app.granted sender.user project .owner fun grant => answer (withRole role (app.makeLink grant))
  | .delete, ["links", role] =>
    app.granted sender.user project .owner fun grant => answer (withRole role (app.removeLink grant))
  | .post, ["files"] =>
    app.granted sender.user project .editor fun grant =>
      return .readBody largestUpload fun content => do
        let some name := head.uri.query.get "name"
          | return guarded (refuse .badRequest "The file needs a name.")
        return guarded (← app.addFile grant (head.uri.query.get "parent") name content)
  | .put, ["files", doc] =>
    app.granted sender.user project .viewer fun reading => app.granted sender.user project .editor fun grant => do
      match ← app.rooms.readFile reading doc with
      | .ok file => return .readBody largestUpload fun content => return guarded (← app.replaceFile grant doc file content)
      | .error reason => return .respond (guarded (refuse .notFound reason))
  | .get, ["files", doc] =>
    app.granted sender.user project .viewer fun grant => answer (app.readFile grant doc)
  | .get, ["pdfs", name] =>
    app.granted sender.user project .viewer fun _ => answer do
      let missing := refuse .notFound "That PDF is gone. Compile the project again."
      return ((← readPdf (app.rooms.folderOf project).pdfs name).map forever).getD missing
  | .get, ["pages", name] =>
    app.granted sender.user project .viewer fun _ => answer do
      let some page ← readPdf (app.rooms.folderOf project).pages name | return refuse .notFound "That page has changed again."
      return page.withHeader (.mk "cache-control") "no-store"
  | .get, ["commands", name] =>
    app.granted sender.user project .viewer fun grant => answer (app.readCommands grant name)
  | .get, ["zip"] => app.granted sender.user project .viewer fun grant => app.sendZip grant
  | _, _ => answer (return nothing)
where
  nothing : Response := refuse .notFound "There is nothing here."
  withRole (name : String) (respond : Role → Async Response) : Async Response :=
    match Role.ofName? name with
    | some role => respond role
    | none => return nothing

private def routeApi (app : App) (head : Request.Head) (path : List String) : Async Action := do
  let answer (response : Response) : Async Action := return .respond (guarded response)
  match head.method, path with
  | .post, ["register"] => return readBody (app.register head)
  | .post, ["login"] => return readBody (app.checkPassword head)
  | _, _ =>
    let some sender ← app.senderOf head | answer (refuse .unauthorized "Log in first.")
    match head.method, path with
    | .post, ["logout"] => answer (← app.logOut head sender)
    | .get, ["account"] => answer (encoded (← app.accountOf sender.user))
    | .put, ["password"] => return readBody (app.changePassword sender)
    | .post, ["logout", "others"] => answer (← app.logOutOthers sender)
    | .get, ["git-passwords"] => answer (encoded ((← app.accounts.value).gitPasswordsOf sender.user))
    | .post, ["git-passwords"] => return readBody (app.makeGitPassword sender.user)
    | .delete, ["git-passwords", id] =>
      let isGone ← blocking (app.accounts.change (.removeGitKey sender.user id))
      answer (if isGone then done else refuse .notFound "You have no such password for Git any more.")
    | .post, ["join"] => return readBody (app.join sender)
    | .post, ["projects"] =>
      return readBody fun name => app.makeProject sender.user name fun folder _ => folder.create
    | .post, ["projects", "zip"] =>
      return .readBody largestZip fun zip => do
        let some name := head.uri.query.get "name"
          | return guarded (refuse .badRequest "The project needs a name.")
        return guarded (← app.makeProject sender.user name (Store.ProjectZip.unpack zip))
    | .get, ["templates"] => answer (encoded (← blocking app.templates.offered))
    | .post, ["projects", "templates", template] => return readBody (app.startProject sender.user template)
    | _, "projects" :: project :: path => app.routeProject head sender project path
    | _, _ => answer (refuse .notFound "There is nothing here.")

/-- The name and password that come with a request of `git`. If its address has only a name, it sends that with an empty password
before it asks for one. That is not a try, and nobody has such a password. -/
private def credentialsOf (head : Request.Head) : Option Credentials := do
  let value := (← head.headers.get? .authorization).value
  let (scheme, rest) := (value.takeWhile (· != ' '), value.dropWhile (· != ' '))
  guard (scheme.copy.toLower == "basic")
  let text ← String.fromUTF8? (← Base64.decode? rest.trimAscii.copy)
  let name := (text.takeWhile (· != ':')).copy
  let password := ((text.drop name.length).drop 1).copy
  guard !password.isEmpty
  return { name, password }

/-- Notes that a password for `git` is in use, unless that was noted within an hour. -/
private def noteUse (app : App) (key : GitKey) : Async Unit := do
  let time ← now
  unless key.used.any (time < · + 60 * 60 * 1000) do
    try discard <| blocking (app.accounts.change (.useGitKey key.id time))
    catch error => Store.note s!"cannot note that a password for Git was used: {error}"

/-- Goes on with whoever runs `git`. It asks people for their password once the server has refused a request without one. -/
private def identified (app : App) (head : Request.Head) (go : UserId → Async Action) : Async Action := do
  let refuse (response : Response) : Action :=
    .respond (guarded (response.withHeader (.mk "www-authenticate") "Basic realm=\"Typeproof\", charset=\"UTF-8\""))
  let some credentials := credentialsOf head | return refuse (Net.refuse .unauthorized "Give your name and password.")
  let { name := user, password } := credentials
  -- One that was taken back must not count as a try, or a computer that still has it would lock its owner out.
  if Store.isGitPassword password then
    let some key := (← app.accounts.value).gitKeys[hashOf password]?.filter (·.user == user)
      | return refuse (Net.refuse .unauthorized "That password for Git was taken back, or it belongs to someone else.")
    app.noteUse key
    return ← go user
  if let some known := (← app.accounts.value).passwords[user]? then
    if (← app.recognized.atomically get)[user]? == some (known, hashOf (known.salt ++ password)) then return ← go user
  match ← app.verify credentials with
  | .ok known =>
    app.recognized.atomically <| modify (·.insert user (known, hashOf (known.salt ++ password)))
    go user
  | .error response => return refuse response

/-- Before a push, Git LFS asks for the place where the large files go. It shows this message to people. -/
private def noLfs : Response :=
  let message := s!"This server does not have Git LFS. {Git.withoutLfs}"
  Response.ofBytes "application/vnd.git-lfs+json" (s!"\{\"message\": {message.quote}}").toUTF8 .notImplemented

/-- Answers `git`, which knows a project by an address that ends in any name. -/
private def routeGit (app : App) (head : Request.Head) (project : ProjectId) (path : List String) : Async Action := do
  let answer (response : Response) : Async Action := return .respond (guarded response)
  let with_ {role : Role} (go : Grant project role → Async Action) : Async Action :=
    app.identified head fun user => app.granted user project role go
  if path.dropWhile (· != "info") matches _ :: "lfs" :: _ then return ← answer noLfs
  match head.method, path.reverse with
  | .get, "refs" :: "info" :: _ =>
    match head.uri.query.get "service" with
    | some "git-upload-pack" => with_ fun grant => do answer (← app.clones.offer grant)
    | some "git-receive-pack" => with_ fun grant => do answer (← app.clones.expect grant)
    | _ => answer (refuse .forbidden "This server needs a newer version of Git.")
  | .post, "git-upload-pack" :: _ => with_ fun grant => return app.clones.fetch grant head
  | .post, "git-receive-pack" :: _ => with_ fun grant => return app.clones.push grant head
  -- Someone has opened the address in the browser.
  | .get, _ => answer (.redirect s!"/#{project}")
  | _, _ => answer (refuse .notFound "There is nothing here.")

/-- Opens what is kept in `data`, or starts it. The browser client is in the folder `site`. -/
def openAt (data site : FilePath) (names : List String) (compiler : Compiler) (dictionaries : Packages.Dictionaries)
    (compilesAtOnce : Nat) : IO App := do
  let projects := data / "projects"
  IO.FS.createDirAll projects
  if ← (unfinished data).pathExists then IO.FS.removeDirAll (unfinished data)
  let accounts ← Accounts.openIn data
  let rooms ← Rooms.new projects accounts compiler dictionaries compilesAtOnce
  let app : App := {
    data, accounts, names, rooms
    clones := ← Clones.new rooms
    templates := { trees := compiler.texmf, installer := compiler.packages }
    site := ← Site.openAt site
    logins := ← Attempts.new
    guesses := ← Attempts.new
    hashing := ← Std.Semaphore.new 4
    recognized := ← Std.Mutex.new ∅
    sockets := ← Std.Mutex.new ∅
    nextVisitor := ← IO.mkRef 0 }
  discard app.watchForPasswords.asTask
  return app

/-- Answers every request to the server. -/
def handler (app : App) : Http.Handler := fun head => do
  let answer (response : Response) : Async Action := return .respond (guarded response)
  unless app.isAddressed head do
    return ← answer (refuse .misdirectedRequest "This server does not go by that name.")
  let isReading := head.method == .get || head.method == .head
  let path := head.uri.path.toDecodedSegments.toList
  unless isFromHere head || isReading && path != ["socket"] do
    return ← answer (refuse .forbidden "That request comes from another site.")
  match path with
  | ["socket"] =>
    match ← app.senderOf head with
    | some sender =>
      if head.uri.query.get "build" == some app.site.build then app.openSocket sender else return turnAway
    | none => answer (refuse .unauthorized "Log in first.")
  | "api" :: path => app.routeApi head path
  | "git" :: project :: path => app.routeGit head project path
  | path =>
    if isReading then answer (← blocking (app.site.respond head path))
    else answer (refuse .methodNotAllowed "There is nothing to change here.")

end App

end Net
