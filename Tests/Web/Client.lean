import Collab.Discussion
import Latex.Index
import Pdf.Sources
import Tests.Web.Browser
import Tests.Web.Check
import Web.Host

/-! The whole client in a browser that only follows commands, with a server that answers from memory. -/

open Web Collab

namespace WebTests

/-- A connection, as the server knows it. -/
structure Visitor where
  /-- What the edits that come over it are known by. -/
  session : SessionId
  following : List DocId := []
  /-- Where the person with the page is, as far as the server knows. -/
  presence : Presence := {}
deriving Inhabited

/-- A server with one project. -/
structure Backend where
  user : Option UserId := none
  /-- Everyone has the same one. -/
  password : String := "engine"
  gitPasswords : List GitPassword := []
  projects : List ProjectInfo := [{ id := "p1", name := "Thesis", role := .owner }]
  /-- What a new project can start with. -/
  templates : List Template := [.article,
    { id := "ieee-conference", name := "IEEE conference", group := "Papers", about := "IEEEtran" },
    { id := "ieee-journal", name := "IEEE journal", group := "Papers", about := "IEEEtran", isHere := false },
    { id := "moderncv", name := "Modern CV", group := "Résumés", about := "moderncv" },
    { id := "resume", name := "Résumé", group := "Résumés", about := "A student’s CV on one page" }]
  members : List Member := [{ user := "ada", role := .owner }, { user := "grace", role := .editor }]
  links : List Link := []
  tree : FileTree := ∅
  docs : Std.HashMap DocId Document := {}
  sessions : Nat := 0
  visitors : List (SocketId × Visitor) := []
  /-- What the next compile says. It succeeds if there is nothing to say. -/
  log : String := ""
  requests : List String := []
  /-- What everyone in the project has yet to hear. -/
  news : List ServerMessage := []
  /-- The text of every file whenever something was compiled. -/
  compiled : List String := []
  /-- The main file, if someone chose one. -/
  root : Option DocId := none
  /-- The files that were compiled as the main one, the last one first. -/
  roots : List DocId := []
  /-- What time it is. -/
  now : Time := 0
  /-- How far ahead of UTC the clocks were of those who compiled something, the last one first. -/
  offsets : List (Option Int) := []
  /-- Which build of the client it belongs to. It turns away the pages of others. -/
  build : Nat := 0
  /-- The commands that the document had when it was last compiled. -/
  commands : Option String := none
  /-- What the next compile makes. -/
  pdf : Option ByteArray := none
  /-- Where everything in that comes from. -/
  sources : Option Pdf.Sources := none
  /-- Other PDFs by their names, such as the pages that are made while people type. -/
  lone : List (String × Option ByteArray × Option Pdf.Sources) := []
  /-- Whether a compile goes on until the test says what comes of it. -/
  isSlow : Bool := false
  /-- The main file whose PDF it keeps up to date without being asked. -/
  followed : Option DocId := none
  /-- The words that are wrong in every language, each with what it suggests for it. -/
  wrong : List (String × List String) := []
  /-- The words that the project has learned. -/
  learned : List String := []
  /-- The words that it was asked for, by their dictionaries, the last ones first. -/
  checked : List (String × List String) := []
  /-- Everyone else who is here, and where. -/
  others : List (UserId × Presence) := []
  /-- What people say about the text, and where that is. -/
  discussions : Discussions := ∅
  places : Whereabouts := {}
  /-- What people should know about the next file that they upload in the place of another one. -/
  uploadNotice : Option String := none
  /-- Whether its disk has no room for an edit of this file, or without one, for a comment. -/
  isFullFor : Option DocId → Bool := fun _ => false
deriving Inhabited

namespace Backend

def origin (backend : Backend) (author : UserId) (session : SessionId := author) : Origin :=
  { author, session, time := backend.now }

def answered {α : Type} [Codec α] (content : α) : Response :=
  { status := 200, headers := #[], body := encode content }

def done : Response := { status := 204, headers := #[], body := .empty }

def refused (status : Nat) (reason : String) : Response :=
  { status, headers := #[], body := s!"{reason}\n".toUTF8 }

def answer (backend : Backend) (method url : String) (body : Body) : Backend × Response :=
  let backend := { backend with requests := s!"{method} {url}" :: backend.requests }
  let account (user : UserId) : Response :=
    answered ({ user, projects := backend.projects } : Account)
  let makeProject (data : ByteArray) : Backend × Response :=
    match (decode data : Option String) with
    | some name =>
      let project : ProjectInfo := { id := s!"p{backend.projects.length + 1}", name, role := .owner }
      ({ backend with projects := backend.projects ++ [project] }, answered project)
    | none => (backend, refused 400 "That makes no sense.")
  let path := (url.splitOn "/").drop 2
  if backend.user.isNone && (path matches "password" :: _ | "git-passwords" :: _ | ["logout", "others"]) then
    (backend, refused 401 "Log in first.")
  else match method, path, body with
  | "GET", ["account"], _ =>
    (backend, (backend.user.map account).getD (refused 401 "Nobody is signed in."))
  | "POST", ["login"], .bytes data | "POST", ["register"], .bytes data =>
    match (decode data : Option Credentials) with
    | some { name, password } =>
      if path == ["register"] && backend.members.any (·.user == name) then (backend, refused 409 "That name is taken.")
      else if password == backend.password then ({ backend with user := some name }, account name)
      else (backend, refused 401 "That name and password do not belong together.")
    | none => (backend, refused 400 "That makes no sense.")
  | "POST", ["logout"], _ => ({ backend with user := none }, done)
  | "POST", ["logout", "others"], _ => (backend, done)
  | "PUT", ["password"], .bytes data =>
    match (decode data : Option PasswordChange) with
    | some { current, next } =>
      if current == backend.password then ({ backend with password := next }, done)
      else (backend, refused 403 "That is not the password that you have now.")
    | none => (backend, refused 400 "That makes no sense.")
  | "GET", ["git-passwords"], _ => (backend, answered backend.gitPasswords)
  | "POST", ["git-passwords"], .bytes data =>
    let made : GitPassword := { id := s!"key{backend.requests.length}", name := (decode data).getD "", made := backend.now }
    if GitPassword.longestName < made.name.length then
      (backend, refused 422 "A password for Git has a name of 1 to 100 characters.")
    else ({ backend with gitPasswords := made :: backend.gitPasswords }, answered (s!"typeproof_{made.id}", made))
  | "DELETE", ["git-passwords", id], _ =>
    if backend.gitPasswords.any (·.id == id) then
      ({ backend with gitPasswords := backend.gitPasswords.filter (·.id != id) }, done)
    else (backend, refused 404 "You have no such password for Git any more.")
  | "POST", ["join"], .bytes data =>
    match backend.links.find? (some ·.secret == decode data) with
    | some { role, .. } =>
      let project : ProjectInfo := { id := "p1", name := "Thesis", role }
      let others := backend.projects.filter (·.id != project.id)
      ({ backend with projects := others ++ [project] }, answered project)
    | none => (backend, refused 404 "That link is off.")
  | "GET", ["templates"], _ => (backend, answered backend.templates)
  | "POST", ["projects"], .bytes data => makeProject data
  | "POST", ["projects", "templates", id], .bytes data =>
    if backend.templates.any (·.id == id) then makeProject data else (backend, refused 422 "There is no such template.")
  | "PUT", ["projects", id, "name"], .bytes data =>
    let name := (decode data).getD ""
    if ProjectInfo.longestName < name.length then (backend, refused 422 "A project has a name of 1 to 100 characters.")
    else
      let projects := backend.projects.map fun project => if project.id == id then { project with name } else project
      ({ backend with projects }, done)
  | "POST", ["projects", _, "copy"], .bytes data =>
    let project : ProjectInfo := { id := "copied", name := (decode data).getD "", role := .owner }
    ({ backend with projects := backend.projects ++ [project] }, answered project)
  | "GET", ["projects", _, "commands", _], _ =>
    (backend, { done with status := 200, body := (backend.commands.getD "").toUTF8 })
  | "GET", ["projects", _, "files", doc], _ =>
    match backend.docs[doc]? with
    | some document => (backend, { done with status := 200, body := document.text.toString.toUTF8 })
    | none => (backend, refused 404 "That file is gone.")
  | "GET", ["projects", _, "pdfs", name], _ =>
    let (pdf, sources) := (backend.lone.lookup ((name.splitOn ".").headD "")).getD (backend.pdf, backend.sources)
    let content := if name.endsWith ".sources" then sources.map (·.encode) else pdf
    (backend, (content.map ({ done with status := 200, body := · })).getD (refused 404 "That PDF is gone."))
  | "POST", ["projects", path], .file _ =>
    let name := ((path.dropPrefix? "zip?name=").map (·.copy)).getD ""
    if name == "broken" then (backend, refused 422 "That is not a zip.")
    else
      let project : ProjectInfo := { id := "zipped", name, role := .owner }
      ({ backend with projects := backend.projects ++ [project] }, answered project)
  | "DELETE", ["projects", id], _ =>
    ({ backend with projects := backend.projects.filter (·.id != id) }, done)
  | "POST", ["projects", _, _], .file _ | "POST", ["projects", _, _], .none => (backend, answered "upload")
  | "PUT", ["projects", _, "files", doc], .file _ =>
    -- What the file has does not get as far as this. A text is still the same document, and anything else is a new file.
    if backend.docs.contains doc then (backend, answered (doc, backend.uploadNotice))
    else
      let change : TreeChange := .replace doc s!"{doc}-new"
      match backend.tree.change change with
      | some tree => ({ backend with tree, news := [.treeChanged "ada" change] }, answered (s!"{doc}-new", backend.uploadNotice))
      | none => (backend, refused 409 "Someone has deleted this file meanwhile.")
  | "POST", ["projects", _, "files?name=main.tex"], .bytes data =>
    let change : TreeChange := .create "start" { parent := none, name := "main.tex", kind := .file }
    match backend.tree.change change with
    | some tree =>
      let docs := backend.docs.insert "start" (.ofText (.ofString (String.fromUTF8Lossy data)))
      ({ backend with tree, docs, news := [.treeChanged "ada" change] }, answered "start")
    | none => (backend, refused 409 "That name is taken.")
  | "GET", ["projects", _, "members"], _ => (backend, answered backend.members)
  | "PUT", ["projects", id, "members", user], .bytes data =>
    if !backend.projects.any fun project => project.id == id && project.role == .owner then
      (backend, refused 403 "Only an owner can do that.")
    else if user == "nobody" then (backend, refused 404 "Nobody has that name.")
    else
      let role := (decode data).getD .viewer
      let others := backend.members.filter (·.user != user)
      ({ backend with members := others ++ [{ user, role }], news := [.membersChanged] }, done)
  | "DELETE", ["projects", _, "members", user], _ =>
    ({ backend with members := backend.members.filter (·.user != user), news := [.membersChanged] }, done)
  | "GET", ["projects", _, "links"], _ => (backend, answered backend.links)
  | "POST", ["projects", _, "links", role], _ =>
    let link : Link := { role := (Role.ofName? role).getD .viewer, secret := s!"secret{backend.requests.length}" }
    ({ backend with links := link :: backend.links }, answered link)
  | "DELETE", ["projects", _, "links", role], _ =>
    ({ backend with links := backend.links.filter (·.role.name != role) }, done)
  | _, _, _ => (backend, refused 404 "There is nothing here.")

def role (backend : Backend) (project : ProjectId := "p1") : Role :=
  ((backend.projects.find? (·.id == project)).map (·.role)).getD .viewer

/-- What people hear of something about a file. Only those who may comment hear what others suggest. -/
def heard (backend : Backend) (message : ServerMessage) : ServerMessage :=
  if backend.role.covers .commenter then message else message.withoutSuggestions

/-- Who is here, as everyone hears of it. -/
def people (backend : Backend) : ServerMessage :=
  let own := backend.visitors.map fun (_, visitor) => (backend.user.getD "", visitor.presence)
  .people ((own ++ backend.others).map fun (user, presence) => (user, presence.doc))

/-- The colours of the members. -/
def colours (backend : Backend) : ServerMessage := .colours (coloursOf (backend.members.map (·.user)))

/-- Where the carets of the others are in a file. -/
def carets (backend : Backend) (doc : DocId) : List ServerMessage :=
  backend.others.filterMap fun (user, presence) =>
    if presence.doc == some doc then presence.caret.map (.cursor doc user ·) else none

/-- What everyone who follows a file hears about an edit of it. -/
def announce (backend : Backend) (doc : DocId) (revision : Revision) (entry : Entry) :
    List (SocketId × ServerMessage) :=
  (backend.visitors.filter (·.2.following.contains doc)).map fun (socket, visitor) =>
    (socket, backend.heard (entry.announce doc revision visitor.session))

/-- What people say, with the file that each comment is in now. -/
def commentsNow (backend : Backend) (names : CommentId → Bool) : List (CommentId × Option Comment) :=
  backend.places.all.toList.filterMap fun (id, doc, _) => do
    guard (names id)
    return (id, some { (← backend.discussions[id]?).comment with doc })

/-- What everyone hears about some comments that have changed, if they may. -/
def discussed (backend : Backend) (names : Array CommentId) : List (SocketId × ServerMessage) :=
  if names.isEmpty || !backend.role.covers .commenter then []
  else
    let gone := names.toList.filterMap fun id => if backend.discussions.contains id then none else some (id, none)
    let news := backend.commentsNow names.contains ++ gone
    backend.visitors.flatMap fun (socket, { following, .. }) =>
      (socket, .comments false news) :: backend.places.all.toList.filterMap fun (id, doc, mark) => do
        guard (names.contains id && following.contains doc)
        return (socket, .marks doc (← backend.docs[doc]?).revision [(id, ← mark)])

/-- Takes over a file after an edit, and the comments with it. The edit goes to everyone who follows the file. -/
def spread (backend : Backend) (doc : DocId) (document : Document) (entry : Entry) :
    Backend × List (SocketId × ServerMessage) :=
  let heard := backend.announce doc document.revision entry
  let (places, moved) := backend.places.edit backend.discussions doc document
  let { author, session, .. } := entry.origin
  let backend := { backend with
    docs := backend.docs.insert doc document, places
    others := backend.others.map fun (user, presence) => (user, presence.follow doc entry.op (user == author))
    visitors := backend.visitors.map fun (socket, visitor) =>
      (socket, { visitor with presence := visitor.presence.follow doc entry.op (visitor.session == session) }) }
  (backend, heard ++ backend.discussed moved)

/-- Somebody does something with a comment. -/
def comment (backend : Backend) (user : UserId) (isOwner : Bool) (id : DeedId) (name : CommentId) (deed : Collab.Deed) :
    Except String (Backend × List (SocketId × ServerMessage)) := do
  if !(← backend.discussions.check user isOwner id name deed) then return (backend, [])
  let about ← match deed with
    | .start doc revision span _ =>
      match backend.docs[doc]?.bind (·.textAt revision) with
      | some text => pure (Excerpt.of text span)
      | none => throw "The file has no such revision."
    | _ => pure default
  let entry : DeedEntry := { id, comment := name, user, time := backend.now, deed, about }
  let discussions := (backend.discussions.step entry).getD backend.discussions
  let places := match deed, discussions.contains name with
    | .start doc revision span _, _ => backend.places.start doc ((backend.docs[doc]?).getD default) revision name span
    | _, true => backend.places
    | _, false => backend.places.remove name
  let backend := { backend with discussions, places }
  return (backend, backend.discussed #[name])

/-- What the server does about a message, and what it says over which connection. -/
def receive (backend : Backend) (socket : SocketId) (user : UserId) (message : ClientMessage) :
    Backend × List (SocketId × ServerMessage) :=
  let visitor := (backend.visitors.lookup socket).getD default
  let meet (visitor : Visitor) : Backend :=
    { backend with visitors := (socket, visitor) :: backend.visitors.filter (·.1 != socket) }
  let tell (backend : Backend) (messages : List ServerMessage) : Backend × List (SocketId × ServerMessage) :=
    (backend, messages.map (socket, ·))
  let discuss (visitor : Visitor) (doc : DocId) (message : ClientMessage := message) (opens := true)
      (nothing := "The file has no such revision.") : Backend × List (SocketId × ServerMessage) :=
    match backend.docs[doc]? with
    | none => tell backend [.failed "That file is not text."]
    | some document =>
      let refused (reason : String) : ServerMessage := if message.edited?.isSome then .refused doc reason else .failed reason
      if !backend.tree.nodes.contains doc then tell backend [refused "That file is not in this project."] else
      let backend := meet visitor
      let marks (backend : Backend) (document : Document) : List (SocketId × ServerMessage) :=
        let isDue := message matches .resume .. || message matches .openDoc _ && !backend.discussions.isEmpty
        if isDue && backend.role.covers .commenter then
          [(socket, .marks doc document.revision ((backend.places.files[doc]?.map (·.marks)).getD #[]).toList)]
        else []
      let carets (backend : Backend) : List (SocketId × ServerMessage) := (backend.carets doc).map (socket, ·)
      match document.receive doc (backend.origin user visitor.session) message with
      | (document, some { messages, entry }) =>
        let before := if message matches .openDoc _ then carets backend else []
        let (backend, heard) := match entry with
          | some entry =>
            if backend.isFullFor (some doc) then tell backend [.postponed doc] else backend.spread doc document entry
          | none => ({ backend with docs := backend.docs.insert doc document }, [])
        let after := if message matches .resume .. then carets backend else []
        (backend, before ++ messages.map (fun message => (socket, backend.heard message)) ++ heard ++ after ++ marks backend document)
      | (_, none) =>
        if !opens then tell backend [.failed nothing]
        else tell (meet { visitor with following := visitor.following.erase doc }) [.differs doc]
  let follow (visitor : Visitor) (doc : DocId) : Visitor :=
    { visitor with following := doc :: visitor.following.erase doc }
  let refuseEdit (visitor : Visitor) (doc : DocId) (reason : String) : Backend × List (SocketId × ServerMessage) :=
    let (backend, heard) := discuss visitor doc (.openDoc doc)
    (backend, (socket, .refused doc reason) :: heard)
  let refusal := "Your role in this project does not allow that."
  if !(message matches .join _) && !backend.role.covers (message.needs user) then
    let (backend, heard) := match message with
      | .comment id .. => tell backend [.settled id (some refusal)]
      | .submit doc .. => refuseEdit (follow visitor doc) doc refusal
      | .resume session doc revision fingerprint (some _) =>
        let visitor := follow { visitor with session } doc
        if ((backend.docs[doc]?).map (·.since revision)).any (·.any (·.origin.session == session)) then
          discuss visitor doc (.resume session doc revision fingerprint none)
        else refuseEdit visitor doc refusal
      | _ => tell backend [.failed refusal]
    (backend, (socket, .role backend.role) :: heard)
  else if let some doc := message.touched?.filter fun doc => backend.tree.nodes.contains doc && !visitor.following.contains doc then
    tell backend [if let .comment id .. := message then .settled id (some "The text that this is about is gone.") else .differs doc]
  else match message with
  | .join project =>
    if !backend.projects.any (·.id == project) then tell backend [.failed "There is no such project."]
    else
      let sessions := backend.sessions + 1
      let session := s!"s{sessions}"
      let backend := { meet { session } with sessions }
      tell backend <|
        [.session session, .joined user [], .role (backend.role project), .tree backend.tree.nodes.toList,
            .learnedWords backend.learned, backend.colours] ++
          (if backend.discussions.isEmpty || !backend.role.covers .commenter then []
            else [.comments true (backend.commentsNow fun _ => true)]) ++
          (backend.root.map ServerMessage.root).toList ++
          (backend.commands.map fun _ => .commands s!"/api/projects/{project}/commands/1").toList ++ [backend.people]
  | .setRoot doc => tell { backend with root := some doc } [.root doc]
  | .openDoc doc | .submit doc .. => discuss (follow visitor doc) doc
  | .readHistory doc | .readRevision doc _ | .readChanges doc _ | .restore doc _ => discuss visitor doc (opens := false)
  | .accept doc _ | .reject doc _ =>
    discuss visitor doc (opens := false) (nothing := "Somebody has decided about that already.")
  | .reopen doc _ => discuss visitor doc (opens := false) (nothing := "That cannot be taken back any more.")
  | .resume session doc .. => discuss (follow { visitor with session } doc) doc
  | .ping => tell backend [.pong]
  | .changeTree change =>
    match backend.tree.change change with
    | some tree =>
      let docs := match change with
        | .create id { kind := .file, .. } => backend.docs.insert id (.ofText (.ofString ""))
        | _ => backend.docs
      tell { backend with tree, docs } [.treeChanged user change]
    | none => tell backend [.failed "That cannot be done."]
  | .follow none _ => tell { backend with followed := none } []
  | .compile root utcOffset | .follow (some root) utcOffset =>
    let backend := { backend with followed := if message matches .follow .. then some root else backend.followed }
    let texts := backend.docs.toList.map (·.2.text.toString)
    let address := backend.pdf.map fun _ => s!"/api/projects/p1/pdfs/{backend.roots.length}.pdf"
    tell { backend with
        compiled := texts ++ backend.compiled, roots := root :: backend.roots, offsets := utcOffset :: backend.offsets }
      (.heard :: if backend.isSlow then [] else [.compiled backend.log.isEmpty backend.log address])
  | .stop => tell backend [.heard]
  | .place doc caret =>
    let caret := do
      let document ← backend.docs[← doc.filter visitor.following.contains]?
      let (revision, position) ← caret
      return (document.since revision).foldl (fun position { op, .. } => shift op position .before) position
    tell (meet { visitor with presence := { doc, caret } }) []
  | .readIndex known => tell backend [.index (backend.tree.files.filterMap fun (doc, path) => do
      let document ← backend.docs[doc]?
      guard (Latex.hasIndex path && known.lookup doc != some document.revision)
      return (doc, document.revision, Latex.index path document.text.toString))]
  | .checkWords language words =>
    tell { backend with checked := (language, words) :: backend.checked }
      [.misspelled language words (words.filter (backend.wrong.lookup · |>.isSome))]
  | .suggestWords language word => tell backend [.suggestions language word ((backend.wrong.lookup word).getD [])]
  | .learnWord word isLearned =>
    let others := backend.learned.erase word
    let learned := if isLearned then others ++ [word] else others
    tell { backend with learned } [.learnedWords learned]
  | .comment id name deed =>
    match backend.comment user (backend.role == .owner) id name deed with
    | .error reason => tell backend [.settled id (some reason)]
    | .ok (after, heard) =>
      if backend.isFullFor none then tell backend [.postponed none] else (after, heard ++ [(socket, .settled id none)])

end Backend

/-- The client, its browser, the server, and what is on its way between them. -/
structure Session where
  host : Host
  browser : Browser
  backend : Backend
  outgoing : List Command := []
  incoming : List Event := []
  /-- Whether nothing gets through between the client and the server. -/
  isCut : Bool := false
  /-- What pages that are gone have left in the browser's storage. -/
  left : List (String × ByteArray) := []
  /-- The build that the page belongs to. -/
  build : Nat := 0
  /-- Connections on which the server listens to nothing. -/
  turnedAway : List SocketId := []

/-- A window of which everything shows, unless a keyboard covers its lower part. -/
def windowOf (width height : Float) (covered : Float := 0) : View :=
  { left := 0, top := 0, width, height := height - covered, contentWidth := width, contentHeight := height }

namespace Session

def environment (fragment : String := "") (language : String := "en") (utcOffset : Int := 0)
    (note : Option ByteArray := none) (settings : Option String := none) (platform : String := "MacIntel") : Environment := {
  location := { origin := "http://localhost", path := "/", fragment }, language, platform
  time := 0, utcOffset, view := windowOf 1440 900, pixelRatio := 2, dark := false, note, settings }

mutual

/-- Lets the client do something, and handle the events that the browser sends when the client moves the focus. -/
partial def run (session : Session) (step : Host → Host × Array Command) : Session :=
  let (host, commands) := step session.host
  let asks := commands.toList.filter fun
    | .fetch .. | .openSocket .. | .send .. | .readClock _ | .inherit => true
    | _ => false
  let browser := session.browser.runAll commands
  let session := { session with
    host, browser := { browser with focused := session.browser.focused }, outgoing := session.outgoing ++ asks
  }.moveFocus browser.focused
  let session := commands.foldl (init := session) fun
    | session, .remind name => session.run (·.step (.reminded (session.browser.noteOf name)))
    | session, _ => session
  if session.browser.disk == .slow then session else session.turnAll

/-- The browser's storage does the next thing that the client has asked it for. -/
partial def turn (session : Session) : Session :=
  let (browser, event?) := session.browser.turn
  event?.elim session fun event => { session with browser }.run (·.step event)

partial def turnAll (session : Session) : Session :=
  if session.browser.writing.isEmpty then session else session.turn.turnAll

/-- Something else gets the focus, or nothing, and the browser tells the client. -/
partial def moveFocus (session : Session) (new : Option NodeId) : Session :=
  let old := session.browser.focused
  let session := { session with browser := { session.browser with focused := new } }
  let tell (session : Session) (kind : EventKind) (node? : Option NodeId) : Session :=
    match node?.filter fun node => (session.browser.nodes[node]?).any (·.listeners.contains kind) with
    | some node => session.run (·.step (.dom kind node node .none))
    | none => session
  if old == new then session
  else
    let session := tell (tell session .blur old) .focus new
    new.elim session fun node => session.run (·.step (.dom .focusIn NodeId.window node .none))

end

/-- Lets the client handle an event. -/
def happen (session : Session) (event : Event) : Session := session.run (·.step event)

def start (backend : Backend) (fragment : String := "") (language : String := "en")
    (left : List (String × ByteArray) := []) (utcOffset : Int := 0) (note : Option ByteArray := none)
    (settings : Option String := none) (platform : String := "MacIntel") : Session :=
  let (host, commands) := Host.start
  let session : Session := {
    host, browser := Browser.runAll { kept := settings } commands, backend, left, build := backend.build }
  session.happen (.environment (environment fragment language utcOffset note settings platform))

/-- The connection on which the open project is. -/
def socket (session : Session) : Option SocketId := (session.host.socket? .project).map (·.id)

/-- The server, or the browser, deals with the next thing that the client asked for. -/
def serve (session : Session) : Session :=
  match session.outgoing with
  | [] => session
  | command :: outgoing =>
    let session := { session with outgoing }
    let hear (session : Session) (news : List Event) : Session :=
      { session with incoming := session.incoming ++ news }
    match command, session.isCut with
    | .readClock times, _ =>
      -- An hour ahead of UTC.
      hear session [.clock (session.backend.now.toFloat, 60) (times.map (·, 60))]
    | .inherit, _ =>
      let browser := { session.browser with stored := session.browser.stored ++ session.left }
      hear { session with browser, left := [] } (session.left.map fun (name, data) => .inherited name data)
    | .fetch id .., true => hear session [.requestFailed id "offline"]
    | .openSocket socket _, true => hear session [.socketClosed socket 1006 ""]
    | .fetch id method url _ body, false =>
      let (backend, response) := session.backend.answer method url body
      let news := backend.news.map fun message => .socketMessage (session.socket.getD 0) (encode message)
      hear { session with backend := { backend with news := [] } } (.responded id response :: news)
    | .openSocket socket _, false =>
      if session.build == session.backend.build then hear session [.socketOpened socket]
      else hear { session with turnedAway := socket :: session.turnedAway } [
        .socketOpened socket, .socketMessage socket (encode ServerMessage.outdated),
        .socketClosed socket 1000 "This page is outdated."]
    | .send socket data, false =>
      if session.turnedAway.contains socket then session else match (decode data : Option ClientMessage), session.backend.user with
      | some message, some user =>
        let (backend, replies) := session.backend.receive socket user message
        hear { session with backend } (replies.map fun (socket, reply) => .socketMessage socket (encode reply))
      | _, _ => session
    | _, _ => session

/-- The client hears the next thing that the server said. -/
def hear (session : Session) : Session :=
  match session.incoming with
  | [] => session
  | event :: incoming => { session with incoming }.happen event

/-- The server deals with all that the client asked for, and nothing of its answers has arrived. -/
partial def serveAll (session : Session) : Session :=
  if session.outgoing.isEmpty then session else session.serve.serveAll

/-- Waits until everything has arrived. -/
partial def settle (session : Session) : Session :=
  if !session.outgoing.isEmpty then session.serve.settle
  else if !session.incoming.isEmpty then session.hear.settle
  else session

/-- The server says something without being asked. -/
def announce (session : Session) (message : ServerMessage) : Session :=
  match session.socket with
  | some socket =>
    { session with incoming := session.incoming ++ [.socketMessage socket (encode message)] }
  | none => session

/-- Something has changed on the server, and everyone is about to hear of it. -/
private def learn (session : Session) (news : Backend × List (SocketId × ServerMessage)) : Session :=
  let (backend, news) := news
  { session with
    backend, incoming := session.incoming ++ news.map fun (socket, message) => .socketMessage socket (encode message) }

/-- Someone else sends the server a message about a file. -/
def ask (session : Session) (author : UserId) (doc : DocId) (message : ClientMessage) : Session :=
  let document := (session.backend.docs[doc]?).getD default
  match document.receive doc (session.backend.origin author) message with
  | (document, some { entry := some entry, .. }) => session.learn (session.backend.spread doc document entry)
  | _ => session

/-- Someone else changes a file. -/
def remote (session : Session) (author : UserId) (doc : DocId) (op : Op) (manner : Manner := .edit []) : Session :=
  session.ask author doc (.submit doc (((session.backend.docs[doc]?).map (·.revision)).getD 0) { op, manner })

/-- Someone else goes somewhere, or leaves if that is nowhere. -/
def send (session : Session) (user : UserId) (presence : Option Presence) : Session :=
  let backend := session.backend
  let others := match presence, backend.others.lookup user with
    | none, _ => backend.others.filter (·.1 != user)
    | some presence, none => backend.others ++ [(user, presence)]
    | some presence, some _ => backend.others.map fun other => if other.1 == user then (user, presence) else other
  let backend := { backend with others }
  session.learn (backend, backend.visitors.flatMap fun (socket, { following, .. }) =>
    (socket, backend.people) :: match presence with
      | some { doc := some doc, caret := some caret } => if following.contains doc then [(socket, .cursor doc user caret)] else []
      | _ => [])

/-- A moment passes after the person has gone somewhere. -/
def linger (session : Session) : Session := (session.happen (.timer Alarm.sendPlace.timer)).settle

/-- Where the server thinks that the person is. -/
def presence (session : Session) : Presence := (session.backend.visitors.head?.map (·.2.presence)).getD {}

/-- Someone else does something with a comment. -/
def comment (session : Session) (author : UserId) (id : DeedId) (name : CommentId) (deed : Collab.Deed) : Session :=
  match session.backend.comment author false id name deed with
  | .ok news => session.learn news
  | .error reason => { session with browser := session.browser.mistake reason }

/-- Somebody gives the person another role. Their page hears of it when it is told, or when the server does not take something from
it. -/
def appoint (session : Session) (role : Role) : Session :=
  let projects := session.backend.projects.map fun project => if project.id == "p1" then { project with role } else project
  { session with backend := { session.backend with projects } }

/-- The same, and the server tells their page. -/
def give (session : Session) (role : Role) : Session :=
  let session := session.appoint role
  session.learn (session.backend, session.backend.visitors.map fun (socket, _) => (socket, .role role))

/-- All connections break, and whatever was on its way between the client and the server is lost. -/
def lose (session : Session) : Session :=
  let backend := { session.backend with visitors := [] }
  let outgoing := session.outgoing.filter fun
    | .readClock _ | .inherit => true
    | _ => false
  let failures := session.outgoing.filterMap fun
    | .fetch id .. => some (.requestFailed id "offline")
    | _ => none
  let incoming := failures ++ session.incoming.filterMap fun
    | .responded id _ => some (.requestFailed id "offline")
    | event@(.clock ..) | event@(.inherited ..) | event@(.requestFailed ..) => some event
    | _ => none
  session.host.sockets.foldl (init := { session with backend, outgoing, incoming })
    fun session socket => session.happen (.socketClosed socket.id 1006 "")

/-- The client connects again after a while. -/
def reconnect (session : Session) : Session :=
  (session.happen (.timer Alarm.reconnect.timer)).settle

/-- The server ends the connection because the client may not have it. -/
def dismiss (session : Session) (reason : String) : Session :=
  match session.socket with
  | some socket => (session.happen (.socketClosed socket 1008 reason)).settle
  | none => session

/-! ### What the page says -/

partial def words (session : Session) (node : NodeId := NodeId.body) : String :=
  match session.browser.nodes[node]? with
  | some element => element.text ++ String.join (element.children.toList.map (session.words ·))
  | none => ""

def says (session : Session) (text : String) : Bool := (session.words.splitOn text).length > 1

/-- Every element that `p` holds for, from the top of the page down. -/
partial def elements (session : Session) (p : NodeId → Element → Bool) (node : NodeId := NodeId.body) :
    List NodeId :=
  match session.browser.nodes[node]? with
  | some element =>
    (if p node element then [node] else []) ++ element.children.toList.flatMap (session.elements p ·)
  | none => []

/-- The classes of the caret that belongs to someone else. -/
def peerClasses (session : Session) (user : UserId) : Option String := do
  let name ← (session.elements fun _ element =>
    element.settings.contains ("class", "peer-name") && element.text == user).head?
  (← session.browser.nodes[(← session.browser.nodes[name]?).parent.getD 0]?).settings.lookup "class"

/-- The innermost element with this label, or with exactly these words. -/
def called (session : Session) (name : String) : Option NodeId :=
  (session.elements fun node element =>
    element.settings.contains ("aria-label", name) || element.settings.contains ("name", name) ||
      session.words node == name).getLast?

def workspace (session : Session) : Workspace :=
  (session.host.app.page.workspace?).getD default

/-- Where the carets of the others are drawn in the text on screen. -/
def carets (session : Session) : List (UserId × Nat) :=
  match session.workspace.source.shown? with
  | none => []
  | some { editor, .. } =>
    (session.elements fun _ element => (element.settings.lookup "class").any (·.startsWith "peer ")).filterMap fun node => do
      let { settings, children, .. } ← session.browser.nodes[node]?
      let number (name unit : String) : Option Nat := do ((← settings.lookup name).dropEnd unit.length).toNat?
      let name ← session.browser.nodes[(← children[0]?)]?
      return (name.text, editor.shown.positionAt ((← number "~top" "px") / Frame.rowHeight) (← number "~left" "ch").toFloat)

/-- What the letters at the top say about the others. -/
def faces (session : Session) : List String :=
  (session.elements fun _ element => (element.settings.lookup "class").any (·.startsWith "face")).filterMap fun node =>
    (session.browser.nodes[node]?).bind (·.settings.lookup "title")

/-- The text in the editor, with the caret marked. -/
def text (session : Session) : String :=
  match session.workspace.source.shown? with
  | some file =>
    let text := file.editor.sheet.buffer.toString
    let caret := file.editor.selections.main.head
    (text.take caret).copy ++ "|" ++ (text.drop caret).copy
  | none => ""

/-- The text that lies under each rectangle of this class in the editor. -/
def under (session : Session) (kind : String) : List String :=
  match session.workspace.source.shown? with
  | none => []
  | some { editor, .. } =>
    (session.elements fun _ element => element.settings.contains ("class", kind)).map fun node =>
      let number (name unit : String) : Nat :=
        (((session.browser.nodes[node]?).bind (·.settings.lookup name)).bind fun value => (value.dropEnd unit.length).toNat?).getD 0
      let start := editor.shown.positionAt (number "~top" "px" / Frame.rowHeight) (number "~left" "ch").toFloat
      editor.shown.buffer.slice start (start + number "~width" "ch")

/-- The text of a file as the server has it. -/
def stored (session : Session) (doc : DocId) : String :=
  ((session.backend.docs[doc]?).map (·.text.toString)).getD ""

/-! ### What the person does -/

/-- Sends an event to an element, then to each one around it that listens, and last to the window. Some only concern the element
itself. -/
def dispatch (session : Session) (kind : EventKind) (target : NodeId) (detail : Detail) : Session :=
  let session := { session with browser := { session.browser with other := #[] } }
  let bubbles := !(kind matches .resize | .scroll | .focus | .blur | .pointerEnter | .pointerLeave)
  (path target (if bubbles then 100 else 1)).foldl (init := session) fun session node =>
    let isHeard := (session.browser.nodes[node]?).any (·.listeners.contains kind)
    if isHeard && !session.browser.other.contains .stopPropagation then
      session.happen (.dom kind node target detail)
    else session
where
  path (node : NodeId) : Nat → List NodeId
    | 0 => []
    | limit + 1 => node :: (match (session.browser.nodes[node]?).bind (·.parent) with
      | some parent => path parent limit
      | none => [NodeId.window])

def withNode (session : Session) (name : String) (action : NodeId → Session) : Session :=
  match session.called name with
  | some node => action node
  | none => { session with browser := session.browser.mistake s!"nothing is called {name}" }

def click (session : Session) (name : String) : Session :=
  session.withNode name fun node =>
    let isSubmit := (session.browser.nodes[node]?).any (·.settings.contains ("type", "submit"))
    let session := session.dispatch .click node (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
    if isSubmit then session.dispatch .submit node .none else session

/-- Signs out, on the page about the account. -/
def signOut (session : Session) : Session := (session.click "Account").click "Sign out"

/-- Replaces what is in a field. -/
def fill (session : Session) (name text : String) : Session :=
  session.withNode name fun node =>
    let session := { session with browser := session.browser.set node ".value" text }
    session.dispatch .input node (.edit { value := text })

/-- Picks something from a list. -/
def choose (session : Session) (name choice : String) : Session :=
  session.withNode name fun node => session.dispatch .change node (.edit { value := choice })

/-- Picks a file in the browser's file chooser. -/
def pickFile (session : Session) (name : String) : Session :=
  let picked : File := { id := 0, name := "a b.png", size := 3, mediaType := "image/png" }
  session.withNode name fun node => session.dispatch .change node (.edit { files := #[picked] })

def press (session : Session) (key : String) (modifiers : Modifiers := {}) : Session :=
  session.dispatch .keyDown (session.browser.focused.getD NodeId.body) (.key { key, code := "", modifiers })

/-- What a field holds now. -/
def value (session : Session) (node : NodeId) : String :=
  ((session.browser.nodes[node]?).bind (·.settings.lookup ".value")).getD ""

/-- Puts text in the editor at once, by changing its text area. Browsers may tell of it several times,
and only once all of it is there. -/
def insert (session : Session) (text : String) (times : Nat := 1) : Session :=
  match session.browser.focused with
  | none => { session with browser := session.browser.mistake "typed with nothing focused" }
  | some node =>
    let (start, stop) := session.browser.selection
    let value := session.value node
    let value := (value.take start).copy ++ text ++ (value.drop stop).copy
    let caret := start + text.length
    let browser := { session.browser.set node ".value" value with selection := (caret, caret) }
    times.fold (init := { session with browser }) fun _ _ session =>
      session.dispatch .input node <| .edit {
        intent := "insertText", text := some text, value := session.value node
        selectionStart := session.browser.selection.1, selectionStop := session.browser.selection.2 }

/-- Types in the editor as a browser would. -/
def write (session : Session) (text : String) : Session :=
  text.toList.foldl (init := session) fun session c =>
    if c == '\n' then session.press "Enter"
    else
      let session := session.press (String.singleton c)
      if session.browser.other.contains .preventDefault then session
      else session.insert (String.singleton c)

end Session

def command : Modifiers := { command := true }

def mainText : String :=
  "\\documentclass{article}\n\\begin{document}\n\\input{chapters/intro}\n\\end{document}\n"

def introText : String := "\\section{Intro}\nSome \\foo here.\n"

def failingLog : String :=
  "(./main.tex (./chapters/intro.tex\n! Undefined control sequence.\nl.2 Some \\foo\n               here.\n" ++
  "Overfull \\hbox (9.0pt too wide) in paragraph at lines 2--3\n))\n"

def thesis : Backend where
  tree := (FileTree.ofList [
    ("d1", { parent := none, name := "main.tex", kind := .file }),
    ("d2", { parent := none, name := "chapters", kind := .folder }),
    ("d3", { parent := some "d2", name := "intro.tex", kind := .file }),
    ("d4", { parent := none, name := "plot.png", kind := .file })]).getD ∅
  docs := .ofList [("d1", .ofText (.ofString mainText)), ("d3", .ofText (.ofString introText))]

/-- The thesis, open in front of ada. -/
def openThesis (backend : Backend := thesis) : Session :=
  (Session.start { backend with user := some "ada" } "#p1").settle

def signInTests : Check Unit := do
  let session := (Session.start thesis).settle
  check "strangers are asked who they are" (session.says "Create an account") fun _ => session.words
  let session := ((session.fill "name" "ada").fill "password" "difference").click "Sign in"
  check "nobody can sign in twice at once" (session.host.app.page.signIn?.any (·.waiting))
  let session := session.settle
  check "a refusal says why" (session.says "That name and password do not belong together.")
  let session := ((session.fill "password" "engine").click "Sign in").settle
  check "the projects are listed" (session.says "Projects" && session.says "Thesis" && session.says "owner")
  let session := (((session.click "New project").fill "Name of the new project" "Notes").click "Create").settle
  check "a new project opens" (session.workspace.project.name == "Notes")
  let session := (session.click "Typeproof, all projects").settle
  check "it is in the list" (session.says "Notes")
  let session := ((session.click "Delete Notes").click "Delete project").settle
  check "a deleted project is gone" (!session.says "Notes")
  let session := session.signOut.settle
  check "signing out leads back to the start" (session.says "Create an account")
  expect "no mistakes while signing in" session.browser.mistakes #[]

  let session := (Session.start thesis "#p1").settle
  let session := (((session.fill "name" "ada").fill "password" "engine").click "Sign in").settle
  expect "a link to a project survives signing in" session.workspace.project.name "Thesis"
  let session := (Session.start { thesis with user := some "ada" } "#p9").settle
  check "a link to nowhere says so" (session.says "That project does not exist")

/-- Making a project from a zip. -/
def zipTests : Check Unit := do
  for (bytes, words) in [(0, "0 bytes"), (999, "999 bytes"), (1499, "1 KB"), (999499, "999 KB"),
      (999500, "1.0 MB"), (2449999, "2.4 MB"), (9950000, "10 MB"), (64000000, "64 MB")] do
    expect s!"{bytes} bytes in words" (Projects.sizeInWords bytes) words
  let zip (name : String) (id : Nat := 7) : File := { id, name, size := 2400000, mediaType := "" }
  let pick (session : Session) (file : File) : Session :=
    session.withNode "Upload a zip" fun node => session.dispatch .change node (.edit { files := #[file] })
  let drop (session : Session) (files : Array File) : Session :=
    match session.elements fun _ element => element.tag == "main" with
    | [node] => session.dispatch .drop node (.transfer none "" files)
    | _ => session
  let nameOf (session : Session) : String :=
    ((session.called "Name of the new project").map session.value).getD ""
  let isForgotten (session : Session) (id : Nat) : Bool := session.browser.other.contains (.forgetFile id)

  let projects := (Session.start { thesis with user := some "ada" }).settle
  let session := pick projects (zip "My paper.ZIP")
  expect "a zip gives the project its name" (nameOf session) "My paper"
  check "and the page says what it is made from" (session.says "My paper.ZIP, 2.4 MB")
  let session := (session.fill "Name of the new project" "broken").click "Create"
  let hasty := drop session #[zip "other.zip" 8]
  check "one zip at a time" (hasty.says "One project is still being made." && isForgotten hasty 8)
  let session := session.settle
  check "a refused zip says why" (session.says "That is not a zip." && !isForgotten session 7)
  let session := ((session.fill "Name of the new project" "Paper").click "Create").settle
  expect "another try can work" session.workspace.project.name "Paper"
  check "and then the zip is let go" (isForgotten session 7)
  let left := (((pick projects (zip "Paper.zip")).click "Create").click "Thesis").settle
  check "a project that is made while another is open leaves that alone"
    (left.workspace.project.name == "Thesis" && left.says "“Paper” is in your projects now.")

  let cancelled := (pick projects (zip "Paper.zip")).press "Escape"
  check "Escape lets the zip go" (!cancelled.says "Paper.zip" && isForgotten cancelled 7)
  let dropped := drop projects #[zip "Paper.zip"]
  expect "a zip can be dropped" (nameOf dropped) "Paper"
  let dropped := drop dropped #[zip "Better.zip" 8]
  check "and another one in its place" (nameOf dropped == "Better" && isForgotten dropped 7)
  let wrong := drop projects #[zip "paper.tex"]
  check "nothing else makes a project" (wrong.says "“paper.tex” is not a zip." && isForgotten wrong 7)
  let largest := drop projects #[{ zip "paper.zip" with size := 268435456 }]
  expect "a zip can be as large as the server takes" (nameOf largest) "paper"
  let larger := drop projects #[{ zip "paper.zip" with size := 268435457 }]
  check "but not larger" (nameOf larger == "" && isForgotten larger 7 &&
    larger.says "“paper.zip” has 268 MB, and a zip can have up to 256 MB.")
  let several := drop projects #[zip "a.zip" 7, zip "b.zip" 8]
  check "nor do two at once" (nameOf several == "" && isForgotten several 7 && isForgotten several 8)
  let hovering := match projects.elements fun _ element => element.tag == "main" with
    | [node] => projects.dispatch .dragOver node (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
    | _ => projects
  check "the page shows that it takes a zip" (hovering.says "Drop a zip")
  check "until it is dragged away" (!(hovering.happen (.timer Alarm.endDrag.timer)).says "Drop a zip")
  expect "no mistakes with zips" (session.browser.mistakes ++ left.browser.mistakes ++ dropped.browser.mistakes) #[]

  for role in [Role.viewer, .commenter, .editor, .owner] do
    let session := openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role }] }
    check s!"every {role.name} can download all files" <| !(session.elements fun _ element =>
      element.settings.contains ("href", "/api/projects/p1/zip")).isEmpty

def editingTests : Check Unit := do
  let session := openThesis { thesis with others := [("grace", { doc := some "d1", caret := some 5 })] }
  expect "the main file is open" session.text ("|" ++ mainText)
  let session := ((session.press "End").write "%x").settle
  expect "typing reaches the server" (session.stored "d1") (mainText.replace "{article}" "{article}%x")
  check "and the page says so" (session.says "Saved")
  let session := (session.remote "grace" "d1" [.insert "% by grace\n"]).settle
  expect "someone else's edit moves the caret" session.text
    ("% by grace\n" ++ mainText.replace "{article}" "{article}%x|")
  expect "their caret has their name" (session.peerClasses "grace") (some "peer even")
  let elsewhere := (session.write "y").settle
  expect "which does not show again when others write" (elsewhere.peerClasses "grace") (some "peer even")
  let again := (session.remote "grace" "d1" [.retain 1, .insert "!"]).settle
  expect "but does when they do" (again.peerClasses "grace") (some "peer below odd")
  let session := (session.press "z" command).settle
  expect "undo takes back only one's own edit" (session.stored "d1") ("% by grace\n" ++ mainText)
  let session := (session.press "z" { command := true, shift := true }).settle
  expect "redo brings it back" (session.stored "d1")
    ("% by grace\n" ++ mainText.replace "{article}" "{article}%x")

  let session := ((session.write "a").remote "grace" "d1" [.delete 11]).lose
  check "a lost connection shows" (session.says "Offline")
  let session := session.write "b"
  let session := session.remote "grace" "d1" [.insert "% again\n"]
  let session := session.reconnect
  expect "edits made offline arrive in the end" (session.stored "d1")
    ("% again\n" ++ mainText.replace "{article}" "{article}%xab")
  expect "and both sides agree" (session.text.replace "|" "") (session.stored "d1")

  let session := (session.write "cd").click "Typeproof, all projects"
  check "nothing holds up leaving with edits under way" (session.host.app.page.projects?.isSome)
  let session := session.settle
  expect "and they arrive all the same" (session.stored "d1")
    ("% again\n" ++ mainText.replace "{article}" "{article}%xabcd")
  expect "without a word about it" (session.host.app.notice, session.browser.stored.length) (none, 0)
  expect "no mistakes while editing" session.browser.mistakes #[]

  let session := (Session.start { user := some "ada" } "#p1").settle.lose
  let session := ((session.click "New file").fill "Name" "notes.tex").press "Enter"
  check "a name given offline stays" ((session.called "Name").map session.value == some "notes.tex")
  check "with a word about why" (session.says "You are offline.")
  let session := session.reconnect
  let session := ((session.write "ab").serveAll.lose.write "c").reconnect
  expect "an edit whose answer got lost is not made twice" (session.stored "s2-1") "abc"
  expect "and is still there" session.text "abc|"

  for lines in ["one", "one\n", "one\ntwo", "\n", "\n\n", "one\ntwo\n"] do
    let count := 2 * (lines.splitOn "\n").length
    let session := (openThesis.insert lines count).settle
    expect s!"{repr lines} goes in once" session.text (lines ++ "|" ++ mainText)
    let session := (session.insert lines count).settle
    expect s!"{repr lines} goes in twice" (session.stored "d1") (lines ++ lines ++ mainText)

  let reader := openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  let reader := (reader.write "x").settle
  expect "whoever only reads cannot type" (reader.stored "d1") mainText
  expect "their copy stays as it is" reader.text ("|" ++ mainText)

/-- With the modifier for shortcuts, L belongs to the browser, or the address typed next would replace a line of the text. -/
def lineKeyTests : Check Unit := do
  let line := "\\documentclass{article}\n"
  for (platform, key, modifiers, selected) in ([
      ("MacIntel", "l", { command := true }, ""), ("MacIntel", "l", { control := true }, line), ("MacIntel", "¬", { alt := true }, ""),
      ("Win32", "l", { control := true }, ""), ("Win32", "l", { alt := true }, line)] : List (String × String × Modifiers × String)) do
    let session := (Session.start { thesis with user := some "ada" } "#p1" (platform := platform)).settle.press key modifiers
    let chosen := session.workspace.source.shown?.map fun { editor, .. } =>
      let selection := editor.selections.main
      editor.sheet.buffer.slice selection.start selection.stop
    expect s!"{key} on {platform} with {repr modifiers}" (chosen, session.browser.other.contains .preventDefault)
      (some selected, selected != "")

def memberTests : Check Unit := do
  let roles (session : Session) : String :=
    ((session.called "What grace may do").map session.value).getD ""
  let pick (session : Session) (role : String) : Session :=
    session.withNode "What grace may do" fun node =>
      { session with browser := session.browser.set node ".value" role }.dispatch .change node
        (.edit { value := role })
  let session := (openThesis.click "Share").settle
  check "the members are listed" (session.says "ada (you)" && session.says "grace")
  expect "with what they may do" (roles session) "editor"
  let session := pick session "viewer"
  expect "a new role shows at once" (roles session) "viewer"
  let session := session.settle
  expect "and is kept" (roles session, session.backend.members.getLast?) ("viewer", some { user := "grace", role := .viewer })
  let session := (((session.fill "Name of the person" "nobody").click "Add").settle)
  check "a wrong name is refused" (session.says "Nobody has that name.")
  let session := (((session.fill "Name of the person" "alan").click "Add").settle)
  check "a right one is added" (session.says "alan" && !session.says "Nobody has that name.")
  let demoted := [{ id := "p1", name := "Thesis", role := .editor }]
  let session := { session with backend := { session.backend with projects := demoted } }
  let session := (pick session "owner").settle
  check "a refused role says why" (session.says "Only an owner can do that.")
  expect "and goes back to what it was" (roles session) "viewer"
  expect "no mistakes with members" session.browser.mistakes #[]

/-- Links that let people into a project, for whoever makes them. -/
def linkTests : Check Unit := do
  let open_ (session : Session) : Session := (session.click "Share").settle
  let shown (session : Session) (deed : String) : Option String := (session.called s!"Link to {deed}").map session.value
  let before := open_ openThesis
  check "if nobody else can open a link, people read so before they make one" (before.says "localhost is this computer, so no other can open a link to it." &&
    before.says "Start Typeproof with the option --address 0.0.0.0")
  let session := (before.click "Make a link to edit").settle
  let link := s!"http://localhost/#join/{(session.backend.links.map (·.secret)).headD ""}"
  expect "a new link is shown" (shown session "edit", shown session "read") (some link, none)
  expect "ready to be copied with a key" (session.browser.focused, session.browser.selection)
    (session.called "Link to edit", (0, link.length))
  let later := (open_ (session.click "Done")).click "Copy the link to edit"
  expect "it can still be copied later" (shown later "edit", later.browser.clipboard, later.says "The link is copied.")
    (some link, some link, true)
  let both := ((later.click "Make a link to read").settle.click "Make a link to comment").settle
  expect "there can be one of each kind" (both.backend.links.map (·.role)) [.commenter, .viewer, .editor]
  check "and each is shown" ((shown both "read").isSome && (shown both "comment").isSome && shown both "edit" == some link)
  let removed := (both.click "Remove grace").settle
  check "whoever is removed could come back" (removed.says "grace could come back with a link that is still on.")
  let turnOff (session : Session) (deed : String) : Session := (session.click s!"Turn off the link to {deed}").settle
  let off := ["edit", "comment", "read"].foldl turnOff removed
  check "links can be turned off" (off.backend.links.isEmpty && (shown off "edit").isNone && (shown off "read").isNone)
  let alone := (((off.click "Close").fill "Name of the person" "grace").click "Add").settle.click "Remove grace"
  expect "nobody comes back after that" (alone.settle.says "could come back", alone.settle.backend.members.map (·.user)) (false, ["ada"])
  let failed := ({ open_ openThesis with isCut := true }.click "Make a link to edit").settle
  check "a link that could not be made says why" (failed.says "The server cannot be reached." && (shown failed "edit").isNone)
  let editor := open_ (openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role := .editor }] })
  check "only owners see links" (editor.says "grace" && !editor.says "Share with a link" &&
    !editor.backend.requests.contains "GET /api/projects/p1/links")
  for (origin, name) in [("http://127.0.0.1:8080", some "127.0.0.1"), ("http://[::1]:8080", some "[::1]"), ("https://localhost", some "localhost"),
      ("http://0.0.0.0:8080", some "0.0.0.0"), ("http://[::]:8080", some "[::]"), ("https://latex.example.org", none),
      ("http://192.168.1.5:8080", none), ("http://localhost.example.org", none)] do
    expect s!"whether {origin} is only this computer" (Members.ownName? origin) name
  expect "no mistakes with links" (both.browser.mistakes ++ off.browser.mistakes ++ editor.browser.mistakes) #[]

/-- How people learn to use `git` with a project. -/
def gitTests : Check Unit := do
  let shown (session : Session) : Option String := (session.called "Command").map session.value
  let session := (openThesis.click "Use Git").settle
  let command := "git clone http://ada@localhost/git/p1/thesis"
  expect "the command that clones the project is shown" (shown session) (some command)
  expect "ready to be copied with a key" (session.browser.focused, session.browser.selection)
    (session.called "Command", (0, command.length))
  let copied := session.click "Copy"
  expect "or with the button" (copied.browser.clipboard, copied.says "The command is copied.") (some command, true)
  check "whoever may edit can push" (session.says "sends what you commit")
  check "a link leads to where one can make a password for that" (session.says "make one only for Git" &&
    !(session.elements fun _ element => element.tag == "a" && element.settings.contains ("href", "#account")).isEmpty)
  expect "Escape closes it" (shown (session.press "Escape")) none
  let reader := (openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }).click "Use Git"
  check "whoever can only read cannot" (reader.says "you cannot push" && shown reader == some command)
  let empty := (Session.start { user := some "ada" } "#p1").settle.click "Use Git"
  expect "an empty project takes a repository" (shown empty) (some "git push -u http://ada@localhost/git/p1/thesis HEAD")
  for (project, folder) in [("My thesis", "my-thesis"), ("Ada & Ben's  paper (2nd)", "ada-ben-s-paper-2nd"), ("v1.2_final", "v1.2_final"),
      (".git", "git"), ("--help", "help"), ("论文", "project"), ("$(date)", "date")] do
    expect s!"the folder for {project}" (Cloning.folderName project) folder
  expect "no mistakes with Git" (copied.browser.mistakes ++ reader.browser.mistakes ++ empty.browser.mistakes) #[]

/-- What people come to who open such a link. -/
def invitationTests : Check Unit := do
  let paper : ProjectInfo := { id := "p1", name := "Thesis", role := .editor }
  let password := "difference engine"
  let server : Backend := { thesis with password, projects := [], links := [{ role := .editor, secret := "good" }] }
  let joins (session : Session) : Nat := session.backend.requests.countP (· == "POST /api/join")
  let isIn (session : Session) : Bool := session.host.app.page.workspace?.any (·.project == paper)

  let stranger := (Session.start server "#join/good").settle
  check "someone new hears why they are here" (stranger.says "You are invited to a project" && stranger.says "Create account")
  expect "the server hears nothing of the link before they sign in" stranger.backend.requests ["GET /api/account"]
  let session := (((stranger.fill "name" "alan").fill "password" password).click "Create account").settle
  check "after that they are in the project" (isIn session && joins session == 1)
  check "and the address is that of the project, with no way back to the link" <|
    session.browser.other.contains (.setLocation "#p1" false)
  expect "the project is in their list from then on" (session.host.app.account.map (·.projects)) (some [paper])
  let known := (((stranger.click "Sign in").fill "name" "ada").fill "password" password).click "Sign in"
  check "someone with an account can sign in instead" (isIn known.settle)

  let session := (Session.start { server with user := some "ada" } "#join/good").settle
  check "someone who is signed in comes right to the project" (isIn session && joins session == 1)
  let reader : ProjectInfo := { paper with role := .viewer }
  let session := (Session.start { server with user := some "ada", projects := [reader] } "#join/good").settle
  expect "someone who could only read can edit now" ((session.write "x").settle.stored "d1") ("x" ++ mainText)
  expect "and has the project once" (session.host.app.account.map (·.projects)) (some [paper])

  let wrong := (Session.start { server with user := some "ada" } "#join/bad").settle
  check "a link that is off says so" (wrong.says "That link is off." && wrong.says "Nothing here yet" && joins wrong == 1)
  check "and is not in the address any more" (wrong.browser.other.contains (.setLocation "/" false))
  let elsewhere := { origin := "http://localhost", path := "/", fragment := "#join/good" }
  let pasted := (wrong.happen (.moved elsewhere)).settle
  check "a link can be opened in a page that is open" (isIn pasted && joins pasted == 2)
  let other : ProjectInfo := { id := "p2", name := "Notes", role := .owner }
  let busy := (Session.start { server with user := some "ada", projects := [other] } "#p2").settle
  let pasted := (busy.happen (.moved elsewhere)).settle
  check "also in one with another project" (busy.workspace.project == other && isIn pasted && joins pasted == 1)
  let elsewhere := { elsewhere with fragment := "#p1" }
  let list := (Session.start { server with user := some "ada" } "").settle
  let shared := { list with backend := { list.backend with projects := [paper] } }
  check "a project that was shared since the list was read opens by its address" (isIn (shared.happen (.moved elsewhere)).settle)
  let missing := (list.happen (.moved elsewhere)).settle
  check "one that nobody has shared does not, and the list is there" (missing.says "nobody has shared it with you" && missing.says "Nothing here yet")

  let cut := (Session.start { server with user := some "ada" } "#join/good").serve.hear.lose.settle
  check "without a connection the link waits" (cut.says "The server cannot be reached." && cut.browser.timers.contains Alarm.reconnect.timer)
  check "and is opened once there is one" (isIn cut.reconnect)
  expect "no mistakes with invitations" (session.browser.mistakes ++ pasted.browser.mistakes ++ cut.reconnect.browser.mistakes) #[]

def dismissalTests : Check Unit := do
  let session := openThesis.dismiss "You are not a member of this project any more."
  check "someone who is sent away hears why"
    (session.says "You are not a member of this project any more." && session.says "New project")
  let session := openThesis.lose
  let session := { session with backend := { session.backend with projects := [] } }.reconnect
  check "a project that is gone cannot be opened again"
    (session.says "There is no such project." && !session.says "Thesis")
  let session := openThesis
  let session := { session with backend := { session.backend with user := none } }.dismiss "You logged out."
  check "signing out elsewhere leads back to the start" (session.says "Create an account")
  expect "no mistakes when sent away" session.browser.mistakes #[]

def fileTests : Check Unit := do
  let session := ((openThesis.click "chapters").click "intro.tex").settle
  expect "a file opens from the list" session.text ("|" ++ introText)
  let session := (((session.click "New file").fill "Name" "notes.tex").press "Enter").settle
  expect "a new file opens at once" (session.workspace.current.map session.workspace.nameOf) (some "notes.tex")
  let session := (session.write "Hello").settle
  expect "it can be written in" (session.stored "s1-1") "Hello"
  let session := (((session.click "New folder").fill "Name" "chapters").press "Enter").settle
  check "names are taken once" (session.says "There is already something called “chapters” here.")
  for (name, problem) in [("a/b", "A name cannot contain a slash."), ("a\tb", "A name cannot contain a line end, a tab"),
      ("..", "Nothing can be called “..”.")] do
    let refused := (((session.click "New file").fill "Name" name).press "Enter").settle
    check s!"nothing can be called {name.quote}" (refused.says problem) fun _ => refused.words
  let session := (((session.click "More for notes.tex").click "Rename").fill "Name" "ideas.tex").press "Enter"
  expect "a file can be renamed" (session.settle.workspace.nameOf "s1-1") "ideas.tex"
  let session := ((session.settle.click "More for ideas.tex").click "Delete").press "Escape"
  check "deleting can be called off" (session.says "ideas.tex")
  let session := ((session.click "More for ideas.tex").click "Delete").click "Delete"
  let session := session.settle
  check "a deleted file is gone" (!session.says "ideas.tex")
  expect "and the main file takes its place" session.text ("|" ++ mainText)

  let session := (session.pickFile "Upload files").settle
  check "an upload goes to its project" (session.backend.requests.contains "POST /api/projects/p1/files?name=a%20b.png")
    fun _ => toString session.backend.requests
  let pictures : Array File := #[(1, "film.mp4", 67108865), (2, "c.png", 67108864)].map fun (id, name, size) =>
    { id, name, size, mediaType := "" }
  let sent := session.withNode "Upload files" fun node => session.dispatch .change node (.edit { files := pictures })
  check "a file that is too large for the server stays here" (sent.browser.other.contains (.forgetFile 1) &&
    sent.says "“film.mp4” is left out, because a file can have up to 64 MB.")
  expect "and the others go up" (sent.outgoing.length, sent.settle.backend.requests.head?)
    (1, some "POST /api/projects/p1/files?name=c.png")

  let created : ServerMessage :=
    .treeChanged "ada" (.create "u1" { parent := none, name := "a b.png", kind := .file })
  let session := ((session.announce created).settle.click "a b.png").settle
  check "a picture is shown as a picture"
    ((session.elements fun _ element =>
      element.settings.contains ("src", "/api/projects/p1/files/u1")).length == 1)

  let created : ServerMessage :=
    .treeChanged "ada" (.create "u2" { parent := none, name := "table.dat", kind := .file })
  let session := ((session.announce created).settle.click "table.dat").settle
  check "a file that is not text can be downloaded" (session.says "This file cannot be edited here" && session.says "Download")
  expect "with the server's reason, said once" (session.words.splitOn "That file is not text.").length 2

  let session := (((session.press "k" command).fill "Go to a file or run a command" "intr").press "Enter").settle
  expect "the palette opens files" (session.workspace.current.map session.workspace.nameOf) (some "intro.tex")
  let session := session.press "k" command
  let listed (session : Session) : List String :=
    (session.elements fun _ element => element.settings.contains ("role", "option")).map (session.words ·)
  expect "a file there has its folder beside it, if it is in one" ((listed session).take 3) ["a b.png", "intro.texchapters", "main.tex"]
  expect "its path finds it, too" (listed (session.fill "Go to a file or run a command" "chap/intr")) ["intro.texchapters"]
  let clicked := match session.elements fun node element =>
      element.settings.contains ("role", "option") && session.words node == "main.tex" with
    | choice :: _ => (session.dispatch .click choice (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })).settle
    | [] => session
  expect "a click takes one, too, and closes the palette"
    (clicked.workspace.current.map clicked.workspace.nameOf, clicked.workspace.chooser.isNone) (some "main.tex", true)
  let session := session.press "Escape"
  check "Escape closes the palette" session.workspace.chooser.isNone
  expect "no mistakes with files" session.browser.mistakes #[]

/-- Files that cannot be opened, and refusals that are about something else. -/
def refusalTests : Check Unit := do
  let old := openThesis { thesis with docs := thesis.docs.erase "d1" }
  check "a main file that cannot be edited says why" (old.says "That file is not text.") fun _ => old.words
  expect "and is compiled all the same" old.backend.roots ["d1"]
  let session := ((openThesis.click "chapters").click "intro.tex").announce (.failed "That edit does not fit.")
  let session := session.settle
  expect "a file opens though something else was refused" session.text ("|" ++ introText)
  check "and the reason for that is told" (session.says "That edit does not fit.")
  let session := ((session.click "main.tex").announce (.failed "That cannot be done.")).settle
  check "a refusal with no file on its way is told as well" (session.says "That cannot be done.")
  expect "no mistakes with refusals" (old.browser.mistakes ++ session.browser.mistakes) #[]

def menuTests : Check Unit := do
  let here (session : Session) : String := (do
    let node ← session.browser.focused
    let element ← session.browser.nodes[node]?
    return (element.settings.lookup "aria-label").getD (session.words node)).getD ""
  let session := openThesis.click "More for chapters"
  let keys := ["ArrowDown", "ArrowDown", "ArrowDown", "End", "ArrowDown", "ArrowUp", "Home"]
  let (_, visited) := keys.foldl (init := (session, [here session])) fun (session, visited) key =>
    let session := session.press key
    (session, visited ++ [here session])
  expect "keys go through the menu" visited ["New file here", "New folder here", "Upload files here",
    "Rename", "Delete", "New file here", "Delete", "New file here"]
  let closed := session.press "Escape"
  check "Escape closes the menu" (!closed.says "Rename")
  expect "and leads back to the folder" closed.browser.focused
    (closed.host.page.bind (·.named (Files.leafName "d2")))
  let session := (session.pickFile "Upload files here").settle
  check "files can go right into a folder"
    (session.backend.requests.contains "POST /api/projects/p1/files?name=a%20b.png&parent=d2")
  check "which then shows what it holds" (session.says "intro.tex" && !session.says "Rename")
  expect "no mistakes with menus" session.browser.mistakes #[]

/-- A project with so many files that only some of them are on the page. -/
def longListTests : Check Unit := do
  for (top, height, always, expected) in [(0.0, 100.0, [], (0, 16)), (280.0, 100.0, [], (0, 26)),
      (2800.0, 100.0, [], (88, 116)), (27990.0, 100.0, [], (987, 1000)), (90000.0, 100.0, [], (1000, 1000)),
      (-50.0, 100.0, [], (0, 14)), (2800.0, 0.0, [100, 115], (88, 113))] do
    let rows := (Reel.rows { top, height } 28 1000 always).toList
    expect s!"the rows at {top}" rows (List.range' expected.1 (expected.2 - expected.1) ++ always.filter (expected.2 ≤ ·))
  expect "other rows that are kept" (Reel.rows { top := 2800, height := 0 } 28 1000 [999, 3, 90, 3, 5000]).toList
    ([3] ++ List.range' 88 25 ++ [999])

  let figure (index : Nat) : DocId × Node := (s!"f{index}", { parent := some "figures", name := s!"fig{index}.tex", kind := .file })
  let nodes : List (DocId × Node) := [("figures", { parent := none, name := "figures", kind := .folder }),
    ("main", { parent := none, name := "main.tex", kind := .file })] ++ (List.range 2000).map figure
  let docs := nodes.map fun (doc, _) => (doc, Document.ofText (.ofString s!"text of {doc}"))
  let session := openThesis { tree := (FileTree.ofList nodes).getD ∅, docs := .ofList docs }
  let list (session : Session) : List String :=
    (session.elements fun _ element => element.settings.contains ("class", "leaf-name")).map (session.words ·)
  expect "closed folders keep their files to themselves" (list session) ["figures", "main.texmain"]
  let session := session.click "figures"
  check "an open one shows only some" ((list session).length < 80) fun _ => toString (list session).length
  expect "from the top" ((list session).take 3) ["figures", "fig0.tex", "fig1.tex"]
  let scroll (session : Session) (row : Nat) : Session :=
    match session.elements fun _ element => element.settings.lookup "class" == some "side-part files" with
    | [node] => session.dispatch .scroll node (.view {
        left := 0, top := (28 * row).toFloat, width := 200, height := 280, contentWidth := 200, contentHeight := 60000 })
    | _ => { session with browser := session.browser.mistake "there is no list of files" }
  let middle := scroll session 1000
  expect "further down it shows others" ((list middle).drop 1 |>.take 2) ["fig987.tex", "fig988.tex"]
  let place (session : Session) (doc : DocId) : Option String := do
    (← session.browser.nodes[← session.host.page.bind (·.named (Files.leafName doc))]?).settings.lookup "~top"
  expect "each in its place" (place middle "f1000") (some "28028px")
  let opened := (middle.click "fig1000.tex").settle
  expect "which open like any other" (opened.text, (list (scroll opened 0)).getLast?) ("|text of f1000", some "fig1000.tex")
  let walk (session : Session) (key : String) (times : Nat) : Session :=
    let session := { session with browser := { session.browser with focused := session.host.page.bind (·.named (Files.leafName "f1000")) } }
    times.fold (init := session) fun _ _ session => session.press key
  let walked := walk opened "ArrowDown" 40
  expect "the arrow keys go on past what was in view" walked.browser.focused
    (walked.host.page.bind (·.named (Files.leafName "f1040")))
  check "where the focus is stays on the page" ((place (scroll walked 0) "f1040") == some "29148px")
  let nameless : Array (Choice Nat) := #["figure-1432.tex", "Fig map.tex", "figure-4032.tex", "figure-432.tex",
    "my figure.tex", "config.tex", "fig.tex", "chapter.tex"].map fun name => { name, message := 0 }
  for (query, expected) in [("fig", ["figure-1432.tex", "Fig map.tex", "figure-4032.tex", "figure-432.tex", "fig.tex",
      "my figure.tex", "config.tex"]), ("FIG432 ", ["figure-432.tex", "figure-1432.tex", "figure-4032.tex"]),
      ("fm", ["Fig map.tex"]), ("fgt", ["figure-1432.tex", "Fig map.tex", "figure-4032.tex",
        "figure-432.tex", "my figure.tex", "fig.tex", "config.tex"]), ("tex.", [])] do
    expect s!"what fits {query}" ((Chooser.matching query nameless).toList.map (·.name)) expected
  let naming := middle.click "New file"
  check "the field for a new file is on the page from everywhere" (naming.called "Name").isSome
  expect "and pushes the files down" (place naming "f1000") (some "28056px")
  let renamed := (middle.click "More for fig990.tex").click "Rename"
  expect "one for a new name does not" ((renamed.called "Name").map renamed.value, place renamed "f990", place renamed "f1000")
    (some "fig990.tex", none, some "28028px")
  let found := ((session.press "k" command).fill "Go to a file or run a command" "figures/fig1777").press "Enter"
  expect "a file is found by its path" (found.settle.workspace.current, (list found.settle).contains "fig1777.tex") (some "f1777", true)
  for session in [walked, naming, renamed, found] do expect "no mistakes with many files" session.browser.mistakes #[]

/-- Naming a new file while there is no connection, and while the list of files is out of view. -/
def namingTests : Check Unit := do
  let early := ((Session.start { user := some "ada" } "#p1").serve.hear)
  check "a project shows before it is connected" (early.says "Connecting…")
  let early := ((early.click "New file").fill "Name" "early.tex").press "Enter"
  check "a name given then waits without a word" (!early.says "offline" && (early.called "Name").isSome)
  let session := early.settle
  expect "and makes the file once there is a connection" session.workspace.files.leaves.toList.length 1
  expect "which opens" (session.workspace.current.map session.workspace.nameOf) (some "early.tex")
  let changed := ((early.fill "Name" "ear").settle)
  check "unless it is changed again" (changed.workspace.files.leaves.isEmpty && (changed.called "Name").isSome)
  let hidden := (openThesis.click "Show or hide the files").press "k" command
  let hidden := (hidden.fill "Go to a file or run a command" "New file").press "Enter"
  check "a new file can be named with the list hidden" ((hidden.called "Name").isSome && hidden.workspace.tab == .files)
  let made := ((hidden.fill "Name" "new.tex").press "Enter").settle
  check "after which the source is in view" (made.workspace.tab == .source)
  check "the list can be hidden again" ((made.click "Show or hide the files").called "New file").isNone
  expect "no mistakes with names" (session.browser.mistakes ++ made.browser.mistakes) #[]

def startingTests : Check Unit := do
  for (words, written) in [("Notes", "Notes"), ("R&D: 50% of {a_1}", "R\\&D: 50\\% of \\{a\\_1\\}"),
      ("C:\\~^", "C:\\textbackslash{}\\textasciitilde{}\\textasciicircum{}")] do
    expect s!"{words} as LaTeX" (Starter.plain words) written
  let project : ProjectInfo := { id := "p1", name := "R&D", role := .owner }
  let session := (Session.start { user := some "ada", projects := [project] } "#p1").settle
  let session := ((session.click "Start with main.tex").click "Start with main.tex").settle
  expect "an empty project can start with a document" session.text ("|" ++ Starter.document "R&D" "ada")
  expect "which is made once" (session.backend.requests.countP (·.startsWith "POST /api/projects/p1/files")) 1
  expect "and compiled" session.backend.compiled [Starter.document "R&D" "ada"]
  check "without an empty page after that" (!session.says "An empty project")
  let reader : ProjectInfo := { project with role := .viewer }
  let reader := (Session.start { user := some "ada", projects := [reader] } "#p1").settle
  check "readers cannot start one" (reader.says "An empty project" && !reader.says "Start with main.tex")
  expect "no mistakes while starting" session.browser.mistakes #[]

/-- Which file is the main one, when someone chose it and when nobody did. -/
def rootTests : Check Unit := do
  let marked (session : Session) : List String :=
    (session.elements fun _ element => element.settings.contains ("class", "leaf-name") &&
      (session.words (element.children.getD 2 0)) == "main").map (session.words ·)
  let paper (texts : List (String × String)) : Backend :=
    { user := some "ada"
      tree := (FileTree.ofList (texts.map fun (name, _) => (name, { parent := none, name, kind := .file }))).getD ∅
      docs := .ofList (texts.map fun (name, text) => (name, .ofText (.ofString text))) }
  let start (backend : Backend) : Session := (Session.start backend "#p1").settle
  let report := "\\documentclass{report}\n"

  let session := start (paper [("main.tex", report), ("talk.tex", report)])
  expect "main.tex is the main file" (session.workspace.current, session.backend.roots) (some "main.tex", ["main.tex"])
  let session := ((session.click "More for talk.tex").click "Make this the main file").settle
  expect "until someone chooses another" (marked session) ["talk.texmain"]
  expect "which is compiled then" session.backend.roots ["talk.tex", "main.tex"]
  let again := start { session.backend with roots := [] }
  expect "and by whoever comes later" (again.workspace.current, again.backend.roots) (some "talk.tex", ["talk.tex"])
  let changed := (again.announce (.root "main.tex")).settle
  expect "a choice by someone else shows" (marked changed) ["main.texmain"]
  expect "and leaves the open file open" changed.workspace.current (some "talk.tex")
  let gone := start { session.backend with root := some "old.tex", roots := [] }
  expect "a main file that is gone does not count" (gone.workspace.current, gone.backend.roots) (some "main.tex", ["main.tex"])
  let late := ((start (paper [("main.tex", report), ("talk.tex", report)])).lose.click "More for talk.tex").click "Make this the main file"
  check "nobody chooses offline" (late.says "You are offline." && marked late == ["main.texmain"])

  let session := start (paper [("abstract.tex", "Short."), ("paper.tex", report), ("thanks.tex", "Thanks.")])
  expect "a file that starts a document goes first" (session.workspace.current, session.backend.roots)
    (some "paper.tex", ["paper.tex"])
  expect "and is marked" (marked session) ["paper.texmain"]
  let session := start (paper [("preamble.tex", report), ("thesis.tex", "\\input{preamble}\n\\begin{document}\n")])
  expect "but one with its text before one with only its class" session.backend.roots ["thesis.tex"]
  let whole := report ++ "\\begin{document}"
  let session := start (paper [("letter.tex", whole ++ "Dear editor"), ("paper.tex", whole), ("template.tex", ""), ("thesis.tex", whole ++ "One")])
  expect "of several documents, it is the longest that goes with no other" (marked session) ["thesis.texmain"]
  let session := (session.announce (.treeChanged "ada" (.delete "thesis.tex"))).settle
  expect "or the next one if that is gone" (marked session) ["paper.texmain"]
  let session := start (paper [("a.tex", ""), ("b.tex", "")])
  expect "without one it is the first by name" (session.workspace.current, session.backend.roots) (some "a.tex", ["a.tex"])
  let written := (((session.click "b.tex").settle.insert report).click "Compile").settle
  expect "until one is written" written.backend.roots ["b.tex", "a.tex"]
  let written := ((session.remote "grace" "b.tex" [.insert report]).click "Compile").settle
  expect "by anyone" written.backend.roots ["b.tex", "a.tex"]
  let session := start (paper [("paper.tex", report)])
  let session := { session with backend := (paper [("abstract.tex", "Short."), ("paper.tex", report)]) }
  let session := (session.announce (.treeChanged "ada" (.create "abstract.tex" { parent := none, name := "abstract.tex", kind := .file }))).settle
  expect "a new file does not take its place" (marked session) ["paper.texmain"]
  expect "no mistakes with main files" session.browser.mistakes #[]

/-- Pressing the pointer on a button of a bar, and what the focus does then. -/
def focusTests : Check Unit := do
  for name in ["Compile", "Show or hide the files", "Find (⌘F)"] do
    let session := openThesis.withNode name fun node =>
      openThesis.dispatch .mouseDown node (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
    check s!"{name} leaves the focus in the text" (session.browser.other.contains .preventDefault)
  let leaf (session : Session) (doc : DocId) : Option NodeId :=
    session.host.page.bind (·.named (Files.leafName doc))
  let delete (session : Session) (name : String) : Session :=
    ((session.click s!"More for {name}").click "Delete").click "Delete"
  let session := delete openThesis "chapters"
  expect "the next file has the focus after a deletion" session.browser.focused (leaf session "d1")
  let session := delete session.settle "plot.png"
  expect "or the one before the last" session.browser.focused (leaf session "d1")

def compileTests : Check Unit := do
  let session := openThesis { thesis with log := failingLog }
  check "a project is compiled when it opens" (session.says "1 error")
  check "without showing at once what went wrong" (!session.says "Undefined control sequence.")
  let session := (session.press "Enter" command).settle
  check "errors are listed" (session.says "Undefined control sequence." && session.says "chapters/intro.tex:2")
    fun _ => session.words
  let session := (session.click "Undefined control sequence.").settle
  expect "an error leads to where TeX stopped" session.text "\\section{Intro}\nSome \\foo| here.\n"
  let session := (session.remote "grace" "d3" [.insert "% new\n"]).settle
  let session := ((session.press "ArrowUp").click "Undefined control sequence.").settle
  expect "even after the line has moved" session.text "% new\n\\section{Intro}\nSome \\foo| here.\n"
  let session := ((session.press "ArrowUp").click "Overfull \\hbox (9.0pt too wide)").settle
  expect "and so does a line that is too long" session.text "% new\n\\section{Intro}\n|Some \\foo here.\n"
  let lost := openThesis { thesis with log := "leantex Warning: Amiri has no “★” for \\foo, so it is missing in the PDF.
   -- chapters/intro.tex, line 2: Some \\foo\n" }
  let lost := ((lost.click "Show the problems").click "Amiri has no “★” for \\foo, so it is missing in the PDF").settle
  expect "a letter that is missing in the PDF leads to what brings it" lost.text "\\section{Intro}\nSome \\foo| here.\n"
  let session := { session with backend := { session.backend with log := "" } }
  let session := (session.click "Compile").settle
  check "a clean run clears them" (session.says "No problems" && !session.says "Undefined control sequence.")
  let session := ((session.write "zy").click "Compile").settle
  check "a compile waits for edits under way"
    (session.backend.compiled.contains "% new\n\\section{Intro}\nzySome \\foo here.\n")
  let session := ((session.press "Enter" command).serve.write "x").press "Enter" command
  check "one that is asked for during another" (session.says "Compiling…")
  let session := session.settle
  check "comes after it"
    (session.backend.compiled.contains "% new\n\\section{Intro}\nzyxSome \\foo here.\n")
  check "and then nothing is left to do" (session.says "No problems")
  let isAwaited (session : Session) : Bool := session.workspace.source.files.any (·.compiled.isSome)
  let session := session.press "Enter" command
  check "a compile that the connection does not survive is given up"
    (isAwaited session && !isAwaited session.lose && !session.lose.workspace.isBusy)
  expect "nothing is left of it on the next connection" session.lose.reconnect.workspace.unheard 0
  expect "no mistakes while compiling" session.browser.mistakes #[]

  for (quoted, expected) in [
      ("l.2 ...me \\foo", "\\section{Intro}\nSome \\foo| here.\n"),
      ("l.2 Other \\foo", "\\section{Intro}\n|Some \\foo here.\n"),
      ("l.2 ", "\\section{Intro}\n|Some \\foo here.\n"),
      ("l.9 Some \\foo", "\\section{Intro}\nSome \\foo here.\n|")] do
    let log := s!"(./main.tex (./chapters/intro.tex\n! Oh no.\n{quoted}\n))\n"
    let session := ((openThesis { thesis with log }).press "Enter" command).settle
    expect s!"where {quoted} leads" ((session.click "Oh no.").settle).text expected

/-- A compile that takes long says how far it is, and can be stopped. -/
def longCompileTests : Check Unit := do
  let hear (session : Session) (messages : List ServerMessage) : Session := (messages.foldl Session.announce session).settle
  let reach (session : Session) (pass pages : Nat) (whole : Option Nat := none) (making : Option Product := none) : Session :=
    hear session [.progress { pass, pages, whole, making }]
  let started := openThesis { thesis with isSlow := true }
  check "a compile that has only begun just says so" (started.says "Compiling…" && (started.called "Stop").isNone)
  for (pass, pages, whole, making, expected) in [
      (1, 0, none, none, "Compiling…"), (1, 12, none, none, "Compiling page 12…"),
      (1, 31, none, some .index, "Sorting the index for pass 2…"), (2, 0, some 31, none, "Starting pass 2…"),
      (2, 3, some 31, none, "Compiling page 3 of 31, pass 2…"), (2, 32, some 31, none, "Compiling page 32, pass 2…")] do
    let session := reach started pass pages whole making
    check s!"after {pages} pages of pass {pass} it says {expected}" (session.says expected) fun _ => session.words
    check "and there is a way to stop it" (session.called "Stop").isSome
  let long := reach started 1 12
  check "where the PDF will be, it says the same" (long.says "Setting page 12…") fun _ => long.words

  let stopped := (long.click "Stop").serveAll
  check "it stops at once" (!stopped.workspace.isBusy && !stopped.says "page 12" && (stopped.called "Stop").isNone)
  let late : List ServerMessage := [.progress { pass := 1, pages := 13, whole := none, making := none }, .compiled false failingLog none]
  let session := ((late.foldl Session.announce long).click "Stop").settle
  check "what was on its way by then is passed over" (session.says "Not compiled yet" && !session.workspace.isBusy)
    fun _ => session.words
  let session := (session.click "Compile").settle
  check "the next compile is a new one" (session.says "Compiling…" && (session.called "Stop").isNone)
  let session := hear session [.compiled true "" none]
  check "and has its own result" (session.says "No problems")

  let session := ((late.foldl Session.announce long).press "Enter" command).settle
  check "a result that came before the server heard of another compile does not count as the result of that one"
    (session.says "Compiling…" && !session.says "1 error") fun _ => session.words
  check "which goes on" ((hear session [.compiled true "" none]).says "No problems")
  let twice := ((long.write "x").press "Enter" command).settle
  expect "whoever compiles again does not wait for the first compile" twice.backend.roots.length 2
  let listed := long.press "k" command
  check "the list of commands has a way to stop it, too" (listed.says "Stop compiling")
  check "but only during a compile" (!((hear long [.compiled true "" none]).press "k" command).says "Stop compiling")
  expect "no mistakes during long compiles" session.browser.mistakes #[]

def findingTests : Check Unit := do
  let session := (openThesis.press "f" command).fill "Find" "document"
  check "every match is counted" (session.says "1 of 3") fun _ => session.words
  let session := session.press "Enter"
  check "Enter goes on to the next" (session.says "2 of 3")
  let session := ((session.press "f" { command := true, alt := true }).fill "Replace with" "paper").click "All"
  let session := session.settle
  expect "everything can be replaced" (session.stored "d1") (mainText.replace "document" "paper")
  let session := session.press "Escape"
  check "Escape closes the search" session.workspace.source.finder.isNone
  expect "no mistakes while searching" session.browser.mistakes #[]

/-- Everything arrives in some order while two people write and move around. In the end both have the same text, and each knows where the
other one is. -/
def agreementTests : Check Unit := do
  for round in [0:60] do
    let mut session := openThesis
    for _ in [0:(← random 10 60)] do
      let length := (session.stored "d1").length
      let position ← random 0 length
      match ← random 0 14 with
      | 0 | 1 =>
        let text ← pick #["a", "bc", "d\n", "{"]
        -- Nobody can write in a picture.
        if session.workspace.picture.isNone then session := session.write text
      | 2 => session := session.press (← pick #["ArrowDown", "ArrowLeft", "End", "Backspace"])
      | 3 => session := session.press "z" { command := true, shift := (← random 0 2) == 0 }
      | 4 => session := session.remote "grace" "d1" [.retain position, .insert (← pick #["X", "Y\nZ"])]
      | 5 =>
        let count ← random 0 (min 5 (length - position))
        if count > 0 then session := session.remote "grace" "d1" [.retain position, .delete count]
      | 6 | 7 => session := session.serve
      | 8 => session := session.send "grace" (some { doc := some "d1", caret := some position })
      | 9 => session := session.send "grace" (← pick #[none, some {}, some { doc := some "d3", caret := some 1 }])
      | 10 => session := session.happen (.timer Alarm.sendPlace.timer)
      | 11 => session := session.click (← pick #["main.tex", "plot.png"])
      | _ => session := session.hear
      if (← random 0 40) == 0 then
        session := session.lose.happen (.timer Alarm.reconnect.timer)
    session := (session.settle.click "main.tex").settle.linger
    expect s!"both have the same text {round}" (session.text.replace "|" "") (session.stored "d1")
    let hers := (session.backend.others.lookup "grace").bind fun { doc, caret } => if doc == some "d1" then caret else none
    expect s!"the caret of the other one is where they are {round}" session.carets ((hers.map ("grace", ·)).toList)
    expect s!"and they know where this one is {round}" session.presence
      { doc := some "d1", caret := some (session.text.splitOn "|").head!.length }
    expect s!"no mistakes {round}" session.browser.mistakes #[]

def clientTests : Check Unit := do
  signInTests
  zipTests
  editingTests
  lineKeyTests
  memberTests
  linkTests
  gitTests
  invitationTests
  dismissalTests
  fileTests
  refusalTests
  menuTests
  longListTests
  namingTests
  startingTests
  rootTests
  focusTests
  compileTests
  longCompileTests
  findingTests
  agreementTests

end WebTests
