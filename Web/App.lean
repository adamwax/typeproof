import Web.AccountPage
import Web.LastVisit
import Web.Outbox
import Web.Projects
import Web.SignIn
import Web.WorkspaceView

/-! The whole client: the page that is open, who is signed in, and what follows from everything that
happens. -/

namespace Web

open Collab

inductive Page where
  /-- Until the server has said who is signed in. -/
  | starting
  | signIn (form : SignIn)
  | projects (projects : Projects)
  | workspace (workspace : Workspace)
  | account (account : AccountPage)
deriving Inhabited

namespace Page

def signIn? : Page → Option SignIn
  | .signIn page => some page
  | _ => none

def projects? : Page → Option Projects
  | .projects page => some page
  | _ => none

def workspace? : Page → Option Workspace
  | .workspace page => some page
  | _ => none

def account? : Page → Option AccountPage
  | .account page => some page
  | _ => none

/-- What an address asks for to lead here. -/
def destination? : Page → Option Destination
  | .workspace page => some (.project page.project.id)
  | .account _ => some .account
  | .starting | .signIn _ | .projects _ => none

/-- Whether something is in a field that the next page would not have. -/
def isFilled : Page → Bool
  | .starting => false
  | .signIn { name, password, .. } => !name.isEmpty || !password.isEmpty
  | .projects { draft, query, .. } => draft.isSome || !query.isEmpty
  -- A name that is final goes along.
  | .workspace { files, members, .. } => files.naming.any (!·.isFinal) || members.any (!·.name.isEmpty)
  -- Nobody can ask for the password again that was made here.
  | .account { passwords, name, made, .. } => passwords != default || !name.isEmpty || made.isSome

end Page

/-- What to do about a server that belongs to another build of the client than this page. -/
inductive Renewal where
  | none
  /-- The page loads itself again as soon as the person pauses. -/
  | due
  /-- The browser is loading the page again. -/
  | leaving
  /-- Loading it again did not help, or did not happen. The person can try. -/
  | stuck
deriving BEq, Repr, Inhabited

/-- How somebody gets from the text to what there is to decide about, and back. -/
inductive Detour where
  | none
  /-- Escape was the last key in the text. Tab leads there now, and by itself it indents. -/
  | open_
  /-- They came from this file, and go on in there once they have decided. -/
  | taken (doc : DocId)
deriving BEq, Inhabited

/-- Where somebody goes from a project. -/
inductive Departure where
  | projects
  | account
  /-- They went back or forward, or changed the address. Without a destination it leads to the list of projects. -/
  | address (destination : Option Destination)
deriving BEq, Repr, Inhabited

structure App where
  page : Page := .starting
  account : Option Account := none
  /-- How many projects this page has made, joined, renamed or deleted. -/
  changes : Nat := 0
  /-- What the address asks for, until it can be opened. -/
  wanted : Option Destination := none
  /-- Where the person goes once the server has done what they have decided in the project that is open. -/
  departure : Option Departure := none
  /-- What the addresses of this server start with. -/
  origin : String := ""
  /-- What the page before this one left, until its project is open. -/
  left : Option Bookmark := none
  /-- Whether the page has loaded itself again since the server last took it. -/
  isReloaded : Bool := false
  renewal : Renewal := .none
  /-- What effects call the field that the keys go to, unless they go to something else. -/
  field : Option String := none
  outbox : Outbox := {}
  /-- The files that a newer page has left edits of which this one cannot read. They stay in the browser's storage. -/
  unreadable : List DocId := []
  /-- Whether to ask before signing out, because the server does not have every edit yet. -/
  isAsking : Bool := false
  detour : Detour := .none
  settings : Settings := {}
  /-- Whether the keys go to this window. If they go to another one, it is the one that the person has used last. -/
  hasFocus : Bool := true
  /-- What the browser remembers of the project that is open, as far as this page has seen to it since it got the focus. -/
  remembered : Option LastVisit := none
  /-- Whether the browser is to take in before long where the person has gone. -/
  isMoving : Bool := false
  /-- What the edits of a project wait for that somebody has left. That is still to be said, once the browser has stored them. -/
  farewell : Option String := none
  /-- Something said in passing at the foot of the page. -/
  notice : Option String := none
  /-- What shows of the window. A keyboard on the screen can cover the rest. -/
  window : View := { left := 0, top := 0, width := 1280, height := 800, contentWidth := 1280, contentHeight := 800 }
  /-- How high the window has been at most since it is as wide as now. In some browsers a keyboard on the screen makes it
  smaller. -/
  tallest : Float := 0
  pixelRatio : Float := 1
  /-- The width of a character in the editor's font. -/
  cell : Float := 8.4
  isMac : Bool := false
  /-- Whether people mostly point with a finger. -/
  isTouch : Bool := false
  /-- Whether to write dates and times as Americans do. -/
  isAmerican : Bool := false
  /-- How many minutes the clock here is ahead of UTC. -/
  utcOffset : Int := 0
deriving Inhabited

namespace App

inductive Msg where
  | signIn (message : SignIn.Msg)
  | projects (message : Projects.Msg)
  | workspace (message : Workspace.Msg)
  | account (message : AccountPage.Msg)
  /-- Goes back to the list of projects. -/
  | leave
  | openAccount
  | signOut
  /-- The answer to whether to sign out is no. -/
  | stay
  | outbox (message : Outbox.Msg)
  /-- An earlier page left these edits. -/
  | inherited (edits : Unsent)
  /-- The browser has stored the edits with this key, or taken them out, as it was asked last. Or it could not. -/
  | written (key : String) (succeeded : Bool)
  /-- A newer page left something under this key that this one cannot read. -/
  | unreadable (key : String)
  | reload
  | turnTheme
  | closeNotice
  /-- The pointer was pressed on the bar at the top. That does not take the focus from the text. -/
  | keepFocus
  | key (key : Key)
  /-- Another part of the window shows. -/
  | resized (window : View)
  /-- The browser tells about itself at the start, and again when something about it changes. -/
  | environment (environment : Environment)
  | measured (cell : Float)
  /-- The person went back or forward, or changed the address. Without a destination it leads to the list of
  projects. -/
  | visit (destination : Option Destination)
  | alarm (alarm : Alarm)
  | connected
  | disconnected
  /-- The server ended the connection and does not want it back. -/
  | dismissed (reason : String)
  | received (message : ServerMessage)
  | answered (request : Request) (response : Response)
  /-- Answers `Effect.readClock`, with what the clocks showed at each time that was asked about. -/
  | clock (now : Moment) (moments : Array (Time × Moment))
  /-- Answers `Effect.readClipboard`, with `none` if the browser refused. -/
  | pasted (text : Option String)
  /-- The browser has not done what `Effect.copy` asked for. -/
  | notCopied
  /-- Answers `Effect.readFolder` as in `Event.folderRead`. -/
  | unfolded (folder : FileId) (inside : Array File) (unread : Array String)
  /-- The person has come back to this window from another one. -/
  | returned
  /-- They have gone from it to another one. -/
  | away
  /-- Answers `Effect.remind`, with `none` if the browser remembers nothing. -/
  | reminded (visit : Option LastVisit)
  /-- The page can go away at any moment, without another word. -/
  | hidden

/-- Does something on a page if it is the one that is open. -/
def on {σ : Type} (part : Page → Option σ) (whole : σ → Page) (action : Act σ Unit) : Act App Unit :=
  fun app effects =>
    match part app.page with
    | some page =>
      let ((_, page), effects) := action page effects
      (((), { app with page := whole page }), effects)
    | none => (((), app), effects)

/-- Does something in the project that is open, and has the others hear where the person has gone. Not every browser tells that the text
area has lost the focus when it leaves the page. -/
def inWorkspace (action : Act Workspace Unit) : Act App Unit := on Page.workspace? .workspace do
  action
  modify fun workspace =>
    if workspace.hasTextArea then workspace
    else { workspace with source := { workspace.source with frame := { workspace.source.frame with focused := false } } }
  Workspace.watchPlace

/-- Does something with the edits that wait to be sent, and then goes on sending those of whoever is signed in. -/
def inOutbox (action : Act Outbox Unit) : Act App Unit := do
  let { account, renewal, .. } ← get
  within (·.outbox) (fun app outbox => { app with outbox }) do
    action
    if let (some account, .none) := (account, renewal) then Outbox.send account.user

/-- Changes what the person has set, and has the browser keep it. -/
def adjust (change : Settings → Settings) : Act App Unit := do
  let old := (← get).settings
  let settings := change old
  if settings != old then
    modify ({ · with settings })
    cause (.keep settings)

/-- Whether the browser asks before the page goes away. It does while something is only on this page, or on its way to the server. If
it asked about everything that the server lacks, people would learn to click the question away. -/
def isNeeded (app : App) : Bool :=
  app.renewal != .leaving && (!app.outbox.isKept || app.page.workspace?.any fun workspace =>
    !workspace.isKept || workspace.isSaving || workspace.isTakingIn)

def askWho : Act App Unit := do
  modify fun app =>
    -- Most people who get a link have no account yet.
    let isInvited := app.wanted matches some (.invitation _)
    { app with page := .signIn { isNew := isInvited, isInvited }, account := none }
  cause (.focus "name")

/-- Whether someone can go there right away. A project that is not in their list may have been shared since. -/
private def knows (account : Account) : Destination → Bool
  | .project id => account.projects.any (·.id == id)
  | .account => true
  | .invitation _ => false

def openProject (project : ProjectInfo) : Act App Unit := do
  on Page.projects? .projects Projects.stopNaming
  let app ← get
  if let some account := app.account then
    let source : Source := {
      canWrite := project.role.covers .commenter
      suggests := project.role == .commenter || app.settings.suggestsIn.contains project.id
      isMac := app.isMac, isTouch := app.isTouch, frame := { cell := app.cell }
      spelling := { isOn := app.settings.checksSpelling }
      comments := {
        user := account.user, role := project.role, isOpen := app.settings.listsComments, isAmerican := app.isAmerican } }
    let viewer : Viewer := { pixelRatio := app.pixelRatio, isMac := app.isMac }
    let workspace : Workspace := {
      project, user := account.user, origin := app.origin, utcOffset := app.utcOffset, source, viewer
      follows := app.settings.follows, unreadable := app.unreadable }
    let left := app.left.filter (·.project == some project.id)
    match left with
    | none => set { app with wanted := none, left := none, page := .workspace workspace }
    | some left =>
      let (parcels, others) := app.outbox.waiting.partition fun { edits, .. } =>
        edits.user == account.user && left.edits == some edits.key
      set { app with
        wanted := none, left := none, page := .workspace (left.restore workspace)
        outbox := { app.outbox with waiting := others } }
      for { edits, .. } in parcels do inWorkspace (Workspace.takeUp edits left.made)
    cause (.remind (LastVisit.key account.user project.id))
    -- The keys wait for the first text, unless they went somewhere else on the page before this one.
    unless left.any (·.isElsewhere) do cause (.focusUnlessTouch "input")
    inWorkspace Workspace.connect

/-- Has the browser remember where the person is in the project that is open, for the next time. If they have gone on in another window,
that one counts. -/
def remember (isOpen : Bool := true) : Act App Unit := do
  let { page, hasFocus, remembered, .. } ← get
  if let some workspace := page.workspace? then
    -- Before the files are here, there is nothing to say about them.
    if hasFocus && workspace.isLoaded then
      let visit := LastVisit.ofWorkspace workspace
      if !isOpen || remembered != some visit then
        modify ({ · with remembered := some visit })
        cause (.remember (LastVisit.key workspace.user workspace.project.id) (Wire.encode visit) isOpen)

/-- Has the browser do so before long. Whoever goes on does not put that off. -/
def rememberSoon : Act App Unit := do
  let { page, isMoving, hasFocus, .. } ← get
  if !isMoving && hasFocus && page.workspace?.isSome then
    modify ({ · with isMoving := true })
    cause (.setAlarm .remember Alarm.visitPause)

/-- Whether a keyboard on the screen takes a good part of the window. The bars of the browser come and go, too. -/
def hasKeyboard (app : App) : Bool := app.isTouch && app.window.height + 120 < app.tallest

def resize (window : View) : Act App Unit := do
  let app ← get
  let tallest := if window.width == app.window.width then max app.tallest window.contentHeight else window.contentHeight
  set { app with window, tallest }
  -- A keyboard on the screen can cover the field that it came up for. The source sees to its caret itself.
  let isInSource := app.page.workspace?.any (·.source.frame.focused)
  if app.isTouch && window.height < app.window.height && !isInSource then cause .revealFocus
  if app.hasKeyboard && app.window.height < window.height then inWorkspace (Workspace.inSource Commenting.reveal)

/-- Whether a keyboard leaves so little room that only what someone is writing in should show. -/
def isCramped (app : App) : Bool := app.hasKeyboard && app.window.height < 480

/-! ### Another build of the client -/

/-- What the next page needs to show the same as this one. -/
def bookmark (app : App) : Bookmark :=
  match app.page.workspace? with
  | some workspace => .ofWorkspace app.settings.theme workspace app.field
  | none => { theme := app.settings.theme }

/-- Whether someone is in a field that the next page would not have, or has left something in one. Texts, comments and a name that is
final go along. -/
def isFilling (app : App) : Bool :=
  let goesAlong (name : String) : Bool := name == "input" || name == Rest.fieldName || app.page.workspace?.any fun { files, source, .. } =>
    (name == Files.fieldName && files.naming.any (·.isFinal)) || source.comments.fields.any (·.1.name == name)
  app.page.isFilled || app.field.any (!goesAlong ·)

/-- Loads the page again, as soon as that loses nothing. The next page finds the edits that the server lacks in the
browser's storage. -/
def reload : Act App Unit := do
  let app@{ page, outbox, .. } ← get
  let isBusy := page.workspace?.any fun workspace =>
    workspace.source.isComposing || !workspace.source.comments.returned.isEmpty || workspace.isTakingIn
  if isBusy || app.isFilling || !outbox.isKept then
    modify ({ · with renewal := .due })
    cause (.setAlarm .reload Alarm.workPause)
  else
    remember
    inWorkspace do
      Workspace.storeEdits (isLast := true)
      -- What is written from here on would come too late for the storage.
      modify fun workspace => { workspace with
        connection := .connecting, source := { workspace.source with canWrite := false } }
    modify ({ · with renewal := .leaving })
    cause (.reload (Wire.encode (← get).bookmark))
    cause (.setAlarm .reload Alarm.loadTime)

/-- The browser has not loaded the page again, so it has to go on. -/
def goOn : Act App Unit := do
  modify ({ · with renewal := .stuck })
  inWorkspace <| modify fun workspace => { workspace with
    connection := .offline 0, source := { workspace.source with canWrite := workspace.canComment } }

/-- The server takes nothing from this page, because it belongs to another build. So the page loads itself again when
the person pauses. If it has just done that, something on the way keeps the old page, and the person is told. -/
def outdated : Act App Unit := do
  inWorkspace Workspace.hangUp
  within (·.outbox) (fun app outbox => { app with outbox }) Outbox.hangUp
  let { page, isReloaded, .. } ← get
  modify ({ · with renewal := if isReloaded then .stuck else .due })
  unless isReloaded do
    if page.workspace?.any (!·.isLoaded) then reload else cause (.setAlarm .reload Alarm.workPause)

/-- The server takes messages from this page. -/
def accepted : Act App Unit := do
  let { isReloaded, unreadable, .. } ← get
  -- That changes are missing is worth more than that.
  if isReloaded && unreadable.isEmpty then cause (.notify "Typeproof was updated.")
  modify ({ · with isReloaded := false, renewal := .none })

/-- Asks who is signed in, and for their projects. -/
def askForAccount : Act App Unit := do cause (.ask (.readAccount (← get).changes))

/-- Changes the list of projects as the server has just done. -/
def changeProjects (change : List ProjectInfo → List ProjectInfo) : Act App Unit :=
  modify fun app => { app with
    changes := app.changes + 1
    account := app.account.map fun account => { account with projects := change account.projects } }

/-- Opens the page about the account. -/
def showAccount : Act App Unit := do
  modify ({ · with wanted := none, page := .account {} })
  on Page.account? .account AccountPage.refresh

/-- Opens what the address asks for, now that it is known who is signed in. -/
def arrive (account : Account) : Act App Unit := do
  let app ← get
  let app := { app with account := some account }
  let list := { app with wanted := none, page := .projects {} }
  match app.wanted with
  | none => set list
  | some (.project id) =>
    set list
    match account.projects.find? (·.id == id) with
    | some project => openProject project
    | none => cause (.notify "That project does not exist, or nobody has shared it with you.")
  | some (.invitation secret) =>
    set { app with page := .starting }
    cause (.ask (.join secret))
  | some .account => do
    set list
    showAccount
  inOutbox (pure ())

/-- Opens the project that a link leads to, or says why not. -/
def joined (response : Response) : Act App Unit := do
  if let (some project, some _) := ((response.content : Option ProjectInfo), (← get).account) then
    changeProjects fun projects => project :: projects.filter (·.id != project.id)
    openProject project
  else
    cause (.notify response.reason)
    let mayWorkLater := response.status == 0 || 500 ≤ response.status
    if mayWorkLater then cause (.setAlarm .reconnect 3000)
    else modify ({ · with page := .projects {}, wanted := none })

/-- Tells somebody who has left a project what becomes of their edits. That is said once it is true. -/
def reassure : Act App Unit := do
  let { farewell, outbox := { waiting, .. }, .. } ← get
  if let some next := farewell then
    unless waiting.any (·.backup matches .writing _) do
      modify ({ · with farewell := none })
      if !waiting.isEmpty && waiting.all (·.backup.isComplete) then
        cause (.notify s!"Your last edits are kept in this browser, and are sent once you {next}.")

/-- Lets go of the project that is open. Edits that the server does not have yet are sent from the outbox. Without a connection they
wait until the person has done what is `next`, which they hear. -/
def close (next : Option String := none) : Act App Unit := do
  inWorkspace (Workspace.storeEdits (isLast := true))
  if let some workspace := (← get).page.workspace? then
    cause (.closeSocket .project)
    for alarm in [Alarm.reconnect, .keepScrolling, .lookOn, .sendPlace, .refreshVersions, .silence, .storeEdits,
        .readIndex, .finger, .checkWords, .placePages, .sendAgain, .depart, .remember] do
      cause (.stopAlarm alarm)
    modify ({ · with departure := none, remembered := none, isMoving := false })
    let isLate := workspace.connection != .online
    let parcels := (workspace.source.files.filter (·.hasUnsaved)).map fun file =>
      { edits := workspace.editsIn file, isLate, backup := file.backup : Parcel }
    inOutbox (modify fun outbox => parcels.foldl (·.add ·) outbox)
    if isLate && !parcels.isEmpty then
      modify ({ · with farewell := next })
      reassure

def leave : Act App Unit := do
  remember (isOpen := false)
  close (next := "are back online")
  modify ({ · with page := .projects {} })
  askForAccount

def openAccount : Act App Unit := do
  unless (← get).page matches .account _ do
    remember (isOpen := false)
    close (next := "are back online")
    showAccount

/-- Opens what the address leads to now. -/
private def visit (destination : Option Destination) : Act App Unit := do
  let { account, .. } ← get
  leave
  modify ({ · with wanted := destination })
  match account.filter fun account => destination.all (knows account) with
  | some account => arrive account
  -- The list of projects, which is on its way, comes first.
  | none => modify ({ · with page := .starting })

private def go : Departure → Act App Unit
  | .projects => leave
  | .account => openAccount
  | .address destination => visit destination

private def isDeciding (app : App) : Bool := app.page.workspace?.any (·.isDeciding)

/-- Goes where the person wants to. What they have just decided about suggestions gets to the server from here or not at all, so that has
a moment first. -/
def depart (departure : Departure) : Act App Unit := do
  let app ← get
  if !app.isDeciding then go departure
  else
    if app.departure.isNone then cause (.setAlarm .depart Alarm.partingTime)
    set { app with departure := some departure }

/-- Goes there if nothing has to wait any more, or for `isLate`, in any case. -/
private def goAfterAll (isLate : Bool := false) : Act App Unit := do
  let app ← get
  if let some departure := app.departure then
    if isLate || !app.isDeciding then go departure

/-- Stays in the project after all. -/
private def remain : Act App Unit := do
  cause (.stopAlarm .depart)
  modify ({ · with departure := none })

/-- Signs out. If the server does not have every edit yet, this asks first, because nobody else can send them. -/
def signOut : Act App Unit := do
  let { page, account, outbox, isAsking, .. } ← get
  let hasUnsent := page.workspace?.any (·.hasUnsaved) || account.any fun account => outbox.holds account.user
  modify ({ · with isAsking := hasUnsent && !isAsking })
  cause (if hasUnsent && !isAsking then .focus "answer" else .ask .signOut)

def stay : Act App Unit := do
  modify ({ · with isAsking := false })
  cause (.focusUnlessTouch "input")

/-- Goes back to the start once nobody is signed in any more. -/
def signedOut : Act App Unit := do
  let { account, .. } ← get
  -- Without an account the edits that `close` puts into the outbox stay there.
  modify ({ · with account := none, wanted := none })
  close
  if let some { user, .. } := account then
    inOutbox (Outbox.forget user)
    cause (.forgetVisits (LastVisit.key user ""))
  askWho

/-- Leaves a project that the server does not let this person into. -/
def dismissed (reason : String) : Act App Unit := do
  inWorkspace (Workspace.returnDrafts reason)
  close
  modify ({ · with page := .projects {} })
  askForAccount
  unless reason.isEmpty do cause (.notify reason)

def answered (request : Request) (response : Response) : Act App Unit := do
  let app ← get
  let refused := cause (.notify response.reason)
  -- Whether a project is still waited for on the page that asked for it.
  let isNaming := app.page.projects?.any (·.draft.any (·.waiting))
  match request with
  | .readAccount changes =>
    match (response.content : Option Account), app.page with
    | some account, .starting | some account, .signIn _ => arrive account
    | some account, _ => do
      -- This answer can be from before the last change.
      if changes < app.changes then askForAccount
      else
        set { app with account := some account }
        on Page.projects? .projects (Projects.inDates Dates.askAgain)
    | none, page =>
      if response.status == 401 then
        close (next := "have signed in")
        modify ({ · with wanted := page.destination? <|> app.wanted })
        askWho
      else if page matches .starting then
        refused
        cause (.setAlarm .reconnect 3000)
  | .register _ | .signIn _ =>
    match (response.content : Option Account) with
    | some account => arrive account
    | none => on Page.signIn? .signIn (SignIn.refuse response)
  | .signOut => if response.succeeded then signedOut else refused
  | .changePassword _ | .signOutOthers | .readGitPasswords | .makeGitPassword _ | .removeGitPassword _ =>
    -- This browser may have been signed out from another one.
    if response.status == 401 then askForAccount
    else on Page.account? .account (AccountPage.answered request response)
  | .join secret => if app.wanted == some (.invitation secret) then joined response
  | .renameProject id name =>
    if response.succeeded then
      changeProjects (·.map fun project => if project.id == id then { project with name } else project)
      on Page.projects? .projects (modify ({ · with draft := none }))
    else if isNaming then on Page.projects? .projects (Projects.refuse response.reason)
    else refused
  | .readTemplates =>
    let templates : Option (List Template) := response.content
    -- Without them there are still the usual ones.
    if let some templates := templates then on Page.projects? .projects (Projects.takeTemplates templates)
  | .createProject .. | .importZip .. | .copyProject .. =>
    let made : Option ProjectInfo := response.content
    if let .importZip _ zip := request then
      if made.isSome || !isNaming then cause (.forgetFile zip.id)
    match made with
    | some project =>
      changeProjects (project :: ·)
      if isNaming then openProject project
      else cause (.notify s!"“{project.name}” is in your projects now.")
    | none => if isNaming then on Page.projects? .projects (Projects.refuse response.reason) else refused
  | .deleteProject id =>
    if response.succeeded then changeProjects (·.filter (·.id != id)) else refused
  | _ =>
    if request.project? == app.page.workspace?.map (·.project.id) then
      inWorkspace (Workspace.answered request response)

/-- Goes on at the start if the page only waited for what an earlier one has stored under this key. -/
def goOnWith (key : String) : Act App Unit := do
  let { page, left, .. } ← get
  if page matches .starting && left.any (·.edits == some key) then
    cause (.stopAlarm .reconnect)
    askForAccount

/-! ### What there is to decide about -/

/-- What has come up by itself and waits for an answer. -/
def asides (app : App) : Array (Html Msg) :=
  let refused := app.account.toArray.flatMap fun { user, .. } => app.outbox.view user .keepFocus .outbox
  let returned := app.page.workspace?.toArray.flatMap (·.source.comments.asides .keepFocus (.workspace ∘ .comments))
  refused ++ returned

/-- Goes to the first of that. `from?` is the file that the person comes from and goes back to. -/
def turnAside (from? : Option DocId) : Act App Unit := do
  modify ({ · with detour := from?.elim .none .taken })
  cause .preventDefault
  cause (.focus Comments.returnedName)
  cause (.focus Outbox.firstChoice)

/-- Goes on in the text after that. A file that has come in the meantime does not get the keys, and neither does the text if they are in
another field by now. -/
def turnBack : Act App Unit := do
  let { detour, field, page, .. } ← get
  if let .taken doc := detour then
    modify ({ · with detour := .none })
    if field.isNone && page.workspace?.any (·.chosen == some doc) then cause (.focusUnlessTouch "input")

/-- Uses a key in the text for the way there, and tells whether it was meant for that. -/
def pressForAside (key : Key) : Act App Bool := do
  let app ← get
  let doc? := app.page.workspace?.bind (·.source.current)
  if key.key == "Tab" && key.modifiers == {} && app.detour == .open_ && !app.asides.isEmpty then
    turnAside doc?
    return true
  modify ({ · with detour := if key.key == "Escape" then .open_ else .none })
  return false

def handle : Msg → Act App Unit
  | .signIn message => on Page.signIn? .signIn (SignIn.update message)
  | .projects (.open_ project) => openProject project
  | .projects message => on Page.projects? .projects (Projects.update message)
  | .workspace message => do
    if let .editor (.key key) := message then if ← pressForAside key then return
    let listsComments (app : App) : Option Bool := app.page.workspace?.map (·.source.comments.isOpen)
    let before := listsComments (← get)
    inWorkspace (Workspace.update (← get).window.width message)
    if message matches .comments (.letGo _) then turnBack
    let hasSwitched := before != listsComments (← get)
    if let some workspace := (← get).page.workspace? then
      let { follows, project, source := { spelling, comments, suggests, .. }, .. } := workspace
      adjust fun settings =>
        let settings := { settings with follows, checksSpelling := spelling.isOn }
        -- Each project has its own choice. This is what the next new one starts with.
        let settings := if hasSwitched then { settings with listsComments := comments.isOpen } else settings
        if workspace.canEdit then settings.withSuggesting project.id suggests else settings
    rememberSoon
  | .account message => on Page.account? .account (AccountPage.update message)
  | .leave => depart .projects
  | .openAccount => depart .account
  | .signOut => signOut
  | .stay => stay
  | .outbox (.received .outdated) | .received .outdated => outdated
  | .outbox message => do
    if message matches .received _ then accepted
    inOutbox (Outbox.update message)
    if message matches .drop _ then
      inWorkspace (modify ({ · with rest := none }))
      turnBack
  | .inherited edits => do
    inOutbox (Outbox.inherit edits)
    goOnWith edits.key
  | .written key succeeded => do
    inWorkspace (Workspace.written key succeeded)
    within (·.outbox) (fun app outbox => { app with outbox }) (Outbox.written key succeeded)
    reassure
    -- What the browser cannot store would be lost if it loaded the page again.
    if !succeeded && (← get).renewal == .leaving then goOn
  | .unreadable key => do
    let doc := Unsent.docOf key
    modify fun app => { app with unreadable := doc :: app.unreadable }
    inWorkspace (modify fun workspace => { workspace with unreadable := doc :: workspace.unreadable })
    cause (.notify Unsent.newerWords)
    goOnWith key
  | .reload => reload
  | .turnTheme => adjust fun settings => { settings with theme := settings.theme.next }
  | .keepFocus => cause .preventDefault
  | .closeNotice | .alarm .closeNotice => modify ({ · with notice := none })
  | .key key => do
    let app@{ isAsking, detour, field, window, .. } ← get
    if isAsking && key.key == "Escape" then stay
    else if key.key == "Escape" && field.isNone && detour matches .taken _ then turnBack
    -- There is nothing to indent in a text that is closed.
    else if key.key == "Tab" && key.modifiers == {} && field == some Rest.fieldName && !app.asides.isEmpty then turnAside none
    else
      inWorkspace (Workspace.update window.width (.key key))
      on Page.projects? .projects (Projects.press key)
      rememberSoon
  | .resized window => resize window
  | .environment environment => do
    let { location, platform, language, utcOffset, view, pixelRatio, touch := isTouch, note, settings, hasFocus, .. } := environment
    modify ({ · with
      pixelRatio, utcOffset, isTouch, hasFocus, origin := location.origin, isAmerican := language == "en-US"
      isMac := platform.startsWith "Mac" || platform.startsWith "iP" })
    resize view
    inWorkspace do
      modify fun workspace => { workspace with utcOffset, source := { workspace.source with isTouch } }
      Workspace.inViewer (modify ({ · with pixelRatio }))
    if (← get).page matches .starting then
      if let some words := settings then modify ({ · with settings := .ofWords words })
    if let some note := note then
      let left : Option Bookmark := Wire.decode note
      modify fun app => { app with
        left, isReloaded := true
        settings := { app.settings with theme := (left.map (·.theme)).getD app.settings.theme } }
    let { page, left, .. } ← get
    if page matches .starting then
      -- Edits of the file to go back to have to be here before it opens.
      if left.any (·.edits.isSome) then cause (.setAlarm .reconnect Alarm.handover) else askForAccount
      cause .inherit
  | .measured cell => do
    modify ({ · with cell })
    inWorkspace (Workspace.inSource do
      modify fun source => { source with frame := { source.frame with cell } }
      Source.rewrap)
  | .visit destination => do
    if (← get).page.destination? == destination then remain else depart (.address destination)
  | .alarm .reconnect => do
    if (← get).page matches .starting then askForAccount else inWorkspace Workspace.connect
  | .alarm .keepScrolling => inWorkspace do
    Workspace.inSource Source.keepScrolling
    Workspace.inViewer Viewer.keepScrolling
  | .alarm .lookOn => inWorkspace (Workspace.inViewer Viewer.lookOn)
  | .alarm .sendPlace => inWorkspace Workspace.sendPlace
  | .alarm .readIndex => inWorkspace (Workspace.inSource Source.readIndex)
  | .alarm .finger => inWorkspace do
    Workspace.inSource Source.rest
    Workspace.inViewer Viewer.rest
  | .alarm .checkWords => inWorkspace (Workspace.inSource Source.checkWords)
  | .alarm .placePages => inWorkspace do
    modify fun workspace => { workspace with fresh := workspace.fresh.hurry }
    Workspace.keepPages
  | .alarm .refreshVersions => inWorkspace (Workspace.inVersions Versions.refresh)
  | .alarm .silence => inWorkspace Workspace.doubt
  | .alarm .sendAgain => inWorkspace Workspace.sendAgain
  | .alarm .storeEdits => inWorkspace Workspace.storeEdits
  | .alarm .resend => inOutbox Outbox.wake
  | .alarm .reload => do
    match (← get).renewal with
    | .due => reload
    | .leaving => goOn
    | .none | .stuck => pure ()
  | .alarm .depart => goAfterAll (isLate := true)
  | .alarm .menu => inWorkspace (Workspace.inSource Source.leaveMenu)
  | .alarm .remember => do
    modify ({ · with isMoving := false })
    remember
  | .alarm .endDrag => do
    inWorkspace Workspace.unmarkTargets
    on Page.projects? .projects (Projects.update .leave)
  | .connected => inWorkspace Workspace.connected
  | .disconnected => inWorkspace Workspace.disconnected
  | .dismissed reason => dismissed reason
  | .received message => do
    accepted
    inWorkspace Workspace.listen
    let isJoining := (← get).page.workspace?.any (·.connection != .online)
    match message with
    | .failed reason => if isJoining then dismissed reason else inWorkspace (Workspace.receive message)
    | _ => inWorkspace (Workspace.receive message)
    if message matches .joined .. then
      -- Other pages may have gone away since the last time, and the server can be reached.
      cause .inherit
      inOutbox Outbox.hurry
  | .answered request response => answered request response
  | .clock now moments => do
    let { isAmerican, .. } ← get
    inWorkspace do
      Workspace.inVersions fun _ => Versions.date now moments isAmerican
      Workspace.inSource (Commenting.date now moments)
    on Page.projects? .projects (Projects.date now moments isAmerican)
    on Page.account? .account (AccountPage.date now moments isAmerican)
  | .pasted none => cause (.notify "The browser does not let this page read the clipboard.")
  | .pasted (some text) => do inWorkspace (Workspace.update (← get).window.width (.editor (.paste text #[])))
  | .notCopied => cause (.notify "The browser did not let this page copy that. Try once more.")
  | .unfolded folder inside unread => do
    if (← get).page.workspace?.isSome then inWorkspace (Workspace.unfold folder inside unread)
    else for file in inside do cause (.forgetFile file.id)
  | .reminded visit? => do
    let { window, .. } ← get
    if let some visit := visit? then inWorkspace (modify (visit.restore window.width))
  | .away => do
    remember
    modify ({ · with hasFocus := false })
  | .returned => do
    -- Another window can have told the browser something else since.
    modify ({ · with hasFocus := true, remembered := none })
    -- Something may have changed meanwhile.
    if (← get).page matches .projects _ then askForAccount
    on Page.account? .account AccountPage.refresh
  | .hidden => do
    inWorkspace do
      -- A keyboard can still be composing the last word.
      if (← get).source.isComposing then Workspace.inSource (Source.act (·.commit))
      Workspace.storeEdits (isLast := true)
    remember
    within (·.outbox) (fun app outbox => { app with outbox }) Outbox.storeAgain

def update (message : Msg) : Act App Unit := do
  -- Someone is at work.
  if (← get).renewal == .due && message matches .workspace _ | .projects _ | .key _ then
    cause (.setAlarm .reload Alarm.workPause)
  handle message
  goAfterAll
  if let some { projects, .. } := (← get).account then on Page.projects? .projects (Projects.askWhen projects)
  on Page.account? .account AccountPage.askWhen

/-- What follows from something that happens: the client after it, and what to ask of the browser. -/
def step (app : App) (message : Msg) : App × Array Effect :=
  let ((_, app), effects) := update message app #[]
  effects.foldl (init := (app, #[])) fun (app, effects) effect =>
    match effect with
    | .notify text => ({ app with notice := some text }, effects.push (.setAlarm .closeNotice 8000))
    | .refuse edits reason goesOn =>
      let ((_, outbox), effects) := Outbox.refuse { edits, reason } goesOn app.outbox effects
      ({ app with outbox }, effects)
    | _ => (app, effects.push effect)

/-! ### What the person sees -/

def title (app : App) : String :=
  match app.page with
  | .workspace workspace => s!"{workspace.project.name} · Typeproof"
  | .projects _ => "Projects · Typeproof"
  | .account _ => "Account · Typeproof"
  | .starting | .signIn _ => "Typeproof"

/-- What the address leads to while this is on screen. If that has changed already, the page follows. -/
def destination (app : App) : Option Destination :=
  if let some (.address destination) := app.departure then destination
  else if app.page matches .starting | .signIn _ then app.wanted else app.page.destination?

open Html Attribute Controls

def bar (app : App) : Html Msg :=
  let (icon, theme) := match app.settings.theme with
    | .system => (Icon.halfMoon, "Theme: as on this computer")
    | .light => (Icon.sun, "Theme: light")
    | .dark => (Icon.moon, "Theme: dark")
  let others := #[iconButton theme icon .turnTheme] ++
    if app.account.isSome then #[iconButton "Account" Icon.person .openAccount (isOn := app.page matches .account _)] else #[]
  let brand := button #[cls "brand", .title "All projects", label "Typeproof, all projects",
    onClick .leave] #[Icon.mark, textIn "span" #[cls "wordmark"] "Typeproof"]
  let strip (kind : String) (content : Array (Html Msg)) : Html Msg :=
    node "header" #[cls kind, .onEvent .mouseDown .keepFocus] content
  match app.page with
  | .workspace workspace => strip "bar" (#[brand] ++ workspace.bar others .workspace)
  | .projects _ | .account _ => strip "bar" (#[brand, span #[cls "grow"] #[]] ++ others)
  | .starting | .signIn _ => strip "bar bare" (#[span #[cls "grow"] #[]] ++ others)

def view (app : App) : Html Msg :=
  let content := match app.page with
    | .starting => #[]
    | .signIn form => #[(form.view .signIn).keyed "sign-in"]
    | .projects projects =>
      let { user, projects := all } := app.account.getD default
      projects.view user all app.window.height .projects
    | .workspace workspace => workspace.view .workspace ++ workspace.overlay .workspace
    | .account page => #[page.view (app.account.getD default).user .account .signOut]
  let warning? := app.outbox.warning? (app.account.map (·.user))
  let notice := match app.notice, warning?, app.renewal with
    | some words, _, _ => #[(div #[cls "notice", role "status"] #[textIn "span" #[] words,
        iconButton "Close" Icon.close .closeNotice]).keyed "notice"]
    | none, some words, _ => #[(div #[cls "notice", role "status"] #[textIn "span" #[] words]).keyed "warning"]
    | none, none, .stuck => #[(div #[cls "notice", role "status"] #[
        textIn "span" #[] "Typeproof was updated, but this page is still the old one.",
        textButton "" "Reload" .reload]).keyed "update"]
    | none, none, _ => #[]
  let doubt := if app.isAsking then
      #[(question "Sign out without saving?"
        "Your last edits have not reached the server. They are lost if you sign out now."
        ("Stay", .stay) ("Sign out anyway", .signOut)).keyed "signing out"]
    else #[]
  let asides := app.asides
  let asides := if asides.isEmpty then #[] else #[(div #[cls "asides"] asides).keyed "asides"]
  let { top, height, contentHeight, .. } := app.window
  let place := if height < contentHeight then #[.style "top" s!"{top}px", .style "height" s!"{height}px"] else #[]
  let colours := match app.page with
    | .workspace workspace => workspace.colours.map fun (name, colour) => .style name colour
    | _ => #[]
  div (#[classes [("app", true), ("touch", app.isTouch), ("cramped", app.isCramped)]] ++ place ++ colours)
    (#[app.bar.keyed "bar"] ++ content ++ asides ++ doubt ++ notice)

end App

end Web
