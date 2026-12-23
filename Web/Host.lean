import Init.Data.Queue
import Std.Data.HashMap
import Web.App
import Web.Dom
import Web.Painter
import Web.Style

/-! Runs the client in a browser. Events go in and commands come out, and nothing else happens. -/

namespace Web

open Collab

namespace Alarm

def all : List Alarm := [.reconnect, .closeNotice, .keepScrolling, .lookOn, .sendPlace, .endDrag, .refreshVersions,
  .silence, .storeEdits, .resend, .reload, .readIndex, .finger, .checkWords, .placePages, .sendAgain, .depart, .menu, .remember]

def timer (alarm : Alarm) : TimerId := all.idxOf alarm

end Alarm

/-- A connection to the server, open or about to be. -/
structure Socket where
  id : SocketId
  line : Line
  isOpen : Bool := false
deriving Inhabited

/-- Everything the client keeps from one event to the next. -/
structure Host where
  app : App := {}
  /-- The page as the browser has it. -/
  page : Option (Mounted App.Msg) := none
  nextNode : NodeId := NodeId.firstFree
  /-- What on the page has got the focus last, although it may be gone since. Another window can have the focus meanwhile. -/
  focused : NodeId := NodeId.body
  /-- What had it before, the last first. -/
  before : List NodeId := []
  /-- At most one for each line. Events of others are ignored. -/
  sockets : List Socket := []
  nextSocket : SocketId := 0
  /-- Requests that have not been answered yet. -/
  asked : Std.HashMap RequestId Request := {}
  nextRequest : RequestId := 1
  /-- Uploads that begin when others are over. -/
  waiting : Std.Queue Request := ∅
  /-- What the browser's storage was asked last for each key, unless that is done. -/
  writes : List (WriteId × String) := []
  nextWrite : WriteId := 0
  /-- Where the address leads that the browser shows. -/
  destination : Option Destination := none
  painter : Painter := {}
deriving Inhabited

namespace Host

abbrev Run := StateT Host (StateM (Array Command))

def command (command : Command) : Run Unit :=
  fun host commands => (((), host), commands.push command)

def socket? (host : Host) (line : Line) : Option Socket := host.sockets.find? (·.line == line)

/-- Ends the connection on a line if there is one. -/
def hangUp (line : Line) : Run Unit := do
  let host ← get
  if let some socket := host.socket? line then
    set { host with sockets := host.sockets.filter (·.line != line) }
    command (.closeSocket socket.id)

/-- Does something with an element that is on the page. -/
def withNode (name : String) (make : NodeId → Command) : Run Unit := do
  if let some node := (← get).page.bind (·.named name) then command (make node)

/-- Moves the focus. If another window has it, the browser only tells once that one is left. -/
def focus (name : String) : Run Unit := withNode name .focus *> modify fun host =>
  { host with focused := (host.page.bind (·.named name)).getD host.focused }

/-- Gives the focus back to what people wrote or read in last, if that is still on the page, or else to what goes by a name. -/
def returnFocus (name : String) : Run Unit := do
  let host ← get
  match (host.focused :: host.before).find? fun node => host.page.any (·.takesKeys node) with
  | some node => command (.focus node) *> set { host with focused := node }
  | none => focus name

/-- Takes the focus from the text. Then nothing has it. -/
def blurText : Run Unit := withNode "input" .blur *> modify fun host =>
  { host with focused := if host.page.bind (·.named "input") == some host.focused then NodeId.body else host.focused }

/-- Asks the browser's storage for something. Nobody waits any more for what it was asked under this key before. -/
def write (key : String) (make : WriteId → Command) : Run Unit := do
  let host ← get
  let id := host.nextWrite
  set { host with writes := (id, key) :: host.writes.filter (·.2 != key), nextWrite := id + 1 }
  command (make id)

/-- How many files go up at the same time. A browser has few connections to a server, and other requests need some, too. -/
def mostUploads : Nat := 4

def ask (request : Request) : Run Unit := do
  let host ← get
  let id := host.nextRequest
  let (method, url, body) := request.parts
  set { host with asked := host.asked.insert id request, nextRequest := id + 1 }
  command (.fetch id method url #[] body)

def perform : Effect → Run Unit
  | .send message line => do
    if let some socket := (← get).socket? line then
      if socket.isOpen then command (.send socket.id (encode message))
  | .openSocket line => do
    hangUp line
    let host ← get
    let id := host.nextSocket
    set { host with sockets := { id, line } :: host.sockets, nextSocket := id + 1 }
    command (.openSocket id "/socket")
  | .closeSocket line => hangUp line
  | .ask request => do
    let host ← get
    let uploads := host.asked.fold (fun count _ request => if request.uploaded?.isSome then count + 1 else count) 0
    if request.uploaded?.isSome && mostUploads ≤ uploads then set { host with waiting := host.waiting.enqueue request }
    else ask request
  | .setAlarm alarm milliseconds => command (.startTimer alarm.timer milliseconds)
  | .stopAlarm alarm => command (.stopTimer alarm.timer)
  | .focus name => focus name
  | .focusUnlessTouch name => do unless (← get).app.isTouch do focus name
  | .returnFocus name => do unless (← get).app.isTouch do returnFocus name
  | .openKeyboard => do
    -- It may have been put away while the text kept the focus.
    unless (← get).app.hasKeyboard do blurText
    focus "input"
  | .closeKeyboard => blurText
  | .select name start stop => withNode name (.select · start stop)
  | .scroll name left top => withNode name (.scrollTo · left top)
  | .scrollBy name left top => withNode name (.scrollBy · left top)
  | .reveal name => withNode name .reveal
  | .revealFocus => command .revealFocus
  | .capture name pointer => withNode name (.capturePointer · pointer)
  | .copy text => command (.writeClipboard text)
  | .readClipboard => command .readClipboard
  | .download name text => command (.download name "text/plain" text.toUTF8)
  | .forgetFile file => command (.forgetFile file)
  | .readFolder folder => command (.readFolder folder)
  | .preventDefault => command .preventDefault
  | .stopPropagation => command .stopPropagation
  | .notify _ | .refuse .. => pure ()
  | .readClock times => command (.readClock (times.map (·.toFloat)))
  | .store edits => write edits.key (.store · edits.key edits.toBytes)
  | .unstore key => write key (.unstore · key)
  | .inherit => command .inherit
  | .reload note => command (.reload note)
  | .keep settings => command (.keep settings.words)
  | .remember name visit isOpen => command (.remember name visit LastVisit.mostProjects isOpen)
  | .remind name => command (.remind name)
  | .forgetVisits start => command (.forget start)

/-- Changes the painter, and has the browser follow. -/
def withPainter (change : Painter → Painter × Array Command) : Run Unit := do
  let (painter, commands) := change (← get).painter
  modify ({ · with painter })
  commands.forM command

/-- Everything on the page that shows a PDF. -/
def viewers : Run (List Viewer) :=
  return (← get).app.page.workspace?.elim [] fun { viewer, .. } => [viewer]

/-- Has the next image unpacked for the pages that people see. -/
def unpackNext : Run Unit := do
  let viewers ← viewers
  withPainter (·.unpackNext (.mk fun _ => viewers.map fun viewer => (viewer.name, viewer.currentPage viewer.places)))

/-- Paints the pages whose canvas is new or has changed. -/
def paint (pictures : Array (NodeId × Picture)) (gone : Array NodeId) : Run Unit := do
  if pictures.isEmpty && gone.isEmpty then return
  modify fun host => { host with painter := host.painter.forget gone }
  let viewers := (← viewers).map fun { name, drawings, .. } => (name, drawings)
  for (canvas, picture) in pictures do
    if let some drawing := (viewers.lookup picture.viewer).bind (·[picture.page]?) then
      withPainter (·.load drawing)
      withPainter (·.show_ canvas picture drawing)
  withPainter (·.trim viewers)
  unpackNext

/-- Brings what the browser shows up to date with the client, which was `old` before. -/
def refresh (old : Option App) : Run Unit := do
  let host ← get
  let app := host.app
  let html := app.view
  let change : PatchM (Mounted App.Msg) := match host.page with
    | some page => Dom.patch page html
    | none => do
      let page ← Dom.mount html
      Dom.send (.insert NodeId.body page.node none)
      return page
  let (page, patch) := change { nextNode := host.nextNode }
  set { host with page := some page, nextNode := patch.nextNode }
  patch.commands.forM command
  paint patch.pictures patch.gone
  unless old.any (·.title == app.title) do command (.setTitle app.title)
  let theme := app.settings.theme
  unless old.any (·.settings.theme == theme) do
    command (.setAttribute NodeId.body "data-theme" theme.name)
  if app.destination != host.destination then
    modify ({ · with destination := app.destination })
    -- Someone who goes back should not come to a link again that they have opened.
    let isPassed := host.destination matches some (.invitation _)
    command (.setLocation ((app.destination.map (·.fragment)).getD "/") (push := !isPassed))

/-- Tells the client what happened, and then does what it asks for. -/
def tell (message : App.Msg) : Run Unit := do
  let { app := old, page, focused, .. } ← get
  let (app, effects) := { old with field := page.bind (·.fieldAt? focused) }.step message
  modify ({ · with app })
  refresh old
  effects.forM perform

/-- Hands the answer to a request over, and lets go of the file that went with it. -/
def finish (id : RequestId) (response : Response) : Run Unit := do
  let host ← get
  if let some request := host.asked[id]? then
    set { host with asked := host.asked.erase id }
    if let some file := request.uploaded? then
      command (.forgetFile file.id)
      if let some (next, waiting) := host.waiting.dequeue? then
        modify ({ · with waiting })
        ask next
    tell (.answered request response)

/-- The code that a socket closes with when the server does not allow it any more. -/
def policyViolation : Nat := 1008

def handle : Event → Run Unit
  | .environment environment => do
    let host ← get
    if host.app.page matches .starting then
      let destination := Destination.ofFragment environment.location.fragment
      set { host with destination, app := { host.app with wanted := destination } }
    tell (.environment environment)
  | .dom .contextRestored node _ _ => withPainter (·.restore node)
  | .dom kind node target detail => do
    if let .edit edit := detail then
      modify fun host => { host with page := host.page.map fun page => (page.withValue? target edit.value).getD page }
    if node == NodeId.window then
      match kind, detail with
      | .keyDown, .key key => tell (.key key)
      | .resize, .view view => tell (.resized view)
      -- Otherwise the browser opens a file that is dropped where nothing takes it. These places do not refuse it, since a browser hears
      -- their answer a little late, and would still refuse a file that has just come to a place for it.
      | .dragOver, _ | .drop, _ => command .preventDefault
      | .beforeUnload, _ => do
        tell .hidden
        if (← get).app.isNeeded then command .preventDefault
      | .pageHide, _ => tell .hidden
      | .focus, _ => tell .returned
      | .blur, _ => tell .away
      | .focusIn, _ => modify ({ · with focused := target })
      | _, _ => pure ()
    else if let some message := (← get).page.bind (·.message kind node detail) then
      tell message
  | .moved location => do
    let destination := Destination.ofFragment location.fragment
    modify ({ · with destination })
    tell (.visit destination)
  | .timer timer => do
    if let some alarm := Alarm.all[timer]? then tell (.alarm alarm)
  | .socketOpened id => do
    let host ← get
    if let some { line, .. } := host.sockets.find? (·.id == id) then
      set { host with sockets := { id, line, isOpen := true } :: host.sockets.filter (·.id != id) }
      tell (match line with
        | .project => .connected
        | .outbox => .outbox .connected)
  | .socketMessage id data => do
    if let some { line, .. } := (← get).sockets.find? (·.id == id) then
      if let some message := decode data then
        tell (match line with
          | .project => .received message
          | .outbox => .outbox (.received message))
  | .socketClosed id code reason => do
    let host ← get
    if let some { line, .. } := host.sockets.find? (·.id == id) then
      set { host with sockets := host.sockets.filter (·.id != id) }
      tell (match line with
        | .project => if code == policyViolation then .dismissed reason else .disconnected
        | .outbox => .outbox .disconnected)
  | .responded request response => finish request response
  | .requestFailed request _ => finish request .missing
  | .textMeasured _ width _ _ => tell (.measured (width / Style.sample.length.toFloat))
  | .imageReady image width height => do
    withPainter (·.arrive image width height)
    unpackNext
  | .imageFailed image => do
    withPainter (·.fail image)
    unpackNext
  | .clock now times =>
    let moment (time : Float × Int) : Time × Moment :=
      let (time, offset) := (time.1.toUInt64.toNat, time.2)
      (time, .of time offset)
    tell (.clock (moment now).2 (times.map moment))
  | .clipboard text? => tell (.pasted text?)
  | .notCopied => tell .notCopied
  | .folderRead folder inside unread => tell (.unfolded folder inside unread)
  | .inherited name data =>
    match Unsent.ofBytes data with
    | some edits => tell (.inherited edits)
    | none => do
      command (.release name)
      tell (.unreadable name)
  | .written id succeeded => do
    let host ← get
    if let some key := host.writes.lookup id then
      set { host with writes := host.writes.filter (·.1 != id) }
      tell (.written key succeeded)
  | .reminded note => tell (.reminded (note.bind Wire.decode))
  | _ => pure ()

/-- Sets the page up, before the first event. -/
def prepare : Run Unit := do
  let style := (← get).nextNode
  modify ({ · with nextNode := style + 1 })
  command (.createElement style "style")
  command (.setText style Style.sheet)
  command (.insert NodeId.head style none)
  for kind in [EventKind.keyDown, .resize, .dragOver, .drop, .beforeUnload, .pageHide, .focus, .blur, .focusIn] do
    command (.listen NodeId.window kind)
  command (.measureText 0 Style.codeFont Style.sample)
  refresh none

def start : Host × Array Command :=
  let ((_, host), commands) := prepare {} #[]
  (host, commands)

/-- Handles an event: the client after it, and what the browser has to do. -/
def step (host : Host) (event : Event) : Host × Array Command :=
  let ((_, next), commands) := handle event host #[]
  (if next.focused == host.focused then next else { next with before := (host.focused :: next.before).take 20 }, commands)

end Host

end Web
