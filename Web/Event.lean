import Web.Wire

/-!
What the browser tells Lean. The shim encodes one `Event` per call to `typeproof_dispatch`.

Coordinates and sizes are CSS pixels measured from the top left of the window. Text positions count
Unicode scalar values.
-/

namespace Web

/--
Names a DOM node. Lean picks the number when it creates the node, starting at `NodeId.firstFree`.
-/
abbrev NodeId := Nat

namespace NodeId

def window : NodeId := 0
def document : NodeId := 1
def head : NodeId := 2
def body : NodeId := 3
def firstFree : NodeId := 16

end NodeId

/-! Lean picks these numbers too, except `FileId`, which the shim assigns. -/

abbrev SocketId := Nat
abbrev RequestId := Nat
abbrev TimerId := Nat
abbrev PathId := Nat
abbrev ImageId := Nat
abbrev FileId := Nat
/-- Something that the browser's storage is asked to do. -/
abbrev WriteId := Nat

inductive EventKind where
  | click
  | doubleClick
  | contextMenu
  | mouseDown
  | mouseUp
  | pointerDown
  | pointerMove
  | pointerUp
  | pointerCancel
  | pointerEnter
  | pointerLeave
  | touchStart
  | touchMove
  | touchEnd
  | touchCancel
  | wheel
  | keyDown
  | keyUp
  | beforeInput
  | input
  | change
  | submit
  | compositionStart
  | compositionUpdate
  | compositionEnd
  | copy
  | cut
  | paste
  | focus
  | blur
  | scroll
  | resize
  | dragStart
  | dragOver
  | dragLeave
  | drop
  | dragEnd
  /-- The page is about to be closed or loaded again. After `preventDefault` the browser asks first. -/
  | beforeUnload
  /-- The browser had lost what was on a canvas, as it does when the graphics card starts anew. The canvas is empty now. -/
  | contextRestored
  /-- Something on the page has got the focus. Unlike `focus`, this also reaches everything that it is in. -/
  | focusIn
  /-- Nobody sees the page any more, because it goes away or another one is in front. On a phone nothing else may follow. -/
  | pageHide
  /-- Something was selected in a field. That comes a little later. -/
  | select
deriving Repr, BEq, DecidableEq, Inhabited, Hashable

def EventKind.values : Array EventKind := #[
  .click, .doubleClick, .contextMenu, .mouseDown, .mouseUp, .pointerDown, .pointerMove, .pointerUp,
  .pointerCancel, .pointerEnter, .pointerLeave, .touchStart, .touchMove, .touchEnd, .touchCancel,
  .wheel, .keyDown, .keyUp, .beforeInput, .input, .change, .submit, .compositionStart,
  .compositionUpdate, .compositionEnd, .copy, .cut, .paste, .focus, .blur, .scroll, .resize,
  .dragStart, .dragOver, .dragLeave, .drop, .dragEnd, .beforeUnload, .contextRestored, .focusIn, .pageHide,
  .select
]

instance : Emit EventKind := ⟨fun value out => out.push value.ctorIdx.toUInt8⟩
instance : Parse EventKind := ⟨.oneOf EventKind.values⟩

/-- `command` is the Command key on a Mac and the Windows key elsewhere. -/
structure Modifiers where
  shift : Bool := false
  control : Bool := false
  alt : Bool := false
  command : Bool := false
deriving Repr, BEq, DecidableEq, Inhabited

def writeModifiers (modifiers : Modifiers) (out : ByteArray) : ByteArray :=
  out
    |> emit modifiers.shift
    |> emit modifiers.control
    |> emit modifiers.alt
    |> emit modifiers.command

def readModifiers : Parser Modifiers :=
  return {
    shift := ← parse
    control := ← parse
    alt := ← parse
    command := ← parse
  }

instance : Emit Modifiers := ⟨writeModifiers⟩
instance : Parse Modifiers := ⟨readModifiers⟩

/--
`offsetX` and `offsetY` are measured from the top left of the listening node. `button` is 0 for the
main button, 1 for the middle, 2 for the secondary, and -1 when none changed. `buttons` is the sum
of those held: 1 main, 2 secondary, 4 middle. `clicks` counts quick repeats, and browsers set it
only for `click`, `doubleClick`, and `mouseDown`.
-/
structure Pointer where
  id : Int := 0
  x : Float
  y : Float
  offsetX : Float
  offsetY : Float
  button : Int := 0
  buttons : Nat := 0
  clicks : Nat := 0
  modifiers : Modifiers := {}
deriving Repr, BEq, Inhabited

/-- Whether this press opens the browser's menu. On a Mac, the main button does that, too, along with Control. -/
def Pointer.opensMenu (pointer : Pointer) (isMac : Bool) : Bool :=
  pointer.button == 2 || isMac && pointer.button == 0 && pointer.modifiers.control

def writePointer (pointer : Pointer) (out : ByteArray) : ByteArray :=
  out
    |> emit pointer.id
    |> emit pointer.x
    |> emit pointer.y
    |> emit pointer.offsetX
    |> emit pointer.offsetY
    |> emit pointer.button
    |> emit pointer.buttons
    |> emit pointer.clicks
    |> emit pointer.modifiers

def readPointer : Parser Pointer :=
  return {
    id := ← parse
    x := ← parse
    y := ← parse
    offsetX := ← parse
    offsetY := ← parse
    button := ← parse
    buttons := ← parse
    clicks := ← parse
    modifiers := ← parse
  }

instance : Emit Pointer := ⟨writePointer⟩
instance : Parse Pointer := ⟨readPointer⟩

/-- A finger on the screen. `offsetX` and `offsetY` are as in `Pointer`. -/
structure Finger where
  id : Int
  x : Float
  y : Float
  offsetX : Float
  offsetY : Float
deriving Repr, BEq, Inhabited

def writeFinger (finger : Finger) (out : ByteArray) : ByteArray :=
  out
    |> emit finger.id
    |> emit finger.x
    |> emit finger.y
    |> emit finger.offsetX
    |> emit finger.offsetY

def readFinger : Parser Finger :=
  return { id := ← parse, x := ← parse, y := ← parse, offsetX := ← parse, offsetY := ← parse }

instance : Emit Finger := ⟨writeFinger⟩
instance : Parse Finger := ⟨readFinger⟩

/-- `key` is what the key types or its name, such as `"a"` or `"Enter"`. `code` is its place on the
keyboard, such as `"KeyA"`. -/
structure Key where
  key : String
  code : String
  modifiers : Modifiers := {}
  repeated : Bool := false
  composing : Bool := false
deriving Repr, BEq, Inhabited

def writeKey (key : Key) (out : ByteArray) : ByteArray :=
  out
    |> emit key.key
    |> emit key.code
    |> emit key.modifiers
    |> emit key.repeated
    |> emit key.composing

def readKey : Parser Key :=
  return {
    key := ← parse
    code := ← parse
    modifiers := ← parse
    repeated := ← parse
    composing := ← parse
  }

instance : Emit Key := ⟨writeKey⟩
instance : Parse Key := ⟨readKey⟩

/-- A file that somebody has picked, dropped or pasted, or a folder. -/
structure File where
  id : FileId
  name : String
  size : Nat
  mediaType : String
  /-- `Command.readFolder` asks for what is in it then. -/
  isFolder : Bool := false
deriving Repr, BEq, Inhabited

def writeFile (file : File) (out : ByteArray) : ByteArray :=
  out
    |> emit file.id
    |> emit file.name
    |> emit file.size
    |> emit file.mediaType
    |> emit file.isFolder

def readFile : Parser File :=
  return {
    id := ← parse
    name := ← parse
    size := ← parse
    mediaType := ← parse
    isFolder := ← parse
  }

instance : Emit File := ⟨writeFile⟩
instance : Parse File := ⟨readFile⟩

/--
A form control when it is edited. `intent` is the DOM's `inputType`, such as `"insertText"`, and
`text` is what is being inserted or composed. For `beforeInput` the other fields hold the state
before the edit.
-/
structure Edit where
  intent : String := ""
  text : Option String := none
  value : String := ""
  checked : Bool := false
  selectionStart : Nat := 0
  selectionStop : Nat := 0
  files : Array File := #[]
deriving Repr, BEq, Inhabited

def writeEdit (edit : Edit) (out : ByteArray) : ByteArray :=
  out
    |> emit edit.intent
    |> emit edit.text
    |> emit edit.value
    |> emit edit.checked
    |> emit edit.selectionStart
    |> emit edit.selectionStop
    |> emit edit.files

def readEdit : Parser Edit :=
  return {
    intent := ← parse
    text := ← parse
    value := ← parse
    checked := ← parse
    selectionStart := ← parse
    selectionStop := ← parse
    files := ← parse
  }

instance : Emit Edit := ⟨writeEdit⟩
instance : Parse Edit := ⟨readEdit⟩

/-- A box in the window. -/
structure Box where
  x : Float
  y : Float
  width : Float
  height : Float
deriving Repr, BEq, Inhabited

def writeBox (box : Box) (out : ByteArray) : ByteArray :=
  out
    |> emit box.x
    |> emit box.y
    |> emit box.width
    |> emit box.height

def readBox : Parser Box :=
  return { x := ← parse, y := ← parse, width := ← parse, height := ← parse }

instance : Emit Box := ⟨writeBox⟩
instance : Parse Box := ⟨readBox⟩

/-- How far a node or the window is scrolled, how much of it shows, and how much there is. A keyboard on the screen
covers a part of the window, which does not show then. -/
structure View where
  left : Float
  top : Float
  width : Float
  height : Float
  contentWidth : Float
  contentHeight : Float
deriving Repr, BEq, Inhabited

def writeView (view : View) (out : ByteArray) : ByteArray :=
  out
    |> emit view.left
    |> emit view.top
    |> emit view.width
    |> emit view.height
    |> emit view.contentWidth
    |> emit view.contentHeight

def readView : Parser View :=
  return {
    left := ← parse
    top := ← parse
    width := ← parse
    height := ← parse
    contentWidth := ← parse
    contentHeight := ← parse
  }

instance : Emit View := ⟨writeView⟩
instance : Parse View := ⟨readView⟩

/--
What came with a DOM event:

- `pointer` for the click, mouse, pointer, and drag kinds
- `touch` for the touch kinds, with the fingers that came down on the listening node and are still there
- `wheel` for `wheel`, with the distance to scroll in pixels
- `key` for `keyDown` and `keyUp`
- `edit` for `beforeInput`, `input`, `change`, and the composition kinds
- `transfer` for `paste` and `drop`
- `view` for `scroll` and `resize`
- `none` for the rest
-/
inductive Detail where
  | none
  | pointer (pointer : Pointer)
  | wheel (pointer : Pointer) (deltaX deltaY : Float)
  | key (key : Key)
  | edit (edit : Edit)
  | transfer (pointer : Option Pointer) (text : String) (files : Array File)
  | view (view : View)
  | touch (fingers : Array Finger)
deriving Repr, BEq, Inhabited

def writeDetail : Detail → ByteArray → ByteArray
  | .none, out => out.push 0
  | .pointer pointer, out => out.push 1 |> emit pointer
  | .wheel pointer deltaX deltaY, out => out.push 2 |> emit pointer |> emit deltaX |> emit deltaY
  | .key key, out => out.push 3 |> emit key
  | .edit edit, out => out.push 4 |> emit edit
  | .transfer pointer text files, out => out.push 5 |> emit pointer |> emit text |> emit files
  | .view view, out => out.push 6 |> emit view
  | .touch fingers, out => out.push 7 |> emit fingers

def readDetail : Parser Detail := do
  match ← Parser.byte with
  | 0 => return .none
  | 1 => return .pointer (← parse)
  | 2 => return .wheel (← parse) (← parse) (← parse)
  | 3 => return .key (← parse)
  | 4 => return .edit (← parse)
  | 5 => return .transfer (← parse) (← parse) (← parse)
  | 6 => return .view (← parse)
  | 7 => return .touch (← parse)
  | _ => .fail

instance : Emit Detail := ⟨writeDetail⟩
instance : Parse Detail := ⟨readDetail⟩

/-- `query` keeps its `?` and `fragment` its `#`. Both are empty when absent. -/
structure Location where
  origin : String
  path : String
  query : String := ""
  fragment : String := ""
deriving Repr, BEq, Inhabited

def writeLocation (location : Location) (out : ByteArray) : ByteArray :=
  out
    |> emit location.origin
    |> emit location.path
    |> emit location.query
    |> emit location.fragment

def readLocation : Parser Location :=
  return {
    origin := ← parse
    path := ← parse
    query := ← parse
    fragment := ← parse
  }

instance : Emit Location := ⟨writeLocation⟩
instance : Parse Location := ⟨readLocation⟩

/--
`time` is in milliseconds since 1970 and `utcOffset` is in minutes east of UTC. `view` is that of the window.
`pixelRatio` is the number of screen pixels per CSS pixel. `touch` tells whether people mostly point with a finger,
as on a phone. `note` is what the page before this one left with `Command.reload`, and comes only the first time.
`settings` is what `Command.keep` was last given in this browser, by any page. `hasFocus` tells whether the keys go to this
window, and not to another one.
-/
structure Environment where
  location : Location
  language : String
  platform : String
  time : Float
  utcOffset : Int
  view : View
  pixelRatio : Float
  dark : Bool
  touch : Bool := false
  note : Option ByteArray := none
  settings : Option String := none
  hasFocus : Bool := true
deriving BEq, Inhabited

def writeEnvironment (environment : Environment) (out : ByteArray) : ByteArray :=
  out
    |> emit environment.location
    |> emit environment.language
    |> emit environment.platform
    |> emit environment.time
    |> emit environment.utcOffset
    |> emit environment.view
    |> emit environment.pixelRatio
    |> emit environment.dark
    |> emit environment.touch
    |> emit environment.note
    |> emit environment.settings
    |> emit environment.hasFocus

def readEnvironment : Parser Environment :=
  return {
    location := ← parse
    language := ← parse
    platform := ← parse
    time := ← parse
    utcOffset := ← parse
    view := ← parse
    pixelRatio := ← parse
    dark := ← parse
    touch := ← parse
    note := ← parse
    settings := ← parse
    hasFocus := ← parse
  }

instance : Emit Environment := ⟨writeEnvironment⟩
instance : Parse Environment := ⟨readEnvironment⟩

structure Response where
  status : Nat
  headers : Array (String × String)
  body : ByteArray
deriving BEq, Inhabited

def writeResponse (response : Response) (out : ByteArray) : ByteArray :=
  out
    |> emit response.status
    |> emit response.headers
    |> emit response.body

def readResponse : Parser Response :=
  return { status := ← parse, headers := ← parse, body := ← parse }

instance : Emit Response := ⟨writeResponse⟩
instance : Parse Response := ⟨readResponse⟩

inductive Event where
  /-- Comes straight after `typeproof_start` and again when something in it changes. -/
  | environment (environment : Environment)
  /-- `node` is the one listening and `target` is the innermost node Lean made under the pointer or
  holding focus. -/
  | dom (kind : EventKind) (node target : NodeId) (detail : Detail)
  /-- The user went back or forward. -/
  | moved (location : Location)
  /-- Answers `Command.requestFrame`. `time` is in milliseconds and only differences matter. -/
  | frame (time : Float)
  | timer (timer : TimerId)
  | socketOpened (socket : SocketId)
  | socketMessage (socket : SocketId) (data : ByteArray)
  /-- Also comes when a socket could not be opened. Lean must open a new one to try again. -/
  | socketClosed (socket : SocketId) (code : Nat) (reason : String)
  | responded (request : RequestId) (response : Response)
  /-- No response came. Statuses such as 404 arrive as `responded`. -/
  | requestFailed (request : RequestId) (reason : String)
  /-- Answers `Command.readClipboard`, with `none` if the browser refused. -/
  | clipboard (text : Option String)
  | fileRead (file : FileId) (data : Option ByteArray)
  /-- The picture takes up so many pixels of the image, which can end within the last ones. -/
  | imageReady (image : ImageId) (width height : Float)
  | imageFailed (image : ImageId)
  | nodeMeasured (node : NodeId) (box : Box) (view : View)
  /-- `ascent` and `descent` are the font's, not the text's. -/
  | textMeasured (request : RequestId) (width ascent descent : Float)
  /-- Answers `Command.measureCaret`. -/
  | caretMeasured (request : RequestId) (box : Box)
  /-- Answers `Command.findCaret` with a text node and a position in it. -/
  | caretFound (request : RequestId) (caret : Option (NodeId × Nat))
  /-- Answers `Command.readClock` with the time now and with each time that was asked about, together
  with the offset from UTC then. Both are as in `Environment`. -/
  | clock (now : Float × Int) (times : Array (Float × Int))
  /-- Something that another page had stored. That page is gone, and it is this one's now. -/
  | inherited (name : String) (data : ByteArray)
  /-- The browser's storage has done what `Command.store` or `Command.unstore` asked for, or it could not. -/
  | written (write : WriteId) (succeeded : Bool)
  /-- Answers `Command.readFolder` with the files and folders that are directly in it, and with the names of what the browser cannot
  read there. An empty name stands for the folder itself. -/
  | folderRead (folder : FileId) (inside : Array File) (unread : Array String)
  /-- Answers `Command.remind`, with `none` if there is nothing under that name. -/
  | reminded (note : Option ByteArray)
  /-- The browser has not done what `Command.writeClipboard` asked for. WebKit does it only while it waits for what comes of a click, and
  no longer once a server has answered. -/
  | notCopied
deriving BEq, Inhabited

def writeEvent : Event → ByteArray → ByteArray
  | .environment environment, out => out.push 0 |> emit environment
  | .dom kind node target detail, out =>
    out.push 1 |> emit kind |> emit node |> emit target |> emit detail
  | .moved location, out => out.push 2 |> emit location
  | .frame time, out => out.push 3 |> emit time
  | .timer timer, out => out.push 4 |> emit timer
  | .socketOpened socket, out => out.push 5 |> emit socket
  | .socketMessage socket data, out => out.push 6 |> emit socket |> emit data
  | .socketClosed socket code reason, out =>
    out.push 7 |> emit socket |> emit code |> emit reason
  | .responded request response, out => out.push 8 |> emit request |> emit response
  | .requestFailed request reason, out => out.push 9 |> emit request |> emit reason
  | .clipboard text, out => out.push 10 |> emit text
  | .fileRead file data, out => out.push 11 |> emit file |> emit data
  | .imageReady image width height, out =>
    out.push 12 |> emit image |> emit width |> emit height
  | .imageFailed image, out => out.push 13 |> emit image
  | .nodeMeasured node box view, out => out.push 14 |> emit node |> emit box |> emit view
  | .textMeasured request width ascent descent, out =>
    out.push 15 |> emit request |> emit width |> emit ascent |> emit descent
  | .caretMeasured request box, out => out.push 16 |> emit request |> emit box
  | .caretFound request caret, out => out.push 17 |> emit request |> emit caret
  | .clock now times, out => out.push 18 |> emit now |> emit times
  | .inherited name data, out => out.push 19 |> emit name |> emit data
  | .written write succeeded, out => out.push 20 |> emit write |> emit succeeded
  | .folderRead folder inside unread, out => out.push 21 |> emit folder |> emit inside |> emit unread
  | .reminded note, out => out.push 22 |> emit note
  | .notCopied, out => out.push 23

def readEvent : Parser Event := do
  match ← Parser.byte with
  | 0 => return .environment (← parse)
  | 1 => return .dom (← parse) (← parse) (← parse) (← parse)
  | 2 => return .moved (← parse)
  | 3 => return .frame (← parse)
  | 4 => return .timer (← parse)
  | 5 => return .socketOpened (← parse)
  | 6 => return .socketMessage (← parse) (← parse)
  | 7 => return .socketClosed (← parse) (← parse) (← parse)
  | 8 => return .responded (← parse) (← parse)
  | 9 => return .requestFailed (← parse) (← parse)
  | 10 => return .clipboard (← parse)
  | 11 => return .fileRead (← parse) (← parse)
  | 12 => return .imageReady (← parse) (← parse) (← parse)
  | 13 => return .imageFailed (← parse)
  | 14 => return .nodeMeasured (← parse) (← parse) (← parse)
  | 15 => return .textMeasured (← parse) (← parse) (← parse) (← parse)
  | 16 => return .caretMeasured (← parse) (← parse)
  | 17 => return .caretFound (← parse) (← parse)
  | 18 => return .clock (← parse) (← parse)
  | 19 => return .inherited (← parse) (← parse)
  | 20 => return .written (← parse) (← parse)
  | 21 => return .folderRead (← parse) (← parse) (← parse)
  | 22 => return .reminded (← parse)
  | 23 => return .notCopied
  | _ => .fail

instance : Emit Event := ⟨writeEvent⟩
instance : Parse Event := ⟨readEvent⟩

def Event.decode (bytes : ByteArray) : Option Event :=
  Wire.decode bytes

end Web
