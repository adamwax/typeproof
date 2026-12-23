import Net.Http
import Tests.Browser.Chrome
import Tests.Browser.Page
import Tests.Server.Check

/-!
Builds `Tests/Browser/Page.lean` for the browser and serves it to Chrome. Checks that Lean
calculates there as it does here, that the shim carries out every command, and that it reports every
event.
-/

open Net Net.Http Web
open Lean (Json fromJson?)
open Std.Async
open System (FilePath)
open Tests.Browser.Page (Order)
open Tests.Server (Checks check checkEq checkSoon)

namespace Tests.Browser

instance : Repr Json := ⟨fun json _ => json.compress⟩
instance : Repr ByteArray := ⟨fun bytes _ => repr bytes.data⟩
deriving instance Repr for Web.Response, Environment, Event

def mediaType (file : FilePath) : String :=
  match file.extension with
  | some "html" => "text/html"
  | some "js" => "text/javascript"
  | some "wasm" => "application/wasm"
  | _ => "application/octet-stream"

def messageLimit : Nat := 64 * 1024 * 1024

def handler (folder : FilePath) (opened : Std.CloseableChannel WebSocket.Connection)
    (received : Std.Channel ByteArray) : Http.Handler := fun head => do
  let file (name : String) : Async Action := do
    match (← folder.readDir).find? (·.fileName == name) with
    | some found => return .respond (.ofBytes (mediaType name) (← IO.FS.readBinFile found.path))
    | none => return .respond (.text "missing" .notFound)
  match head.uri.path.toDecodedSegments with
  | #["control"] =>
    let run (connection : WebSocket.Connection) := do
      discard <| opened.send connection
      return fun (message : WebSocket.Message) => do
        if let .binary bytes := message then discard <| received.send bytes
    return .openSocket messageLimit run fun _ => pure ()
  | #["socket"] =>
    let run (connection : WebSocket.Connection) := return fun (message : WebSocket.Message) => do
      if let .binary bytes := message then connection.send bytes
    return .openSocket messageLimit run fun _ => pure ()
  | #["echo"] => return .readBody messageLimit fun body => return .ofBytes "text/x-echo" body
  | #[name] => file name
  | _ => file "index.html"

structure Session where
  chrome : Chrome
  /-- Every load of the page opens a connection. -/
  opened : Std.CloseableChannel WebSocket.Connection
  connection : WebSocket.Connection
  received : Std.Channel ByteArray
  origin : String

namespace Session

def receive (session : Session) : IO ByteArray := do
  let received ← session.received.recv
  for _ in [0:10000] do
    if ← IO.hasFinished received then return received.get
    IO.sleep 1
  discard <| session.chrome.evaluate "0"
  throw <| .userError s!"The page is silent. Its console says {← session.chrome.console.get}."

def next (session : Session) : IO Event := do
  match Event.decode (← session.receive) with
  | some event => return event
  | none => throw <| .userError "The page sent an event that cannot be decoded."

/-- Waits for an event that `wanted` accepts and drops the ones before it. -/
partial def waitFor {α : Type} (session : Session) (wanted : Event → Option α) : IO α := do
  match wanted (← session.next) with
  | some found => return found
  | none => session.waitFor wanted

def order (session : Session) (order : Order) : IO Unit :=
  session.connection.send (Wire.encode order)

/-- Has the page carry out commands. `next` returns the events that follow. -/
def send (session : Session) (commands : Array Command) : IO Unit :=
  session.order (none, commands)

/-- Has the page carry out commands. Returns the events that came before it was done. -/
def run (session : Session) (commands : Array Command := #[]) : IO (Array Event) := do
  let done : TimerId := 1000
  session.send (commands.push (.startTimer done 0))
  let mut events := #[]
  repeat
    let event ← session.next
    if event == .timer done then break
    events := events.push event
  return events

/-- Has the page answer the next event of some kind with these commands. -/
def answer (session : Session) (kind : EventKind) (commands : Array Command) : IO Unit := do
  session.order (some kind, commands)
  discard session.run

/-- Waits until Lean has started on a page that was just opened. -/
def started (session : Session) (chrome : Chrome) : IO (Session × Environment) := do
  let some connection ← IO.wait (← session.opened.recv) | throw <| .userError "The page did not open."
  let tab := { session with chrome, connection }
  discard tab.receive
  return (tab, ← tab.waitFor fun | .environment environment => some environment | _ => none)

/-- Opens the page in another tab. `script` runs before it. -/
def openTab (session : Session) (script : String := "") : IO Session :=
  return (← session.started (← session.chrome.openTab session.origin script)).1

def close (session : Session) : IO Unit := discard <| session.chrome.call "Page.close"

end Session

def checkNext (session : Session) (name : String) (expected : Event → Bool) : Checks Unit := do
  let event ← session.next
  check name (expected event)
  unless expected event do IO.println s!"       actual   {repr event}"

/-- An element at a fixed place in the window. -/
def createAt (node : NodeId) (tag : String) (box : Box) : Array Command :=
  #[.createElement node tag, .insert NodeId.body node none, .setStyle node "position" "fixed",
    .setStyle node "margin" "0", .setStyle node "left" s!"{box.x}px",
    .setStyle node "top" s!"{box.y}px", .setStyle node "width" s!"{box.width}px",
    .setStyle node "height" s!"{box.height}px"]

def checkCalculations (session : Session) : Checks Unit := do
  let lines := (Wire.decode (← session.receive) : Option (Array String)).getD #[]
  let expected ← calculations 0
  check s!"{expected.size} lines of calculations are the same in the browser" (lines == expected)
  let wrong := lines.zip expected |>.filter fun (line, expected) => line != expected
  for (line, expected) in wrong.take 5 do
    IO.println s!"       expected {expected}\n       actual   {line}"

def checkStart (session : Session) : Checks Unit := do
  let chrome := session.chrome
  let environment ← session.waitFor fun
    | .environment environment => some environment
    | _ => none
  checkEq "the page knows its address" environment.location
    { origin := session.origin, path := "/" }
  let now ← IO.ofExcept <| fromJson? (← chrome.evaluate "Date.now()")
  check "the page knows the time" ((now - environment.time).abs < 60000)
  check "the page knows its window"
    (0 < environment.view.width && 0 < environment.view.height && environment.pixelRatio == 1)
  let text := chrome.evaluate "document.querySelector('button').textContent"
  checkEq "Lean fills the page" (← text) "clicked 0 times"
  let corner ← chrome.evaluate "(({ x, y }) => [x, y])(
    document.querySelector('button').getBoundingClientRect())"
  let corner : Array Float ← IO.ofExcept (fromJson? corner)
  for _ in [0:3] do session.chrome.click (corner[0]! + 5) (corner[1]! + 5)
  checkEq "clicks change the page" (← text) "clicked 3 times"

def checkDom (session : Session) : Checks Unit := do
  let html := session.chrome.evaluate "document.getElementById('box').outerHTML"
  discard <| session.run #[
    .createElement 20 "div", .setAttribute 20 "id" "box", .setAttribute 20 "hidden" "",
    .removeAttribute 20 "hidden", .setClass 20 "wide" true, .setClass 20 "tall" true,
    .setClass 20 "wide" false, .setStyle 20 "--gap" "4px", .createText 21 "a < b",
    .createSvgElement 22 "svg", .insert 20 21 none, .insert 20 22 (some 21),
    .insert NodeId.body 20 none]
  checkEq "elements" (← html)
    "<div id=\"box\" class=\"tall\" style=\"--gap: 4px;\"><svg></svg>a &lt; b</div>"
  checkEq "a drawing's namespace"
    (← session.chrome.evaluate "document.querySelector('svg') instanceof SVGSVGElement") true
  discard <| session.run #[.remove 22, .setText 21 "", .setStyle 20 "--gap" "",
    .createElement 22 "input", .insert 20 22 none, .setProperty 22 "value" (.text "π"),
    .setProperty 22 "disabled" (.flag true), .setProperty 22 "tabIndex" (.number 3)]
  checkEq "changes to elements" (← html)
    "<div id=\"box\" class=\"tall\" style=\"\"><input disabled=\"\" tabindex=\"3\"></div>"
  checkEq "a property" (← session.chrome.evaluate "document.querySelector('input').value") "π"
  discard <| session.run #[.remove 20]

def checkPointer (session : Session) : Checks Unit := do
  let chrome := session.chrome
  let place : Box := { x := 100, y := 100, width := 200, height := 50 }
  discard <| session.run <| createAt 30 "div" place ++ #[.setStyle 30 "overflow" "auto",
    .setStyle 30 "scrollbar-width" "none", .createElement 31 "a",
    .setAttribute 31 "href" "#followed", .setAttribute 31 "draggable" "false",
    .setStyle 31 "display" "block", .setStyle 31 "height" "500px", .insert 30 31 none,
    .createElement 32 "div", .setStyle 32 "height" "10px", .insert 30 32 none,
    .listen 30 .pointerDown, .listen 30 .pointerMove, .listen 30 .click,
    .listen NodeId.body .click, .listen 30 .wheel, .listen 30 .scroll]
  let pointer : Pointer := { id := 1, x := 150, y := 120, offsetX := 50, offsetY := 20 }
  session.answer .pointerDown #[.capturePointer 30 1]
  session.chrome.mouse "mousePressed" 150 120 (modifiers := 9)
  session.chrome.mouse "mouseMoved" 10 300
  session.chrome.mouse "mouseReleased" 10 300
  let events ← session.run
  checkEq "a pointer's details" events[0]? <| some <| .dom .pointerDown 30 31 <| .pointer
    { pointer with buttons := 1, modifiers := { alt := true, shift := true } }
  check "a captured pointer is followed outside" <| events.any fun
    | .dom .pointerMove 30 _ (.pointer pointer) => pointer.x == 10 && pointer.offsetX == -90
    | _ => false
  let clicked (events : Array Event) : Array (NodeId × NodeId) := events.filterMap fun
    | .dom .click node target _ => some (node, target)
    | _ => none
  session.answer .click #[.preventDefault, .stopPropagation]
  session.chrome.click 150 120
  checkEq "a click stays with the node that stops it" (clicked (← session.run)) #[(30, 31)]
  checkEq "a click's default is prevented" (← chrome.evaluate "location.hash") ""
  session.chrome.click 150 120
  checkEq "a click passes on" (clicked (← session.run)) #[(30, 31), (3, 31)]
  checkEq "a click's default happens" (← chrome.evaluate "location.hash") "#followed"
  discard <| session.run #[.unlisten 30 .click, .unlisten NodeId.body .click]
  session.chrome.click 150 120
  checkEq "nodes stop listening" (clicked (← session.run)) #[]
  discard <| chrome.call "Input.dispatchMouseEvent" (json% {
    type: "mouseWheel", x: 150, y: 120, deltaX: 0, deltaY: 40 })
  let wheel ← session.waitFor fun
    | .dom .wheel 30 31 (.wheel pointer deltaX deltaY) =>
      some (pointer.offsetX, pointer.offsetY, deltaX, deltaY)
    | _ => none
  checkEq "a wheel's details" wheel (50, 20, 0, 40)
  let view ← session.waitFor fun
    | .dom .scroll 30 30 (.view view) => if view.top == 40 then some view else none
    | _ => none
  checkEq "a scrolled view" view
    { left := 0, top := 40, width := 200, height := 50, contentWidth := 200, contentHeight := 510 }
  let top := chrome.evaluate "document.querySelector('a').parentElement.scrollTop"
  discard <| session.run #[.scrollTo 30 0 10]
  checkEq "scrolling" (← top) (json% 10)
  discard <| session.chrome.evaluate "document.querySelector('a').parentElement.scrollTop = 25"
  discard <| session.run #[.scrollBy 30 0 (-5)]
  checkEq "scrolling on from where it is" (← top) (json% 20)
  discard <| session.run #[.reveal 32]
  checkEq "scrolling to a node" (← top) (json% 460)
  discard <| session.run #[.scrollTo 30 0 0, .setAttribute 32 "tabindex" "0", .focus 32, .revealFocus]
  checkEq "and to what has the focus" (← top) (json% 460)
  discard <| session.run #[.remove 30]

def checkTouch (session : Session) : Checks Unit := do
  let touch (type : String) (points : Json) : IO Unit :=
    discard <| session.chrome.call "Input.dispatchTouchEvent" (json% { type: $type, touchPoints: $points })
  let place : Box := { x := 100, y := 100, width := 200, height := 50 }
  discard <| session.run <| createAt 35 "div" place ++ #[.setStyle 35 "touch-action" "none", .createElement 36 "b",
    .setStyle 36 "display" "block", .setStyle 36 "height" "20px", .insert 35 36 none, .listen 35 .touchStart,
    .listen 35 .touchMove, .listen 35 .touchEnd, .listen 35 .mouseUp]
  let fingers (events : Array Event) : Array (EventKind × NodeId × List (Float × Float × Float × Float)) :=
    events.filterMap fun
      | .dom kind 35 target (.touch fingers) =>
        some (kind, target, (fingers.map fun { x, y, offsetX, offsetY, .. } => (x, y, offsetX, offsetY)).toList)
      | _ => none
  touch "touchStart" (json% [{ x: 110, y: 105, id: 1 }])
  touch "touchStart" (json% [{ x: 110, y: 105, id: 1 }, { x: 250, y: 140, id: 2 }])
  touch "touchStart" (json% [{ x: 110, y: 105, id: 1 }, { x: 250, y: 140, id: 2 }, { x: 5, y: 400, id: 3 }])
  touch "touchMove" (json% [{ x: 90, y: 90, id: 1 }, { x: 250, y: 140, id: 2 }, { x: 5, y: 400, id: 3 }])
  touch "touchEnd" (json% [])
  let events ← session.run
  checkEq "the fingers on a node, wherever they go" ((fingers events).take 3) #[
    (.touchStart, 36, [(110, 105, 10, 5)]), (.touchStart, 35, [(110, 105, 10, 5), (250, 140, 150, 40)]),
    (.touchMove, 36, [(90, 90, -10, -10), (250, 140, 150, 40)])]
  checkEq "until none is left" ((fingers events).back?.map fun (kind, _, fingers) => (kind, fingers)) (some (.touchEnd, []))
  let isReleased (events : Array Event) : Bool := events.any (· matches .dom .mouseUp 35 _ _)
  let tap : IO Bool := do
    touch "touchStart" (json% [{ x: 110, y: 105 }])
    touch "touchEnd" (json% [])
    return isReleased (← session.run)
  check "a tap clicks" (← tap)
  session.answer .touchEnd #[.preventDefault]
  check "unless that is prevented" !(← tap)
  discard <| session.run #[.remove 35]

/-- A made-up event keeps the test away from the user's own clipboard. -/
def transfer (type constructor field : String) : String :=
  s!"(() => \{
    const data = new DataTransfer();
    data.setData('text/plain', 'moved');
    data.items.add(new File(['hello'], 'hello.txt', \{ type: 'text/plain' }));
    const event = new {constructor}('{type}', \{
      {field}: data, cancelable: true, bubbles: true, clientX: 7, clientY: 9 });
    document.querySelector('textarea').dispatchEvent(event);
    return [data.getData('text/plain'), event.defaultPrevented];
  })()"

def checkTyping (session : Session) : Checks Unit := do
  let chrome := session.chrome
  discard <| session.run <| createAt 40 "textarea" { x := 0, y := 0, width := 90, height := 90 } ++
    #[.focus 40, .listen 40 .keyDown, .listen 40 .beforeInput, .listen 40 .input,
      .listen 40 .compositionStart, .listen 40 .compositionUpdate, .listen 40 .compositionEnd]
  let edit : Edit := { intent := "insertText" }
  discard <| chrome.call "Input.dispatchKeyEvent"
    (json% { type: "keyDown", key: "A", code: "KeyA", text: "A", modifiers: 8, autoRepeat: true })
  checkEq "a key and what it types" (← session.run) #[
    .dom .keyDown 40 40 <| .key
      { key := "A", code := "KeyA", modifiers := { shift := true }, repeated := true },
    .dom .beforeInput 40 40 <| .edit { edit with text := some "A" },
    .dom .input 40 40 <| .edit
      { edit with text := some "A", value := "A", selectionStart := 1, selectionStop := 1 }]
  discard <| chrome.call "Input.insertText" (json% { text: "😀b" })
  checkEq "positions count characters" (← session.run)[1]? <| some <| .dom .input 40 40 <| .edit
    { edit with text := some "😀b", value := "A😀b", selectionStart := 3, selectionStop := 3 }
  discard <| session.run #[.select 40 1 2]
  checkEq "selecting" (← chrome.evaluate "(({ selectionStart, selectionEnd }) =>
    [selectionStart, selectionEnd])(document.querySelector('textarea'))") (json% [1, 3])
  discard <| chrome.call "Input.imeSetComposition"
    (json% { text: "に", selectionStart: 1, selectionEnd: 1 })
  discard <| chrome.call "Input.insertText" (json% { text: "日" })
  let composed := (← session.run).filterMap fun
    | .dom .beforeInput .. => none
    | .dom kind _ _ (.edit edit) => some (kind, edit.text.getD "", edit.value)
    | _ => none
  checkEq "composing" composed #[
    (.compositionStart, "😀", "A😀b"), (.compositionUpdate, "に", "A😀b"), (.input, "に", "Aにb"),
    (.compositionUpdate, "日", "Aにb"), (.input, "日", "A日b"), (.compositionEnd, "日", "A日b")]
  -- Chrome tells of the selection above with its next frame only.
  discard <| chrome.evaluate "new Promise(requestAnimationFrame)"
  let plain := EventKind.values.filter (!#[EventKind.resize, .paste, .drop].contains ·)
  discard <| session.run (plain.map (.listen 40 ·))
  for kind in plain do
    let name := ((toString (repr kind)).splitOn ".").getLast!.toLower
    let name := if kind == .doubleClick then "dblclick" else name
    discard <| chrome.evaluate
      s!"document.querySelector('textarea').dispatchEvent(new Event('{name}'))"
  let kinds := (← session.run).filterMap fun
    | .dom kind 40 40 _ => some kind
    | _ => none
  checkEq "every kind of event" kinds plain
  discard <| session.run (plain.map (.unlisten 40 ·))
  discard <| session.run #[.blur 40, .listen NodeId.window .focusIn]
  checkEq "no caret stays in a field that is left" (← chrome.evaluate "getSelection().rangeCount") (json% 0)
  checkEq "the window hears what gets the focus" (← session.run #[.focus 40]) #[.dom .focusIn NodeId.window 40 .none]
  discard <| session.run #[.unlisten NodeId.window .focusIn]

/-- Drops a folder in a place for it. The browser only shows a page what is in one if it comes from the disk. -/
def checkFolder (session : Session) : Checks Unit := IO.FS.withTempDir fun folder => do
  let deep := folder / "deep"
  IO.FS.createDirAll (deep / "figures")
  for number in List.range 150 do IO.FS.writeFile (deep / s!"{number}.tex") (toString number)
  discard <| session.run <| createAt 41 "div" { x := 100, y := 0, width := 90, height := 90 } ++ #[.listen 41 .dragOver, .listen 41 .drop]
  session.answer .dragOver #[.preventDefault]
  discard <| session.chrome.drop #[deep.toString, (deep / "7.tex").toString] 120 20
  let dropped := (← session.run).findSome? fun
    | .dom .drop _ _ (.transfer _ _ files) => some files
    | _ => none
  let some #[top, file] := dropped | check "a folder and a file are dropped" false
  checkEq "dropping a folder" (top.name, top.isFolder, file.name, file.isFolder) ("deep", true, "7.tex", false)
  session.send #[.readFolder top.id]
  let .folderRead _ inside unread ← session.next | check "a folder is read" false
  let (folders, files) := inside.partition (·.isFolder)
  checkEq "reading a folder" (folders.map (·.name), files.size, unread) (#["figures"], 150, #[])
  let some last := files.find? (·.name == "149.tex") | check "a file in a folder has its name" false
  session.send #[.readFile last.id]
  checkEq "and a file in it" (← session.next) (.fileRead last.id (some "149".toUTF8))
  IO.FS.removeDirAll deep
  session.send #[.readFolder top.id]
  checkEq "a folder that is gone" (← session.next) (.folderRead top.id #[] #[""])
  discard <| session.run #[.remove 41]

def checkDragging (session : Session) : Checks Unit := do
  discard <| session.run #[.listen 40 .dragOver]
  checkEq "words from another program are copied" (← session.chrome.drag 20 20) "copy"
  checkEq "what is dragged inside the page is moved" (← session.chrome.drag 20 20 (← session.chrome.lift "textarea") 19) "move"
  discard <| session.run #[.unlisten 40 .dragOver]

def checkFiles (session : Session) : Checks Unit := do
  let chrome := session.chrome
  let file : File := { id := 0, name := "hello.txt", size := 5, mediaType := "text/plain" }
  discard <| session.run #[.listen 40 .copy, .listen 40 .paste, .listen 40 .drop]
  session.answer .copy #[.writeClipboard "copied"]
  checkEq "copying" (← chrome.evaluate (transfer "copy" "ClipboardEvent" "clipboardData"))
    (json% ["copied", true])
  checkEq "a copy event" (← session.run) #[.dom .copy 40 40 .none]
  discard <| chrome.evaluate (transfer "paste" "ClipboardEvent" "clipboardData")
  checkEq "pasting" (← session.run) #[.dom .paste 40 40 (.transfer none "moved" #[file])]
  discard <| chrome.evaluate (transfer "drop" "DragEvent" "dataTransfer")
  checkEq "dropping" (← session.run) #[.dom .drop 40 40 <|
    .transfer (some { x := 7, y := 9, offsetX := 7, offsetY := 9 }) "moved"
      #[{ file with id := 1 }]]
  session.send #[.readFile 0]
  checkEq "reading a file" (← session.next) (.fileRead 0 (some "hello".toUTF8))
  session.send #[.forgetFile 0, .readFile 0]
  checkEq "a forgotten file" (← session.next) (.fileRead 0 none)
  session.send #[.fetch 1 "PUT" "/echo" #[] (.file 1)]
  checkNext session "uploading a file" fun
    | .responded 1 response => response.body == "hello".toUTF8
    | _ => false
  checkDragging session
  checkFolder session
  discard <| session.run #[.blur 40]
  checkEq "leaving a field" (← chrome.evaluate "document.activeElement.tagName") "BODY"
  discard <| session.run #[.remove 40]
  IO.FS.withTempDir fun folder => do
    discard <| chrome.call "Page.setDownloadBehavior"
      (json% { behavior: "allow", downloadPath: $(folder.toString) })
    discard <| session.run #[.download "a.txt" "text/plain" "saved".toUTF8]
    checkSoon "downloading" (return (← IO.FS.readFile (folder / "a.txt")) == "saved")

def checkNetwork (session : Session) : Checks Unit := do
  let bytes := ByteArray.mk <| (Array.range 1000).map (·.toUInt8)
  session.send #[.fetch 2 "POST" "/echo" #[("x-test", "1")] (.bytes bytes)]
  checkNext session "a response" fun
    | .responded 2 { status := 200, headers, body } =>
      body == bytes && headers.contains ("content-type", "text/x-echo")
    | _ => false
  session.send #[.fetch 3 "GET" "/missing" #[] .none]
  checkNext session "a missing page" (· matches .responded 3 { status := 404, .. })
  session.send #[.fetch 4 "GET" "/echo" #[] .none, .abort 4,
    .fetch 5 "GET" "http://127.0.0.1:1/" #[] .none]
  checkNext session "a failed request, and nothing from the one given up"
    (· matches .requestFailed 5 _)
  session.send #[.openSocket 1 "/socket"]
  checkEq "a socket opens" (← session.next) (.socketOpened 1)
  session.send #[.send 1 bytes, .send 1 ByteArray.empty]
  checkEq "a socket's messages" #[← session.next, ← session.next]
    #[.socketMessage 1 bytes, .socketMessage 1 ByteArray.empty]
  session.send #[.closeSocket 1]
  checkEq "a socket closes" (← session.next) (.socketClosed 1 1005 "")
  session.send #[.openSocket 2 "/missing"]
  checkEq "a socket that cannot open" (← session.next) (.socketClosed 2 1006 "")

def checkComingBack (session : Session) : Checks Unit := do
  discard <| session.run #[.listen NodeId.window .focus]
  discard <| session.chrome.evaluate "document.dispatchEvent(new Event('visibilitychange'))"
  checkEq "a tab that comes to the front" (← session.next) (.dom .focus NodeId.window NodeId.window .none)
  discard <| session.run #[.unlisten NodeId.window .focus, .listen NodeId.window .pageHide]
  discard <| session.chrome.evaluate "{
    Object.defineProperty(document, 'hidden', { value: true, configurable: true });
    document.dispatchEvent(new Event('visibilitychange'));
    delete document.hidden;
  }"
  checkEq "and one that nobody sees any more" (← session.next) (.dom .pageHide NodeId.window NodeId.window .none)
  discard <| session.run #[.unlisten NodeId.window .pageHide]

def checkClocks (session : Session) : Checks Unit := do
  session.send #[.startTimer 1 300, .startTimer 2 100, .startTimer 3 200, .stopTimer 3,
    .startTimer 1 200]
  checkEq "timers" #[← session.next, ← session.next] #[.timer 2, .timer 1]
  session.send #[.requestFrame]
  checkNext session "a frame" (· matches .frame _)
  for (zone, date, before, after) in [("America/New_York", "2026-03-08T07:00Z", -300, -240),
      ("America/New_York", "2026-11-01T06:00Z", -240, -300), ("Europe/London", "2026-03-29T01:00Z", 0, 60),
      ("Asia/Kolkata", "2026-06-01T00:00Z", 330, 330)] do
    discard <| session.chrome.call "Emulation.setTimezoneOverride" (json% { timezoneId: $zone })
    let change : Float ← IO.ofExcept (fromJson? (← session.chrome.evaluate s!"Date.parse('{date}')"))
    let now : Float ← IO.ofExcept (fromJson? (← session.chrome.evaluate "Date.now()"))
    session.send #[.readClock #[change - 1, change]]
    checkNext session s!"the clocks in {zone} at {date}" fun
      | .clock (time, _) times => times == #[(change - 1, before), (change, after)] && (now - time).abs < 60000
      | _ => false
  discard <| session.chrome.call "Emulation.setTimezoneOverride" (json% { timezoneId: "" })

/-- A GIF of one black pixel. -/
def gif : ByteArray := "GIF89a".toUTF8 ++ ByteArray.mk #[1, 0, 1, 0, 0x80, 0, 0, 0, 0, 0, 255, 255,
  255, 0x2c, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0x44, 1, 0, 0x3b]

/-- A worker makes images of what is packed. It starts anew after one that cannot be made. -/
def checkUnpacking (session : Session) : Checks Unit := do
  let gray : Pdf.Packed := { (default : Pdf.Packed) with
    dict := ⟨#[("Width", .int 3), ("Height", .int 2), ("BitsPerComponent", .int 8), ("ColorSpace", .name "DeviceGray")]⟩
    data := .mk #[10, 20, 100, 30, 40, 102] }
  let photo := { gray with
    dict := ⟨#[("Width", .int 61), ("Height", .int 43), ("Filter", .name "DCTDecode"), ("ColorSpace", .name "DeviceRGB")]⟩
    data := ← IO.FS.readBinFile "Tests/data/jpeg/color420.jpg" }
  let unpack (id : ImageId) (image : Pdf.Packed) : Command :=
    .unpackImage id (Wire.encode ({ image, grain := { across := 2, down := 2 } } : Unpacking))
  session.send #[unpack 4 gray]
  checkEq "unpacking an image" (← session.next) (.imageReady 4 1.5 1)
  session.send #[unpack 5 { gray with dict := {} }]
  checkEq "unpacking what is no image" (← session.next) (.imageFailed 5)
  session.send #[unpack 6 photo]
  checkEq "unpacking a photo after that" (← session.next) (.imageReady 6 31 22)
  discard <| session.run #[.createElement 51 "canvas", .insert NodeId.body 51 none, .draw 51 #[.resize 30 20,
    .image 4 { x := 0, y := 0, width := 1.5, height := 1 } { x := 0, y := 0, width := 30, height := 20 } false]]
  let pixel (x : Nat) : IO Json := session.chrome.evaluate s!"Array.from(document
    .querySelector('canvas').getContext('2d').getImageData({x}, 10, 1, 1).data)"
  checkEq "one pixel for four, and the last one for less" #[← pixel 2, ← pixel 17, ← pixel 28]
    #[json% [25, 25, 25, 255], json% [25, 25, 25, 255], json% [101, 101, 101, 255]]
  discard <| session.run #[.forgetImage 4, .forgetImage 6, .remove 51]

def checkDrawing (session : Session) : Checks Unit := do
  let red : Color := { red := 255, green := 0, blue := 0 }
  let square : Array Segment := #[.move 0 0, .line 4 0, .line 4 4, .line 0 4, .close]
  let area (x y width height : Float) : Box := { x, y, width, height }
  session.send #[.decodeImage 2 "image/gif" gif]
  checkEq "decoding an image" (← session.next) (.imageReady 2 1 1)
  session.send #[.decodeImage 3 "image/gif" (gif.extract 0 9)]
  checkEq "decoding half an image" (← session.next) (.imageFailed 3)
  discard <| session.run #[
    .createElement 50 "canvas", .insert NodeId.body 50 none, .savePath 1 square,
    .createImage 1 2 1 (ByteArray.mk #[0, 0, 255, 255, 0, 255, 0, 128]),
    .draw 50 #[
      .resize 40 40, .fillColor red, .save, .transform { a := 2, d := 2 },
      .paintPaths (some .nonzero) false #[(1, 0, 0), (1, 10, 0)], .restore,
      .fillRect (area 10 0 2 2), .image 1 (area 0 0 2 1) (area 0 20 20 10) false,
      .image 2 (area 0 0 1 1) (area 30 20 5 5) true, .save, .path square, .clip .evenOdd,
      .fillColor { red with red := 0 }, .fillRect (area 2 2 30 30), .restore,
      .strokeColor { red with blue := 255 }, .lineWidth 4, .lineCap .butt, .lineJoin .miter,
      .miterLimit 10, .lineDash #[4, 4] 0, .path #[.move 0 36, .line 40 36], .stroke,
      .setTransform { e := 30, f := 30 }, .path square, .alpha 0.5, .fill .nonzero,
      .strokeRect (area 100 100 1 1), .blend "source-over", .font "20px monospace",
      .text "x" 100 100, .setTransform {}, .clearRect (area 20 0 2 2)]]
  let pixel (x y : Nat) : IO Json := session.chrome.evaluate s!"Array.from(document
    .querySelector('canvas').getContext('2d').getImageData({x}, {y}, 1, 1).data)"
  checkEq "a saved path, drawn twice as large" (← pixel 7 1) (json% [255, 0, 0, 255])
  checkEq "the same path further right" (← pixel 27 7) (json% [255, 0, 0, 255])
  checkEq "nothing between them" (← pixel 9 5) (json% [0, 0, 0, 0])
  checkEq "a rectangle" (← pixel 11 1) (json% [255, 0, 0, 255])
  checkEq "a cleared corner" (← pixel 21 1) (json% [0, 0, 0, 0])
  checkEq "an image's left pixel" (← pixel 2 25) (json% [0, 0, 255, 255])
  checkEq "an image's right pixel" (← pixel 15 25) (json% [0, 255, 0, 128])
  checkEq "a decoded image" (← pixel 32 22) (json% [0, 0, 0, 255])
  checkEq "inside the clip" (← pixel 3 3) (json% [0, 0, 0, 255])
  checkEq "outside the clip" (← pixel 5 5) (json% [255, 0, 0, 255])
  checkEq "a dash" (← pixel 1 36) (json% [255, 0, 255, 255])
  checkEq "between dashes" (← pixel 6 36) (json% [0, 0, 0, 0])
  checkEq "a moved path, half transparent" (← pixel 32 32) (json% [255, 0, 0, 128])
  let blue : Color := { red := 0, green := 0, blue := 255 }
  let white : Color := { red := 255, green := 255, blue := 255 }
  discard <| session.run #[.draw 50 #[
    .resize 40 40, .fillGradient (.linear 0 0 40 0 #[(0, red), (0.5, red), (0.5, blue), (1, blue)]),
    .fillRect (area 0 0 40 10), .lineWidth 6, .path #[.move 0 15, .line 40 15],
    .strokeGradient (.radial 20 15 0 20 15 10 #[(0, blue), (0.5, blue), (0.5, red), (1, red)]), .stroke,
    .save, .alpha 0.5, .beginLayer 20 10 false, .fillColor red, .fillRect (area 0 0 40 40), .save,
    .blend "destination-in", .beginLayer 20 10 true, .fillColor white, .fillRect (area 0 0 10 10),
    .fillColor blue, .fillRect (area 10 0 5 10), .brightnessToAlpha, .endLayer 0 0, .restore, .endLayer 10 25,
    .restore, .fillRect (area 0 36 4 4), .fillColor red, .strokeColor blue, .lineWidth 2,
    .paintPaths (some .nonzero) true #[(1, 32, 20), (1, 34, 20)]]]
  checkEq "both ends of a gradient" #[← pixel 10 5, ← pixel 30 5] #[json% [255, 0, 0, 255], json% [0, 0, 255, 255]]
  checkEq "a line from the middle of a gradient" #[← pixel 20 15, ← pixel 35 15]
    #[json% [0, 0, 255, 255], json% [255, 0, 0, 255]]
  checkEq "a layer, half transparent, where its mask is white, blue and clear"
    #[← pixel 15 30, ← pixel 22 30, ← pixel 27 30]
    #[json% [255, 0, 0, 128], json% [255, 0, 0, 14], json% [0, 0, 0, 0]]
  checkEq "nothing beside it" (← pixel 31 30) (json% [0, 0, 0, 0])
  checkEq "the canvas as it was before the layer" (← pixel 2 38) (json% [255, 0, 0, 255])
  checkEq "saved paths, each filled and then stroked before the next one" #[← pixel 32 22, ← pixel 36 22, ← pixel 38 22]
    #[json% [0, 0, 255, 255], json% [255, 0, 0, 255], json% [0, 0, 255, 255]]
  discard <| session.run #[.forgetPath 1, .forgetImage 1, .remove 50]

def checkMeasuring (session : Session) : Checks Unit := do
  let box : Box := { x := 100, y := 50, width := 200, height := 40 }
  discard <| session.run <| createAt 60 "div" box ++
    #[.setStyle 60 "font" "16px monospace", .createText 61 "a😀bc", .insert 60 61 none]
  let events ← session.run #[.measureNode 60, .measureText 6 "16px monospace" "xxxx",
    .measureText 7 "16px monospace" "xx", .measureCaret 8 61 3]
  let #[.nodeMeasured 60 measured view, .textMeasured 6 wide ascent _, .textMeasured 7 narrow _ _,
      .caretMeasured 8 caret] := events
    | check s!"four measurements, not {repr events}" false
  checkEq "a node's box" measured box
  checkEq "a node's view" (view.width, view.contentWidth) (200, 200)
  check "a text's size" (wide == 2 * narrow && 0 < narrow && 0 < ascent)
  check "a caret's box" (100 < caret.x && caret.x < 160 && 10 < caret.height)
  checkEq "the caret under a point"
    (← session.run #[.findCaret 9 (caret.x + 1) (caret.y + 5)]) #[.caretFound 9 (some (61, 3))]
  session.send #[.listen 60 .resize, .setStyle 60 "width" "300px"]
  session.waitFor fun
    | .dom .resize 60 60 (.view view) => if view.width == 300 then some () else none
    | _ => none
  discard <| session.run #[.remove 60]

def checkWindow (session : Session) : Checks Unit := do
  let chrome := session.chrome
  let origin := session.origin
  discard <| session.run #[.setTitle "π", .setLocation "/p/2?x=1#y" true,
    .visit "javascript:document.title='unsafe'" false, .listen NodeId.window .resize]
  checkEq "the title" (← chrome.evaluate "document.title") "π"
  checkEq "the address" (← chrome.evaluate "location.href") s!"{origin}/p/2?x=1#y"
  discard <| chrome.evaluate "history.back()"
  checkEq "going back" (← session.next) (.moved { origin, path := "/", fragment := "#followed" })
  let wasDark := (← chrome.evaluate "matchMedia('(prefers-color-scheme: dark)').matches") == json% true
  let theme := if wasDark then "light" else "dark"
  discard <| chrome.call "Emulation.setEmulatedMedia" (json% { features: [{ name: "prefers-color-scheme", value: $theme }] })
  checkNext session "the theme changes" fun
    | .environment environment => environment.dark != wasDark
    | _ => false
  discard <| chrome.call "Emulation.setDeviceMetricsOverride"
    (json% { width: 900, height: 600, deviceScaleFactor: 2, mobile: false })
  checkNext session "the pixel ratio changes" fun
    | .environment environment => environment.pixelRatio == 2 && environment.view.width == 900
    | _ => false
  checkNext session "the window changes size" fun
    | .dom .resize 0 0 (.view view) => view.width == 900 && view.height == 600
    | _ => false
  let shows (offsetTop height scale : Float) : IO Event := do
    discard <| chrome.evaluate s!"\{
      const shown = \{ offsetTop: {offsetTop}, height: {height}, scale: {scale} };
      for (const name in shown) Object.defineProperty(visualViewport, name, \{ value: shown[name], configurable: true });
      visualViewport.dispatchEvent(new Event('resize'));
    }"
    session.next
  let window (top height : Float) : Event :=
    .dom .resize 0 0 (.view { left := 0, top, width := 900, height, contentWidth := 900, contentHeight := 600 })
  checkEq "a keyboard covers a part of it" (← shows 30 350 1) (window 30 350)
  checkEq "and zooming in does not" (← shows 120 300 2) (window 0 600)
  discard <| chrome.evaluate "for (const name of ['offsetTop', 'height', 'scale']) delete visualViewport[name]"
  discard <| chrome.evaluate "{
    let kept;
    const readText = async () => kept;
    const writeText = async (text) => { kept = text; };
    Object.defineProperty(navigator, 'clipboard', { value: { readText, writeText }, configurable: true });
  }"
  session.send #[.writeClipboard "kept", .readClipboard]
  checkEq "the clipboard" (← session.next) (.clipboard (some "kept"))
  for (kind, refusing) in [("a clipboard", "{ writeText: async () => { throw new DOMException('', 'NotAllowedError'); } }"), ("a page without one", "undefined")] do
    discard <| chrome.evaluate s!"\{
      Object.defineProperty(navigator, 'clipboard', \{ value: {refusing}, configurable: true });
      document.execCommand = () => false;
    }"
    session.send #[.writeClipboard "refused"]
    checkEq s!"{kind} that the browser refuses" (← session.next) .notCopied
  discard <| chrome.evaluate "{
    Object.defineProperty(navigator, 'clipboard', { value: undefined });
    document.execCommand = (command) => {
      const clipboardData = new DataTransfer();
      document.dispatchEvent(new ClipboardEvent(command, { clipboardData }));
      window.kept = clipboardData.getData('text/plain');
    };
  }"
  discard <| session.run #[.writeClipboard "kept as well"]
  checkEq "the clipboard over plain HTTP" (← chrome.evaluate "kept") (json% "kept as well")

/-- A page without HTTPS has no clipboard, and can only have the browser copy. That is made up here, too. -/
def checkCopyingWithoutHttps (session : Session) : Checks Unit := do
  discard <| session.chrome.evaluate "{
    Object.defineProperty(navigator, 'clipboard', { value: undefined, configurable: true });
    window.copies = [];
    document.execCommand = (type) => {
      const clipboardData = new DataTransfer();
      const event = new ClipboardEvent(type, { clipboardData, cancelable: true, bubbles: true });
      document.body.dispatchEvent(event);
      copies.push([type, event.defaultPrevented && clipboardData.getData('text/plain')]);
    };
  }"
  discard <| session.run #[.writeClipboard "a link"]
  discard <| session.chrome.evaluate "document.execCommand('copy')"
  discard <| session.chrome.evaluate "delete navigator.clipboard"
  checkEq "the clipboard without HTTPS, and copying after that" (← session.chrome.evaluate "copies")
    (json% [["copy", "a link"], ["copy", false]])

def inheritsNothing (tab : Session) (name : String) : Checks Unit := do
  tab.send #[.inherit, .startTimer 1 300]
  checkEq name (← tab.next) (.timer 1)

def takeOut (tab : Session) (name : String) : Checks Unit := do
  tab.send #[.unstore 1 name]
  checkEq s!"what comes from another page can be taken out: {name}" (← tab.next) (.written 1 true)

def checkStorage (session : Session) : Checks Unit := do
  let databases : IO Json := session.chrome.evaluate "indexedDB.databases().then((all) => all.length)"
  let origin := session.origin
  let limit (room : Json) : IO Unit := do discard <| session.chrome.call "Storage.overrideQuotaForOrigin" room
  limit (json% { origin: $origin, quotaSize: 1000000 })
  let bytes := ByteArray.mk #[0, 255, 1]
  let first ← session.openTab
  checkSoon "every page has a place to store something before it has to" <| return (← databases) == 2
  first.send #[.store 1 "kept" bytes, .store 2 "changed" bytes, .store 3 "changed" .empty, .store 4 "dropped" bytes,
    .unstore 5 "dropped"]
  for write in [1, 2, 3, 4, 5] do checkEq s!"it hears once that is done {write}" (← first.next) (.written write true)
  let second ← session.openTab
  inheritsNothing second "what a page stores is its own"
  discard <| first.chrome.evaluate "location.assign('/missing')"
  checkEq "it goes to another page when that one is left" #[← second.next, ← second.next]
    #[.inherited "changed" .empty, .inherited "kept" bytes]
  let third ← session.openTab
  inheritsNothing third "only one page gets it"
  takeOut second "changed"
  second.close
  checkEq "and is handed on until someone takes it out" (← third.next) (.inherited "kept" bytes)
  let fourth ← session.openTab
  inheritsNothing fourth "nobody else gets it meanwhile"
  discard <| third.run #[.release "kept"]
  checkEq "unless the page lets go of it" (← fourth.next) (.inherited "kept" bytes)
  inheritsNothing third "which does not get it back then"
  takeOut fourth "kept"
  third.close
  fourth.close
  let last ← session.openTab
  inheritsNothing last "then it is gone"
  checkSoon "and nothing stays behind but the places of the pages that are open" <| return (← databases) == 2
  let large := ByteArray.mk (.replicate 5000000 7)
  last.send #[.store 1 "large" large, .reload bytes, .startTimer 1 1000]
  checkEq "without room, the page hears that something is not stored" (← last.next) (.written 1 false)
  checkEq "and does not load itself again" (← last.next) (.timer 1)
  limit (json% { origin: $origin })
  checkEq "the console says why" (← session.chrome.console.swap #[]) #["QuotaExceededError"]
  last.send #[.store 2 "large" large]
  checkEq "with room, it is" (← last.next) (.written 2 true)
  last.send #[.reload bytes]
  let (tab, environment) ← session.started last.chrome
  check "a page that Lean loads again gets a note" (environment.note == some bytes)
  tab.send #[.inherit]
  check "after everything was stored" ((← tab.next) == .inherited "large" large)
  takeOut tab "large"
  discard <| tab.chrome.evaluate "setTimeout(() => location.reload())"
  let (tab, environment) ← session.started tab.chrome
  check "the note comes only once" environment.note.isNone
  tab.close

/-- What the browser remembers for all pages, and what each window has for itself. -/
def checkRemembering (session : Session) : Checks Unit := do
  let [one, two] := [1, 2].map fun byte => ByteArray.mk #[byte, 255] | return
  let expectIn (tab : Session) (name : String) (expected : Option ByteArray) (what : String) : Checks Unit := do
    tab.send #[.remind name]
    checkEq what (← tab.next) (.reminded expected)
  let first ← session.openTab
  expectIn first "ada p1" none "nothing is remembered at first"
  first.send #[.remember "ada p1" one 2 true]
  expectIn first "ada p1" (some one) "a note is remembered"
  let second ← session.openTab
  expectIn second "ada p1" (some one) "also in another window"
  second.send #[.remember "ada p1" two 2 true]
  expectIn first "ada p1" (some one) "each window has its own first"
  discard <| first.chrome.evaluate "setTimeout(() => location.reload())"
  let (first, _) ← session.started first.chrome
  expectIn first "ada p1" (some one) "also when it is loaded again"
  second.send #[.remember "ada p1" two 2 false]
  second.close
  let third ← session.openTab
  expectIn third "ada p1" (some two) "a new one gets the last"
  third.send #[.remember "ada p2" one 2 false, .remember "ben p1" one 2 false]
  expectIn third "ada p1" none "the browser remembers only so many"
  expectIn third "ada p2" (some one) "which are the last ones"
  third.send #[.forget "ada "]
  expectIn third "ada p2" none "it can forget those of one person"
  expectIn third "ben p1" (some one) "and keeps the others"
  first.send #[.forget "ada "]
  expectIn first "ada p1" none "a window forgets its own, too"
  discard <| third.chrome.evaluate "localStorage.setItem('typeproof visits', '{')"
  expectIn third "ben p1" none "what is broken does no harm"
  third.send #[.remember "ada p1" one 2 false]
  expectIn third "ada p1" (some one) "and does not stay"
  discard <| third.chrome.evaluate "localStorage.clear()"
  first.close
  third.close

/-- A page can be gone before its database has what it has stored. -/
def checkClosing (session : Session) : Checks Unit := do
  let [first, second, third, fourth] := [1, 2, 3, 4].map fun byte => ByteArray.mk #[byte, 255] | return
  let store (tab : Session) (write : WriteId) (data : ByteArray) (succeeds : Bool := true) : Checks Unit := do
    tab.send #[.store write "kept" data]
    checkEq s!"something is stored: {data}" (← tab.next) (.written write succeeds)
  let next (name : String) (data : ByteArray) : Checks Session := do
    let tab ← session.openTab
    tab.send #[.inherit]
    checkEq name (← tab.next) (.inherited "kept" data)
    return tab
  let tab ← session.openTab (script := "IDBFactory.prototype.open = () => ({});")
  discard <| tab.run #[.store 1 "kept" .empty, .store 2 "kept" first]
  tab.close
  let tab ← next "the next page gets it if there was no database yet" first
  store tab 1 second
  discard <| tab.chrome.evaluate "IDBTransaction.prototype.commit = function () { this.abort(); }; 0"
  store tab 2 third (succeeds := false)
  let notes ← session.chrome.evaluate "JSON.stringify(localStorage)"
  tab.close
  let tab ← next "and if the database only has something older" third
  store tab 1 fourth
  let bringBack := session.chrome.evaluate s!"Object.assign(localStorage, JSON.parse({notes.compress})); 0"
  discard bringBack
  tab.close
  let tab ← next "but not if the database has something newer" fourth
  discard bringBack
  takeOut tab "kept"
  discard bringBack
  tab.close
  let last ← session.openTab
  inheritsNothing last "or if it was taken out"
  checkSoon "then nothing stays behind" <| return (← session.chrome.evaluate "localStorage.length") == 0
  last.close
  session.chrome.console.set #[]

/-- Comes last, since it leaves the page. -/
def checkErrors (session : Session) : Checks Unit := do
  let chrome := session.chrome
  let console : IO (Array String) := do
    discard <| chrome.evaluate "0"
    chrome.console.get
  checkEq "nothing on the console so far" (← console) #[]
  session.connection.send (ByteArray.mk #[9])
  checkEq "the page goes on after an error" (← session.run #[.log "logged"]) #[]
  checkEq "the console" (← console)
    #["uncaught exception: The order cannot be decoded.", "logged"]
  let answerDialog (accept : Bool) : IO Bool := do
    discard <| chrome.call "Page.handleJavaScriptDialog" (json% { accept: $accept })
    return true
  discard <| session.run #[.listen NodeId.window .beforeUnload]
  session.answer .beforeUnload #[.preventDefault]
  discard <| chrome.evaluate "setTimeout(() => location.reload())"
  checkSoon "Lean can have the browser ask before the page is left" (answerDialog false)
  checkEq "and then it stays" (← session.run) #[.dom .beforeUnload NodeId.window NodeId.document .none]
  chrome.console.set #[]
  let click := chrome.evaluate "(() => {
    const button = document.querySelector('button');
    button.click();
    return button.textContent;
  })()"
  let before ← click
  session.send #[.startTimer Page.crash 0]
  checkSoon "the page says that Lean has crashed" (answerDialog false)
  checkEq "after that nothing goes to Lean" (← click) before
  check "the crash is on the console" ((← console).any (·.startsWith "RangeError"))
  chrome.reload
  let some connection ← IO.wait (← session.opened.recv) | return ← check "loading again" false
  let session := { session with connection }
  session.send #[.startTimer Page.crash 0]
  checkSoon "the page offers to load again" (answerDialog true)
  let some connection ← IO.wait (← session.opened.recv) | return ← check "loading again" false
  let session := { session with connection }
  checkEq "Lean starts again" (← click) "clicked 1 times"
  session.send #[.visit "/missing" false]
  checkSoon "leaving for another page" <|
    return (← chrome.evaluate "document.body.textContent") == "missing"

def checkAll (session : Session) : Checks Unit := do
  for part in #[checkCalculations, checkStart, checkDom, checkPointer, checkTouch, checkTyping, checkFiles,
      checkCopyingWithoutHttps, checkNetwork, checkComingBack, checkClocks, checkDrawing, checkUnpacking, checkMeasuring, checkWindow,
      checkStorage, checkRemembering, checkClosing, checkErrors] do
    part session

def test : IO UInt8 := do
  let folder : FilePath := ".lake" / "build" / "test-browser"
  let build ← IO.Process.spawn {
    cmd := "lake", args := #["exe", "build-web", "Tests.Browser.Page", folder.toString] }
  if (← build.wait) != 0 then return 1
  let opened ← Std.CloseableChannel.new
  let received ← Std.Channel.new
  let server ← Http.listen (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  discard <| (Http.serve server (handler folder opened received) (← IO.mkRef false)).toIO
  Chrome.giveUpAfter 180
  let origin := s!"http://127.0.0.1:{(← server.getSockName).port}"
  let failed ← Chrome.visiting s!"{origin}/" fun chrome => do
    let some connection ← IO.wait (← opened.recv) | return 1
    let ready ← chrome.evaluate "performance.getEntriesByName('typeproof-ready')[0].startTime"
    IO.println s!"The page was ready after {ready.compress} ms."
    let (_, failed) ← (checkAll { chrome, opened, connection, received, origin }).run 0
    return failed
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1

end Tests.Browser

/-- Exits at once instead of waiting for the timer. -/
def main : IO Unit := do
  let status ← try Tests.Browser.test catch error => IO.eprintln error; pure 1
  IO.Process.exit status
