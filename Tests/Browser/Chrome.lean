import Lean.Data.Json

/-!
Runs Chrome without a window, in a profile that is deleted afterwards, and controls it through the
DevTools protocol.
-/

namespace Tests.Browser

open Lean System

/-- A page in Chrome. -/
structure Chrome where
  private mk ::
  private input : IO.FS.Handle
  private output : IO.FS.Handle
  private calls : IO.Ref Nat
  /-- The page that calls are for, or `none` for Chrome itself. -/
  private session : Option String
  /-- Whom the page is open for. Someone's pages share what the browser stores. -/
  private person : Option String
  /-- What all pages wrote to their consoles or asked in a dialog, and the errors nothing caught. -/
  console : IO.Ref (Array String)

namespace Chrome

/-- Messages in both directions end with a zero byte. -/
private def receive (chrome : Chrome) : IO Json := do
  let mut bytes := ByteArray.empty
  repeat
    let next ← chrome.output.read 1
    if next.isEmpty then throw <| .userError "Chrome closed the connection."
    if next[0]! = 0 then break
    bytes := bytes ++ next
  IO.ofExcept <| Json.parse (String.fromUTF8! bytes)

private def note (chrome : Chrome) (message : Json) : IO Unit := do
  let details := message.getObjValD "params"
  let text (value : Json) : String :=
    match value.getObjVal? "value", value.getObjVal? "description" with
    | .ok (.str text), _ | _, .ok (.str text) => text
    | _, _ => value.compress
  match message.getObjValD "method" with
  | "Runtime.consoleAPICalled" =>
    let values := (details.getObjValD "args").getArr?.toOption.getD #[]
    chrome.console.modify (·.push (" ".intercalate (values.map text).toList))
  | "Runtime.exceptionThrown" =>
    let thrown := (details.getObjValD "exceptionDetails").getObjValD "exception"
    chrome.console.modify (·.push (text thrown))
  | "Page.javascriptDialogOpening" =>
    let question := (details.getObjValAs? String "message").toOption.getD ""
    chrome.console.modify (·.push question)
  | _ => pure ()

def call (chrome : Chrome) (method : String) (parameters : Json := json% {}) : IO Json := do
  let id ← chrome.calls.modifyGet fun count => (count + 1, count + 1)
  let message := json% { id: $id, method: $method, params: $parameters }
  let message := match chrome.session with
    | some session => message.setObjVal! "sessionId" session
    | none => message
  chrome.input.putStr (message.compress.push '\x00')
  chrome.input.flush
  repeat
    let answer ← chrome.receive
    if answer.getObjValD "id" == toJson id then
      if let .ok error := answer.getObjVal? "error" then
        throw <| .userError s!"{method}: {error.compress}"
      return answer.getObjValD "result"
    chrome.note answer
  return .null

/-- Loads the page again, and waits for the new one. What is evaluated in a page while it goes ends with an error. -/
def reload (chrome : Chrome) : IO Unit := do
  discard <| chrome.call "Page.reload"
  repeat
    let message ← chrome.receive
    chrome.note message
    if message.getObjValD "method" == "Page.frameNavigated" && message.getObjValD "sessionId" == toJson chrome.session then
      break

def mouse (chrome : Chrome) (type : String) (x y : Float) (modifiers : Nat := 0) (clicks : Nat := 1) : IO Unit :=
  discard <| chrome.call "Input.dispatchMouseEvent" (json% {
    type: $type, x: $x, y: $y, modifiers: $modifiers, button: "left", clickCount: $clicks })

/-- Clicks a point that many times in a row. -/
def click (chrome : Chrome) (x y : Float) (times : Nat := 1) : IO Unit := do
  for click in [1:times + 1] do
    chrome.mouse "mousePressed" x y (clicks := click)
    chrome.mouse "mouseReleased" x y (clicks := click)

/-- The value of a JavaScript expression in the page. -/
def evaluate (chrome : Chrome) (expression : String) : IO Json := do
  let answer ← chrome.call "Runtime.evaluate"
    (json% { expression: $expression, awaitPromise: true, returnByValue: true })
  if let .ok details := answer.getObjVal? "exceptionDetails" then
    throw <| .userError s!"{expression}: {details.compress}"
  return (answer.getObjValD "result").getObjValD "value"

/--
Drops files from this computer on a point of the page as fast as one can: the movement that reaches it is the last. Chrome then asks with
`dragenter` alone whether the page takes them, and opens them itself if not. DevTools sends a `dragover` before every `drop`, which gets
the same answer here. Returns whether the page takes them.
-/
def drop (chrome : Chrome) (paths : Array String) (x y : Float) : IO Bool := do
  discard <| chrome.evaluate "{
    window.dragging = new AbortController();
    const { signal } = dragging;
    addEventListener('dragenter', (event) => { dragging.isTaken = event.defaultPrevented; }, { signal });
    addEventListener('dragover', (event) => {
      event.stopImmediatePropagation();
      if (dragging.isTaken) event.preventDefault();
    }, { capture: true, signal });
  }"
  for (step, x, y) in [("dragEnter", 1, 1), ("dragOver", x, y), ("drop", x, y)] do
    discard <| chrome.call "Input.dispatchDragEvent" (json% {
      type: $step, x: $x, y: $y, data: { items: [], files: $paths, dragOperationsMask: 1 } })
  return (← chrome.evaluate "dragging.abort(), dragging.isTaken") == true

/-- Drags something to a point of the page, and returns what the page wants to do with it. `type` says what it is, and `operations` what it
allows: the sum of 1 to be copied, 2 to be linked, and 16 to be moved. -/
def drag (chrome : Chrome) (x y : Float) (type : String := "text/plain") (operations : Nat := 17) : IO String := do
  discard <| chrome.evaluate "addEventListener('dragover', (event) => {
    window.over = event.dataTransfer;
  }, { capture: true, once: true }), 0"
  for step in ["dragEnter", "dragOver"] do
    discard <| chrome.call "Input.dispatchDragEvent" (json% {
      type: $step, x: $x, y: $y, data: { items: [{ mimeType: $type, data: "words" }], dragOperationsMask: $operations } })
  let effect := (← chrome.evaluate "over.dropEffect").getStr?.toOption.getD ""
  discard <| chrome.call "Input.dispatchDragEvent" (json% {
    type: "dragCancel", x: $x, y: $y, data: { items: [], dragOperationsMask: $operations } })
  return effect

/-- Begins to drag the first element that a selector finds, and returns the type of what the page adds to that. -/
def lift (chrome : Chrome) (selector : String) : IO String := do
  let type ← chrome.evaluate s!"(() => \{
    const dataTransfer = new DataTransfer();
    document.querySelector('{selector}').dispatchEvent(new DragEvent('dragstart', \{ dataTransfer, bubbles: true }));
    return dataTransfer.types[0];
  })()"
  return type.getStr?.toOption.getD ""

def findProgram : IO String := do
  if let some path ← IO.getEnv "CHROME" then return path
  let onMac := "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
  return if ← FilePath.pathExists onMac then onMac else "google-chrome-stable"

/-- Opens `url` in a new tab for the same person, and waits until its scripts have run. `script` runs before them. -/
def openTab (chrome : Chrome) (url : String) (script : String := "") : IO Chrome := do
  let browser := { chrome with session := none }
  let created ← browser.call "Target.createTarget"
    (json% { url: "about:blank", browserContextId: $(chrome.person) })
  let target := created.getObjValD "targetId"
  let attached ← browser.call "Target.attachToTarget" (json% { targetId: $target, flatten: true })
  let page := { chrome with session := (attached.getObjValAs? String "sessionId").toOption }
  discard <| page.call "Runtime.enable"
  discard <| page.call "Page.enable"
  discard <| page.call "Emulation.setFocusEmulationEnabled" (json% { enabled: true })
  discard <| page.call "Page.addScriptToEvaluateOnNewDocument" (json% { source: $script })
  discard <| page.call "Page.navigate" (json% { url: $url })
  discard <| page.evaluate "new Promise((go) => document.readyState === 'complete' ? go() : addEventListener('load', go))"
  return page

/-- Opens `url` for someone new, who shares nothing with the other pages. -/
def visit (chrome : Chrome) (url : String) : IO Chrome := do
  let context ← { chrome with session := none }.call "Target.createBrowserContext"
  let person := (context.getObjValAs? String "browserContextId").toOption
  { chrome with person }.openTab url

/-- Opens `url` in a fresh Chrome. -/
def visiting {α : Type} (url : String) (use : Chrome → IO α) : IO α :=
  IO.FS.withTempDir fun profile => do
    let child ← IO.Process.spawn {
      cmd := "/bin/sh"
      args := #["-c", "exec \"$0\" \"$@\" 3<&0 4>&1 >/dev/null 2>&1", ← findProgram, "--headless",
        "--remote-debugging-pipe", s!"--user-data-dir={profile}", "--no-first-run",
        "--no-default-browser-check", "--disable-extensions", "--use-mock-keychain",
        "--window-size=1600,1000", "about:blank"]
      stdin := .piped
      stdout := .piped }
    let browser : Chrome := {
      input := child.stdin
      output := child.stdout
      calls := ← IO.mkRef 0
      session := none
      person := none
      console := ← IO.mkRef #[] }
    try use (← browser.visit url)
    finally
      try discard <| browser.call "Browser.close"
      catch _ => child.kill
      discard child.wait

/-- Ends the test while another thread may be waiting for a page. The usual way to exit would wait for that thread, and a page
that hangs never answers. -/
def abandon (reason : String) : IO Unit := do
  IO.eprintln reason
  (← IO.getStdout).flush
  IO.Process.forceExit 1

/-- Abandons the test if it takes longer than that. -/
def giveUpAfter (seconds : Nat) (leave : IO Unit := pure ()) : IO Unit :=
  discard <| IO.asTask (α := Unit) (prio := .dedicated) do
    IO.sleep (1000 * seconds).toUInt32
    leave
    abandon s!"The browser did not finish in {seconds} seconds."

end Chrome

end Tests.Browser
