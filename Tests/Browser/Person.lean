import Tests.Browser.Chrome

/-! What a person does with Typeproof in a browser. -/

open Lean (Json)

namespace Tests.Browser

structure Person where
  name : String
  chrome : Chrome

/-- The modifier for shortcuts, as DevTools counts it: Command on a Mac, and Control elsewhere. -/
def mainModifier : Nat := if System.Platform.isOSX then 4 else 2

def shift : Nat := 8

namespace Person

/-- Calls a JavaScript function in the page. -/
def apply (person : Person) (function : String) (arguments : Array Json := #[]) : IO Json :=
  person.chrome.evaluate s!"({function})(...{(Json.arr arguments).compress})"

/-- Whether the page says something. It has no body for a moment while it loads. -/
def reads (person : Person) (words : String) : IO Bool :=
  return (← person.apply "(words) => document.body?.innerText.includes(words)" #[words]) == true

/-- Waits until what was about to move on the page has done so. -/
def rest (person : Person) : IO Unit :=
  discard <| person.apply "() => new Promise((done) => requestAnimationFrame(() => requestAnimationFrame(done)))"

/-- The point on the page that a JavaScript function returns, as soon as it returns one. -/
def whenThere (person : Person) (what function : String) (arguments : Array Json) : IO (Float × Float) := do
  person.rest
  for _ in [0:400] do
    if let .arr #[.num x, .num y] ← person.apply function arguments then return (x.toFloat, y.toFloat)
    IO.sleep 25
  let shown ← person.apply "() => document.body.innerText"
  throw <| .userError s!"{person.name} cannot find {what}. The page says {shown.compress}."

def clickWhenThere (person : Person) (what function : String) (arguments : Array Json) : IO Unit := do
  let (x, y) ← person.whenThere what function arguments
  person.chrome.click x y

/-- Presses a button, follows a link, or goes to a field, by the start of its name. What another thing covers does not count. -/
def press (person : Person) (name : String) : IO Unit :=
  person.clickWhenThere s!"“{name}”" "(name) => {
    const nameOf = (e) => (e.ariaLabel ?? e.labels?.[0]?.textContent ?? e.textContent).trim();
    for (const e of document.querySelectorAll('button, a, input')) {
      const box = e.getClientRects()[0] ?? new DOMRect();
      const [x, y] = [box.x + box.width / 2, box.y + box.height / 2];
      if (nameOf(e).startsWith(name) && !e.disabled && e.contains(document.elementFromPoint(x, y)))
        return [x, y];
    }
  }" #[name]

/-- Chooses a file on this computer in the first field that takes one. -/
def upload (person : Person) (file : System.FilePath) : IO Unit := do
  let path := (← IO.FS.realPath file).toString
  let found ← person.chrome.call "Runtime.evaluate"
    (json% { expression: "document.querySelector('input[type=file]')" })
  let field := (found.getObjValD "result").getObjValD "objectId"
  discard <| person.chrome.call "DOM.setFileInputFiles" (json% { files: [$path], objectId: $field })

/-- Finds the end of a line of the source, counted from one. The source is scrolled there if it is elsewhere. The point is not at the
edge, because the scroll bar of a Mac lies over the text there. -/
private def endOfLine : String := "(line) => {
  const row = document.querySelectorAll('.rows .row')[line - 1];
  row?.scrollIntoView({ block: 'nearest' });
  const box = row?.getBoundingClientRect();
  const point = box && [box.right - 20, box.y + box.height / 2];
  return point && document.elementFromPoint(...point)?.closest('.paper') && point;
}"

/-- Puts the caret at the end of a line of the source. -/
def goTo (person : Person) (line : Nat) : IO Unit :=
  person.clickWhenThere s!"line {line}" endOfLine #[line]

/-- Drops a file from this computer on a line of the source. -/
def drop (person : Person) (file : System.FilePath) (line : Nat) : IO Unit := do
  let path := (← IO.FS.realPath file).toString
  let (x, y) ← person.whenThere s!"line {line}" endOfLine #[line]
  discard <| person.chrome.drop #[path] x y

/-- Presses a key by its name, such as `Enter` or `z`. A letter types nothing this way. -/
def key (person : Person) (name : String) (modifiers : Nat := 0) : IO Unit := do
  let code := match name with
    | "Enter" => 13
    | "Backspace" => 8
    | _ => 0
  let text := if name == "Enter" && modifiers == 0 then "\r" else ""
  discard <| person.chrome.call "Input.dispatchKeyEvent" (json% {
    type: "keyDown", key: $name, code: $name, windowsVirtualKeyCode: $code, text: $text, modifiers: $modifiers })
  discard <| person.chrome.call "Input.dispatchKeyEvent" (json% {
    type: "keyUp", key: $name, code: $name, modifiers: $modifiers })

def typeLetter (person : Person) (letter : Char) : IO Unit := do
  if letter == '\n' then return ← person.key "Enter"
  let letter := letter.toString
  discard <| person.chrome.call "Input.dispatchKeyEvent" (json% { type: "keyDown", key: $letter, text: $letter })
  discard <| person.chrome.call "Input.dispatchKeyEvent" (json% { type: "keyUp", key: $letter })

def type (person : Person) (text : String) : IO Unit :=
  text.toList.forM person.typeLetter

/-- The text in the editor, as far as it is on the page. -/
def source (person : Person) : IO String := do
  let text ← person.apply
    "() => [...document.querySelectorAll('.rows .row')].map((row) => row.textContent).join('\\n')"
  return text.getStr?.toOption.getD ""

/-- Makes an account in a page that Typeproof has just been opened in. Someone with a link is asked for one at once. -/
def signUp (chrome : Chrome) (name : String) (isInvited : Bool := false) : IO Person := do
  let person : Person := { name, chrome }
  unless isInvited do person.press "Create an account"
  person.press "Name"
  person.type name
  person.press "Password"
  person.type s!"the password of {name}"
  person.press "Create account"
  return person

end Person

end Tests.Browser
