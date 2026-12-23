import Store.DocumentFile
import Tests.Browser.BadLine
import Tests.Browser.Person
import Tests.Browser.Start
import Tests.Server.Check

/-!
What becomes of Typeproof when it stays open for a long time:

    lake exe long-run [minutes]

Three people write in one file as fast as their browsers let them. They type, delete, undo, move around, and
compile, while a fourth page is left alone. One of them writes German and has some words corrected. The dictionary for
that is downloaded, unless it is there. Their connections are slow, and they break or go silent now and then.
In the first half the server is killed three times. In the end every page must have the text that is on the disk, in the
source and in the PDF, and nothing that anyone wrote may be missing. Until then the memory of the server and of each
page is printed, for which the server is left alone in the second half.
-/

open Lean (Json)
open System (FilePath)
open Tests.Browser (BadLine Chrome Typeproof Person mainModifier shift start)
open Tests.Server (Checks check checkEq)

namespace Tests.LongRun

/-! ### The paper -/

/-- How many lines each person has at the top of the file. Nobody else writes in them. -/
def linesEach : Nat := 3

/-- What keeps the others away from those. As the paper is said to be in German, most of what they write is misspelled. -/
def wall : List String :=
  "% !TeX spellcheck = de_DE" :: "\\documentclass{article}" :: "\\begin{document}" :: List.replicate 28 "% Nobody writes here."

/-- The part that is for everyone starts out as long as this. -/
def shared : Nat := 24

/-- What comes after that part. The numbers fill a few pages. -/
def ending : String := "\n".intercalate (List.replicate 12 "% Nobody writes here." ++ ["\\newcount\\n",
  "\\loop\\ifnum\\n<600 \\advance\\n 1 This is sentence \\number\\n. \\repeat", "\\end{document}"])

def ownLine (name : String) (line : Nat) (text : String) : String := s!"% {name} {line}: {text}"

def firstDraft (names : List String) : String :=
  let own := (List.range linesEach).flatMap fun line => names.map (ownLine · line "")
  let paper := (List.range shared).map fun line => s!"This is line {line} of what everyone writes together."
  "\n".intercalate (own ++ wall ++ paper ++ [ending])

/-! ### What people do -/

/-- Someone who writes all the time. -/
structure Writer where
  person : Person
  number : Nat
  /-- What this person's own lines must say in the end. -/
  own : IO.Ref (Array String)
  /-- What is left to do of what the person has in mind. -/
  plan : IO.Ref (List (IO Unit))
  /-- Until when the person waits, in milliseconds. -/
  pause : IO.Ref Nat
  isGerman : Bool := false

def newWord : IO String := do
  let letters ← (List.range (← IO.rand 2 8)).mapM fun _ => return Char.ofNat (97 + (← IO.rand 0 25))
  return String.ofList letters

/-- Some of these are misspelled, and others are so long that no dictionary has them as a whole. -/
def german : Array String := #["Abschäzung", "Algoritmus", "Differenzialgleichungssystem", "Eigenwertgleichung", "endlich",
  "Erhaltungssatz", "Grenzwehrt", "größtmöglich", "Hauptidealring", "Idealklassengruppe", "Körpererweiterung", "nähmlich",
  "Rythmus", "Standart", "Symmetriegruppe", "unendlichdimensional", "vieleicht", "vorraus", "Wiederspruch",
  "Zusammenhangskomponente"]

namespace Writer

def type (writer : Writer) (text : String) : List (IO Unit) :=
  text.toList.map writer.person.typeLetter

def key (writer : Writer) (name : String) (modifiers : Nat := 0) (times : Nat := 1) : List (IO Unit) :=
  List.replicate times (writer.person.key name modifiers)

def undo (writer : Writer) (times : Nat) : List (IO Unit) := writer.key "z" mainModifier times

def redo (writer : Writer) (times : Nat) : List (IO Unit) := writer.key "z" (mainModifier + shift) times

/-- Changes one of the person's own lines, and notes what it must say afterwards. -/
def inOwnLine (writer : Writer) (people : Nat) : IO (List (IO Unit)) := do
  let line ← IO.rand 0 (linesEach - 1)
  let before := (← writer.own.get)[line]!
  let word ← newWord
  let typed := writer.type word
  let (steps, after) ← match ← IO.rand 0 6 with
    | 0 => pure (typed ++ writer.undo 1, before)
    | 1 => pure (typed ++ writer.undo 1 ++ writer.redo 1, before ++ word)
    | 2 => pure (typed ++ writer.undo 40 ++ writer.redo 40, before ++ word)
    | 3 =>
      let back ← IO.rand 0 before.length
      pure (writer.key "ArrowLeft" (times := back) ++ typed,
        (before.dropEnd back).copy ++ word ++ (before.takeEnd back).copy)
    | _ => pure (typed, before ++ word)
  let (steps, after) := if after.length ≤ 20 then (steps, after)
    else (steps ++ writer.key "End" ++ writer.key "Backspace" (times := 15), (after.dropEnd 15).copy)
  writer.own.modify (·.set! line after)
  let top := if System.Platform.isOSX then writer.key "ArrowUp" mainModifier else writer.key "Home" mainModifier
  return top ++ writer.key "ArrowDown" (times := line * people + writer.number) ++ writer.key "End" ++ steps

/-- What the person writes where everyone does. -/
def word (writer : Writer) : IO String := do
  if writer.isGerman then return german[← IO.rand 0 (german.size - 1)]! else newWord

/-- Goes on to the next misspelled word, and takes the best suggestion for it or leaves it as it is. The server needs a
moment to find some. -/
def correct (writer : Writer) : IO (List (IO Unit)) := do
  let wait : IO Unit := do writer.pause.set ((← IO.monoMsNow) + 500)
  return writer.key "F7" ++ [wait] ++ (if (← IO.rand 0 3) == 0 then [] else writer.key "Enter") ++ writer.key "Escape"

/-- How many rows the file has on this page. -/
def rows (writer : Writer) : IO Nat := do
  let rows ← writer.person.apply "() => {
    const paper = document.querySelector('.paper');
    const below = Math.floor(paper.parentElement.clientHeight * 0.6);
    return Math.round((parseFloat(paper.style.height) - below) / 22);
  }"
  return rows.getNat?.toOption.getD 0

/-- Puts the caret somewhere from row `first` to row `last`, which are for everyone, and now and then beside the
caret of someone else there. It looks where the caret went, since the text can move under the pointer. -/
def goAmong (writer : Writer) (first last : Nat) : IO Unit := do
  let joins := (← IO.rand 0 3) == 0
  let mut isThere := false
  while !isThere do
    writer.person.clickWhenThere "the text that is for everyone" "(row, x, first, last, joins) => {
      const paper = document.querySelector('.paper');
      const view = paper.parentElement;
      if (joins)
        for (const { style } of paper.querySelectorAll('.peer')) {
          const other = parseFloat(style.top) / 22;
          if (first <= other && other <= last) [row, x] = [other, parseFloat(style.left)];
        }
      const top = 22 * row;
      if (top < view.scrollTop || top + 22 > view.scrollTop + view.clientHeight)
        view.scrollTop = top - view.clientHeight / 2;
      const box = paper.getBoundingClientRect();
      const point = [box.x + 60 + 8.4 * x, box.y + top + 11];
      return paper.contains(document.elementFromPoint(...point)) ? point : undefined;
    }" #[← IO.rand first last, ← IO.rand 0 40, first, last, joins]
    isThere := (← writer.person.apply
      "() => document.querySelector('.row.current')?.textContent.startsWith('%')") == false

def paste (writer : Writer) (text : String) : IO Unit :=
  discard <| writer.person.apply "(text) => {
    const clipboardData = new DataTransfer();
    clipboardData.setData('text/plain', text);
    const paste = new ClipboardEvent('paste', { clipboardData, bubbles: true, cancelable: true });
    document.querySelector('textarea[aria-label=Source]').dispatchEvent(paste);
  }" #[text]

/-- Writes and deletes where everyone does. -/
def inSharedPart (writer : Writer) (people : Nat) : IO (List (IO Unit)) := do
  let start := linesEach * people + wall.length
  let rows := (← writer.rows) - start - 15
  let first := start + 6
  let last := first + (rows - 12)
  /- The new line keeps what is taken back further down apart from what the person did elsewhere. -/
  let mut steps := writer.goAmong first last :: writer.key "Enter"
  /- How many steps can be taken back. More of the same is often part of the step before it. -/
  let mut undoable := 0
  let mut erases := false
  for _ in [0:← IO.rand 1 5] do
    let erased := erases
    erases := false
    match ← IO.rand 0 11 with
    | 0 => steps := steps ++ writer.key "Enter"; undoable := undoable + 1
    | 1 | 2 =>
      if rows > 16 then
        steps := steps ++ writer.key "Backspace" (times := ← IO.rand 1 8)
        unless erased do undoable := undoable + 1
        erases := true
    | 3 | 4 =>
      if rows > 16 then
        let up ← if rows > 40 then pure 4 else IO.rand 0 1
        steps := steps ++ writer.key "ArrowUp" shift up ++ writer.key "ArrowLeft" shift (← IO.rand 1 9) ++
          writer.key "Backspace"
        undoable := undoable + 1
        erases := true
    | 5 => steps := steps ++ [writer.paste s!"{← writer.word}\n{← writer.word} {← writer.word}\n"]; undoable := undoable + 1
    | 6 => steps := steps ++ writer.type s!"$x+{← newWord}$ "; undoable := undoable + 1
    | 7 | 8 =>
      let times ← IO.rand 0 undoable
      let back ← IO.rand 0 times
      steps := steps ++ writer.undo times ++ writer.redo back
      undoable := undoable - times + back
    | _ => steps := steps ++ writer.type s!"{← writer.word} "; undoable := undoable + 1
  if writer.isGerman && (← IO.rand 0 2) == 0 then
    for _ in [0:3] do steps := steps ++ (← writer.correct)
  return steps

/-- Looks around without changing anything. -/
def around (writer : Writer) : IO (List (IO Unit)) := do
  match ← IO.rand 0 4 with
  | 0 => return writer.key "f" mainModifier ++ writer.type "th" ++ writer.key "Enter" (times := 3) ++ writer.key "Escape"
  | 1 => return writer.key "k" mainModifier ++ writer.type "ma" ++ writer.key "Escape"
  | 2 => return writer.key "\\" mainModifier (times := 2)
  | 3 =>
    let scroll := writer.person.apply "() => {
      const view = document.querySelector('.viewer');
      view.scrollTop = Math.random() * view.scrollHeight;
    }"
    return List.replicate 5 (discard scroll)
  | _ =>
    let keys := #["ArrowUp", "ArrowDown", "ArrowLeft", "ArrowRight", "PageUp", "PageDown", "Home", "End"]
    return (← (List.range 10).mapM fun _ => return writer.key keys[← IO.rand 0 (keys.size - 1)]!).flatten

/-- Thinks of something to do. -/
def think (writer : Writer) (people : Nat) (compiles : Bool) : IO (List (IO Unit)) := do
  if compiles then return writer.key "Enter" mainModifier
  match ← IO.rand 0 9 with
  | 0 | 1 | 2 => writer.inOwnLine people
  | 3 => writer.around
  | _ => writer.inSharedPart people

end Writer

/-- The whole text as the page has it. It is read in one go, so that nothing can come in between. -/
def wholeText (person : Person) : IO String := do
  let text ← person.apply "(isMac) => {
    const input = document.querySelector('textarea[aria-label=Source]');
    const press = (key, isMain) => input.dispatchEvent(new KeyboardEvent('keydown',
      { key, ctrlKey: isMain && !isMac, metaKey: isMain && isMac, bubbles: true, cancelable: true }));
    const clipboardData = new DataTransfer();
    press('a', true);
    input.dispatchEvent(new ClipboardEvent('copy', { clipboardData, bubbles: true, cancelable: true }));
    press('Escape', false);
    return clipboardData.getData('text/plain');
  }" #[System.Platform.isOSX]
  return text.getStr?.toOption.getD ""

/-- What people get who copy all of the PDF. -/
def wholePdf (person : Person) : IO String := do
  let text ← person.apply "(isMac) => {
    const [viewer, last] = [document.querySelector('.viewer'), document.activeElement];
    let copied = '';
    const writeText = async (text) => { copied = text; };
    Object.defineProperty(navigator, 'clipboard', { value: { writeText }, configurable: true });
    viewer.focus();
    for (const key of ['a', 'c', 'Escape'])
      viewer.dispatchEvent(new KeyboardEvent('keydown',
        { key, ctrlKey: key !== 'Escape' && !isMac, metaKey: key !== 'Escape' && isMac, bubbles: true, cancelable: true }));
    last.focus();
    return copied;
  }" #[System.Platform.isOSX]
  return text.getStr?.toOption.getD ""

/-! ### Memory -/

/-- In kilobytes. -/
def serverMemory (server : Typeproof) : IO Nat := do
  let all ← IO.Process.run { cmd := "ps", args := #["-A", "-o", "pgid=,rss=,comm="] }
  let sizes := (all.splitOn "\n").filterMap fun line => do
    let [group, size, name] := (line.splitOn " ").filter (!·.isEmpty) | none
    if group == toString server.pid && name.endsWith "typeproof" then size.toNat? else none
  return sizes.sum

structure PageMemory where
  /-- The memory of `typeproof.wasm`, in bytes. -/
  wasm : Nat
  /-- What the page's JavaScript holds, in bytes. -/
  heap : Nat
  nodes : Nat
  listeners : Nat

def pageMemory (chrome : Chrome) : IO PageMemory := do
  let object (answer : Json) (name : String) := (answer.getObjValD name).getObjValD "objectId"
  let number (answer : Json) (name : String) : Nat :=
    ((answer.getObjValAs? Lean.JsonNumber name).toOption.map (·.toFloat.toUInt64.toNat)).getD 0
  let prototype ← chrome.call "Runtime.evaluate"
    (json% { expression: "WebAssembly.Memory.prototype", objectGroup: "memory" })
  let found ← chrome.call "Runtime.queryObjects"
    (json% { prototypeObjectId: $(object prototype "result"), objectGroup: "memory" })
  let size ← chrome.call "Runtime.callFunctionOn" (json% {
    objectId: $(object found "objects"), returnByValue: true,
    functionDeclaration: "function () { return this.reduce((sum, { buffer }) => sum + buffer.byteLength, 0); }" })
  discard <| chrome.call "Runtime.releaseObjectGroup" (json% { objectGroup: "memory" })
  let heap ← chrome.call "Runtime.getHeapUsage"
  let counts ← chrome.call "Memory.getDOMCounters"
  return {
    wasm := number (size.getObjValD "result") "value"
    heap := number heap "usedSize" + number heap "embedderHeapUsedSize"
    nodes := number counts "nodes"
    listeners := number counts "jsEventListeners" }

/-! ### The run -/

def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- Waits up to a minute and a half for something that people have to wait for. -/
def wait (what : String) (happened : IO Bool) : IO Unit := do
  for _ in [0:900] do
    if ← happened then return
    IO.sleep 100
  throw <| .userError s!"This never happened: {what}"

/-- Starts Typeproof, and connects the line to it. -/
def connect (data : FilePath) (line : BadLine) (server : IO.Ref Typeproof) : IO Unit := do
  let (child, address) ← start data
  server.set child
  line.port.set (((address.splitOn ":").getLast?.bind String.toNat?).map (·.toUInt16))

/-- Breaks connections until `stop`, and kills the server at each of the `times`. -/
def disturb (data : FilePath) (line : BadLine) (server : IO.Ref Typeproof) (stop : Nat) (times : List Nat) :
    IO Unit := do
  let mut times := times
  while (← IO.monoMsNow) < stop do
    IO.sleep (← IO.rand 2000 15000).toUInt32
    if times.any (· ≤ (← IO.monoMsNow)) then
      times := times.drop 1
      line.port.set none
      (← server.get).kill
      discard (← server.get).wait
      line.cut 1
      IO.sleep (← IO.rand 500 6000).toUInt32
      connect data line server
      say "The server was killed and is back."
    else match ← IO.rand 0 3 with
      | 0 => line.cut 1
      | 1 =>
        let break_ ← line.mute 2
        IO.sleep (← IO.rand 5000 20000).toUInt32
        break_
      | _ => line.cut 3

/--
Ada starts a project with a paper and lets the others in. Returns them all once they see it. Her page starts afresh
after that paper, because it would otherwise be the first thing that she can undo.
-/
def gather (chrome : Chrome) (address : String) (names : List String) : IO (Array Person) := do
  let ada ← Person.signUp chrome "ada"
  ada.press "Start a project"
  ada.press "Name of the new project"
  ada.type "Our paper"
  ada.press "What to start with"
  ada.press "Empty project"
  ada.press "Create"
  wait "Ada has a project" (ada.reads "Saved")
  ada.press "New file"
  ada.press "Name"
  ada.type "main.tex\n"
  ada.goTo 1
  let ada' : Writer := { person := ada, number := 0, own := ← IO.mkRef #[], plan := ← IO.mkRef [], pause := ← IO.mkRef 0 }
  ada'.paste (firstDraft ["ada", "grace", "emmy"])
  ada.press "Compile"
  wait "the paper compiles" (ada.reads "No problems")
  ada.chrome.reload
  wait "Ada sees the paper again" (ada.reads "No problems")
  let mut people := #[ada]
  for name in names do
    let person ← Person.signUp (← chrome.visit address) name
    wait s!"{name} has an account" (person.reads "Nothing here yet")
    ada.press "Share"
    ada.press "Name of the person"
    ada.type name
    ada.press "Add"
    -- The paper has the name as well.
    wait s!"Ada lets {name} in" (ada.reads s!"{name}\ncan read")
    ada.press "Done"
    person.chrome.reload
    person.press "Our paper"
    wait s!"{name} sees the paper" (person.reads "No problems")
    people := people.push person
  return people

/-- Where the text is on the disk, without an extension. -/
def findText (data : FilePath) : IO FilePath := do
  for project in ← (data / "projects").readDir do
    for file in ← (project.path / "documents").readDir do
      if file.path.extension == some "log" then return file.path.withExtension ""
  throw <| .userError "There is no text on the disk."

/-- What counts when a source is compared with a PDF, where lines end elsewhere and accents can be signs of their own. -/
def lettersOf (text : String) : String := String.ofList (text.toList.filter (·.isAlpha))

/-- Waits until everyone has the text on the disk and sees it in the PDF, and checks what each person's own lines say. -/
def compare (folder : FilePath) (people : Array Person) (writers : Array Writer) : Checks Unit := do
  let document ← findText (folder / "data")
  let mut texts := #[]
  let mut stored := ""
  for _ in [0:300] do
    texts ← people.mapM (wholeText ·)
    stored ← Store.DocumentFile.readText document
    if texts.all (· == stored) then break
    IO.sleep 300
  for person in people, text in texts do
    check s!"{person.name} has the text on the disk" (text == stored)
    unless text == stored do IO.FS.writeFile (folder / s!"{person.name}.txt") text
  IO.FS.writeFile (folder / "stored.txt") stored
  let lines := (stored.splitOn "\n").toArray
  let shared := lines.extract (linesEach * writers.size + wall.length) (lines.size - (ending.splitOn "\n").length)
  let written := lettersOf (String.join shared.toList)
  for person in people do
    let mut shown := ""
    for _ in [0:300] do
      shown := lettersOf (← wholePdf person)
      if shown.contains written then break
      IO.sleep 300
    check s!"{person.name} sees all of it in the PDF" (shown.contains written)
    unless shown.contains written do IO.FS.writeFile (folder / s!"{person.name}-pdf.txt") shown
  for writer in writers do
    let own := (← writer.own.get).mapIdx fun line text => ownLine writer.person.name line text
    let found := (Array.range linesEach).map fun line => lines.getD (line * writers.size + writer.number) ""
    checkEq s!"nothing that {writer.person.name} wrote is missing" found own

def megabytes (bytes : Nat) : String :=
  let tenths := (bytes * 10 + 524288) / 1048576
  s!"{tenths / 10}.{tenths % 10}"

def pad (text : String) (width : Nat) : String :=
  "".pushn ' ' (width - text.length) ++ text

def run (minutes : Nat) (folder : FilePath) (chrome : Chrome) (line : BadLine) (server : IO.Ref Typeproof) :
    Checks Unit := do
  let people ← gather chrome line.address ["grace", "emmy", "mary"]
  let writers : Array Writer ← (people.extract 0 3).mapIdxM fun number person =>
    return {
      person, number, isGerman := person.name == "emmy"
      own := ← IO.mkRef (Array.replicate linesEach ""), plan := ← IO.mkRef [], pause := ← IO.mkRef 0 }
  let began ← IO.monoMsNow
  let length := minutes * 60000
  let trouble ← IO.asTask (prio := .dedicated) <|
    disturb (folder / "data") line server (began + length) [began + length / 6, began + length / 3, began + length / 2]
  let mut keys := 0
  let mut nextCompile := began
  let mut nextSample := began
  let mut nextCompare := began + 60000
  let mut now := began
  say s!"  time    keys  server  {" ".intercalate (people.toList.map fun person => pad person.name 24)}"
  while now < began + length do
    let some writer := writers[← IO.rand 0 (writers.size - 1)]? | break
    if (← writer.pause.get) ≤ now then
      match ← writer.plan.get with
      | step :: rest =>
        writer.plan.set rest
        step
        keys := keys + 1
      | [] =>
        let compiles := nextCompile ≤ now
        if compiles then nextCompile := now + 10000
        writer.plan.set (← writer.think writers.size compiles)
    if nextSample ≤ now then
      nextSample := now + 15000
      let seconds := (now - began) / 1000
      let pages ← people.mapM fun person => do
        let { wasm, heap, nodes, listeners } ← pageMemory person.chrome
        return pad s!"{megabytes wasm} {megabytes heap} {nodes} {listeners}" 24
      let clock := s!"{seconds / 60}:{if seconds % 60 < 10 then "0" else ""}{seconds % 60}"
      say s!"{pad clock 6} {pad (toString keys) 7} {pad (megabytes (1024 * (← serverMemory (← server.get)))) 7}  {" ".intercalate pages.toList}"
    if nextCompare ≤ now then
      nextCompare := now + 60000
      for writer in writers do
        for step in ← writer.plan.get do step
        writer.plan.set []
      compare folder (writers.map (·.person)) writers
      unless (← get) == 0 do return
    now ← IO.monoMsNow
  for writer in writers do
    for step in ← writer.plan.get do step
  IO.ofExcept (← IO.wait trouble)
  compare folder people writers
  checkEq "nothing on their consoles" (← chrome.console.get) #[]

/-- Ends the program if a page complains or asks something, because nothing more may come from that page. -/
def watch (chrome : Chrome) (server : IO.Ref Typeproof) (folder : FilePath) : IO Unit := do
  repeat
    IO.sleep 1000
    let said ← chrome.console.get
    unless said.isEmpty do
      (← server.get).kill
      Chrome.abandon s!"A page says: {said}. Everything is in {folder}."

def test (minutes : Nat) : IO UInt32 := do
  let folder ← IO.FS.createTempDir
  let line ← BadLine.new
  let (child, _) ← start (folder / "data")
  child.kill
  discard child.wait
  let server ← IO.mkRef child
  connect (folder / "data") line server
  try
    let ((), failed) ← Chrome.visiting line.address fun chrome => do
      discard <| IO.asTask (prio := .dedicated) (watch chrome server folder)
      (run minutes folder chrome line server).run 0
    say s!"{failed} failed"
    if failed == 0 then IO.FS.removeDirAll folder else say s!"Everything is in {folder}."
    return if failed == 0 then 0 else 1
  finally (← server.get).kill

end Tests.LongRun

/-- Exits at once instead of waiting for its threads. -/
def main (arguments : List String) : IO Unit := do
  let minutes := ((arguments[0]?.bind String.toNat?).getD 15)
  let status ← try Tests.LongRun.test minutes catch error => IO.eprintln error; pure 1
  IO.Process.exit status.toUInt8
