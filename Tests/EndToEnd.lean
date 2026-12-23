import Tests.Browser.Person
import Tests.Browser.Start
import Tests.Server.Check
import Web.Starter

/-!
What people do with Typeproof, from `lake exe start` to a paper that two of them wrote together. Everything is the real
thing: the server, the engine, LaTeX from the TeX Live on this computer, and the client in Chrome.
-/

open Lean (Json)
open Tests.Browser (Chrome Person start)
open Tests.Server (Checks check checkEq checkSoon)

namespace Tests.EndToEnd

/-! ### The paper -/

/-- What a new project starts with. -/
def started : String := Web.Starter.document "Our paper" "ada"

/-- What Ada adds, with a mistake in line 19. LaTeX knows the number of a section that comes later only from the pass
before, so the reference needs a second one. -/
def added : String := "
The proof is in Section~\\ref{proof}.

\\secton{Proof}
\\label{proof}

Ada wrote this."

def withMistake : String := started.replace "\\]" ("\\]" ++ added)

def corrected : String := withMistake.replace "\\secton" "\\section"

/-- What a picture and a link need in the first lines. -/
def packages : String := "
\\usepackage{graphicx}
\\usepackage[hidelinks]{hyperref}"

def illustration : String := "

\\includegraphics{chart.png}

\\url{https://lean-lang.org}"

def illustrated : String :=
  corrected.replace "{article}" ("{article}" ++ packages)
    |>.replace "Ada wrote this." ("Ada wrote this." ++ illustration)

/-- What an index needs in line 3. -/
def makingIndex : String := "\\usepackage{makeidx}\\makeindex"

/-- An entry for the index in line 28, and its end with a mistake. -/
def entry : String := "\\index{proof@Proof"
def mistake : String := "@lemma}"

def paper : String :=
  illustrated.replace "{hyperref}" ("{hyperref}" ++ makingIndex)
    |>.replace "lean-lang.org}" ("lean-lang.org}" ++ entry ++ "}\\printindex")

/-! ### What the first page looks like -/

/-- A part of a page, in points from the top left corner. -/
structure Part where
  left : Nat
  top : Nat
  width : Nat
  height : Nat

def title : Part := ⟨268, 163, 75, 18⟩
def introduction : Part := ⟨132, 260, 116, 16⟩
def formula : Part := ⟨262, 311, 88, 34⟩
def reference : Part := ⟨236, 352, 9, 11⟩
/-- An unknown reference is set as two question marks, which reach further to the right than a number. -/
def afterReference : Part := ⟨247, 352, 100, 11⟩
def proof : Part := ⟨132, 382, 66, 15⟩
def lastLine : Part := ⟨132, 407, 70, 11⟩
def afterLastLine : Part := ⟨205, 407, 100, 11⟩
def picture : Part := ⟨148, 420, 73, 47⟩
def link : Part := ⟨148, 468, 112, 11⟩

/-- How much of a part of the first page is black, once that page is there. Its paper is A4 or Letter, as TeX Live was
set up. -/
def ink (person : Person) (part : Part) : IO (Option Float) := do
  let share ← person.apply "(...part) => {
    const canvas = document.querySelector('.page canvas');
    if (!canvas?.width) return;
    const points = canvas.height > 1.35 * canvas.width ? 595.28 : 612;
    const [x, y, width, height] = part.map((length) => Math.round(length * canvas.width / points));
    const { data } = canvas.getContext('2d').getImageData(x, y, width, height);
    let dark = 0;
    for (let i = 0; i < data.length; i += 4) dark += data[i] < 128 && data[i + 3] > 127;
    return 4 * dark / data.length;
  }" #[part.left, part.top, part.width, part.height]
  return share.getNum?.toOption.map (·.toFloat)

/-- Where a part of the first page is in the window: its left, top, right and bottom. -/
def place (person : Person) (part : Part) : IO (Array Float) := do
  let box ← person.apply "(x, y, width, height) => {
    const page = document.querySelector('.page canvas').getBoundingClientRect();
    const scale = page.width / (page.height > 1.35 * page.width ? 595.28 : 612);
    return [page.x + x * scale, page.y + y * scale, page.x + (x + width) * scale, page.y + (y + height) * scale];
  }" #[part.left, part.top, part.width, part.height]
  IO.ofExcept <| box.getArr? >>= (·.mapM (·.getNum?.map (·.toFloat)))

def doubleClick (person : Person) (part : Part) : IO Unit := do
  let box ← place person part
  person.chrome.click ((box[0]! + box[2]!) / 2) ((box[1]! + box[3]!) / 2) (times := 2)

/-- Whether the middle of what is selected in the PDF is in a part of the first page. -/
def hasSelected (person : Person) (part : Part) : IO Bool := do
  let isWithin ← person.apply "(left, top, right, bottom) => {
    const box = document.querySelector('.page-marks .selected, .page-marks .chosen')?.getBoundingClientRect();
    if (!box) return false;
    const [x, y] = [box.x + box.width / 2, box.y + box.height / 2];
    return left < x && x < right && top < y && y < bottom;
  }" ((← place person part).map Lean.toJson)
  return isWithin == true

/-- Whether something is set in each of these parts of the first page, and nothing in the others and the margins. -/
def sees (person : Person) (parts : List Part) (empty : List Part := []) : IO Bool := do
  let margins := [⟨0, 0, 130, 790⟩, ⟨480, 0, 110, 790⟩]
  return (← parts.allM fun part => return (← ink person part).any (· > 0)) &&
    (← (margins ++ empty).allM fun part => return (← ink person part).any (· == 0))

/-! ### The story -/

def begin (ada : Person) : Checks Unit := do
  ada.press "Start a project"
  ada.press "Name of the new project"
  ada.type "Our paper"
  ada.press "Create"
  checkSoon "Ada starts a project with a paper in it" (return (← ada.source) == started)
  ada.press "Compile"
  checkSoon "it compiles without problems" (ada.reads "No problems")
  checkSoon "the page has a title, a section and a formula" <|
    sees ada [title, introduction, formula] [afterReference, proof, lastLine]

def write (ada : Person) : Checks Unit := do
  ada.goTo 16
  ada.type added
  checkEq "Ada writes more" (← ada.source) withMistake
  ada.press "Compile"
  checkSoon "a mistake is counted" (ada.reads "1 error")
  checkSoon "and listed with its place" (ada.reads "main.tex:19")
  ada.goTo 1
  checkSoon "Ada looks elsewhere" (ada.reads "Line 1, ")
  ada.press "Undefined control sequence."
  checkSoon "choosing the mistake leads to its end" (ada.reads "Line 19, column 8")
  for _ in "on".toList do ada.key "Backspace"
  ada.type "ion"
  checkEq "Ada corrects it" (← ada.source) corrected
  ada.press "Compile"
  checkSoon "then there are no problems" (ada.reads "No problems")
  checkSoon "the page has the new section, and its number in the reference" <|
    sees ada [title, introduction, formula, reference, proof, lastLine] [afterReference, afterLastLine]
  ada.press "Close"

/-- Whether someone looks at a picture that is so wide. That of a chart has 72 pixels. -/
def looksAtPicture (person : Person) (width : Nat := 72) : IO Bool :=
  return (← person.apply "() => document.querySelector('.picture img')?.naturalWidth") == width

def illustrate (ada : Person) : Checks Unit := do
  ada.upload ("Tests" / "Latex" / "images" / "chart.png")
  ada.press "chart.png"
  checkSoon "Ada uploads a picture and sees it" (looksAtPicture ada)
  ada.press "main.tex"
  ada.goTo 1
  ada.type packages
  ada.goTo 24
  ada.type "\n\n\\includeg"
  checkSoon "commands are offered to her" (ada.reads "\\includegraphics{}")
  ada.key "Tab"
  checkSoon "and then the picture" (ada.reads "chart.png\n")
  ada.key "Tab"
  ada.key "Tab"
  ada.type "\n\n\\url{https://lean-lang.org}"
  checkEq "she puts it into the paper, and a link" (← ada.source) illustrated
  ada.press "Compile"
  checkSoon "both are on the page" <|
    sees ada [title, reference, lastLine, picture, link] [afterReference, afterLastLine]
  checkSoon "the link can be followed" <|
    return (← ada.apply "() => document.querySelector('.page a')?.href") == "https://lean-lang.org/"

/-- From the page to the source and back. The engine writes down where it read everything that is on the page. -/
def lookAcross (ada : Person) : Checks Unit := do
  let back : IO Unit := ada.key "Enter" (Browser.mainModifier + Browser.shift)
  doubleClick ada lastLine
  checkSoon "two clicks on a word of the page select it in the source" (ada.reads "Line 24, column 10 · 5 selected")
  doubleClick ada picture
  checkSoon "those on the picture select its command" (ada.reads "Line 26, column 17 · 16 selected")
  ada.goTo 24
  back
  checkSoon "the source leads to the word on the page" (hasSelected ada lastLine)
  ada.goTo 26
  back
  checkSoon "and to the picture" (hasSelected ada picture)

/-- Whoever zooms in while writing goes on writing, also if the page has no room for the PDF beside the source any more. -/
def zoomIn (ada : Person) : Checks Unit := do
  let write (words : String) : IO Unit := do
    ada.rest
    ada.type words
  let isInSight : IO Bool := return (← ada.apply "() => document.querySelector('.rows').checkVisibility()") == true
  ada.goTo 24
  ada.key "Enter" (Browser.mainModifier + Browser.shift)
  checkSoon "Ada sees on the page where she is" (hasSelected ada lastLine)
  write " Some"
  discard <| ada.chrome.call "Emulation.setDeviceMetricsOverride" (json% { width: 800, height: 500, deviceScaleFactor: 2, mobile: false })
  write " more"
  checkSoon "she zooms in and writes on" (return (← isInSight) && (← ada.source).contains "Ada wrote this. Some more")
  discard <| ada.chrome.call "Emulation.clearDeviceMetricsOverride"
  write " words."
  checkSoon "and out again" (return (← ada.source).contains "Ada wrote this. Some more words.")
  for _ in " Some more words.".toList do ada.key "Backspace"
  checkEq "Ada takes them back" (← ada.source) illustrated

def countWords (ada : Person) : Checks Unit := do
  doubleClick ada lastLine
  checkSoon "the word that Ada selects is counted" (ada.reads "1 of 41 words")
  ada.press "1 of 41 words"
  checkSoon "and she sees where the others are" (ada.reads "Headings\t0\t4\n")
  ada.key "Escape"

/-- Only the engine knows what a package defines. It writes that down while it compiles, and the server passes it on. -/
def lookUp (ada : Person) : Checks Unit := do
  let start := "\\hyperde"
  ada.type s!"\n{start}"
  checkSoon "after a compile, the commands of a package are offered, too" (ada.reads "\\hyperdef[]{}{}{}")
  for _ in s!"\n{start}".toList do ada.key "Backspace"
  checkEq "Ada takes that back" (← ada.source) illustrated

/-- The first words that someone writes in a language make the server download its dictionary, unless it is there already. -/
def spell (ada : Person) : Checks Unit := do
  let underlined : IO Json := ada.apply "() => document.querySelectorAll('.marks .misspelled').length"
  let mistake := " She recieved it."
  ada.goTo 24
  ada.type mistake
  checkSoon "a misspelled word is underlined, and nothing else" (return (← underlined) == 1)
  ada.key "F7"
  checkSoon "F7 leads there and lists other words" (ada.reads "received\n")
  ada.key "Enter"
  checkSoon "the first of them is the right one" (return (← ada.source).contains "She received it.")
  checkSoon "then nothing is underlined any more" (return (← underlined) == 0)
  ada.goTo 24
  for _ in mistake.toList do ada.key "Backspace"
  checkEq "Ada takes that back, too" (← ada.source) illustrated

def index (ada : Person) : Checks Unit := do
  ada.goTo 3
  ada.type makingIndex
  ada.goTo 28
  ada.type (entry ++ mistake)
  ada.press "Compile"
  checkSoon "a mistake in an entry for the index is listed with its place" (ada.reads "main.tex:28")
  ada.goTo 1
  checkSoon "Ada looks elsewhere again" (ada.reads "Line 1, ")
  ada.press "makeindex: Extra `@' at position 12"
  checkSoon "choosing it leads to the end of the entry" (ada.reads "Line 28, column 53")
  for _ in mistake.toList do ada.key "Backspace"
  ada.type "}\\printindex"
  check "Ada corrects it, too" (paper.endsWith (← ada.source))
  ada.press "Compile"
  checkSoon "there are no problems again" (ada.reads "No problems")
  checkSoon "and the index is on a second page" (ada.reads "1 of 2")
  ada.press "Close"

/-- A project opens where somebody was in it the last time, and so does a page that is loaded again. -/
def comeBack (ada : Person) : Checks Unit := do
  let scroll (top : Nat) : IO Unit := do
    discard <| ada.apply "(top) => { document.querySelector('[aria-label=PDF]').scrollTop = top; }" #[top]
  let isThere : IO Bool := return (← ada.reads "Line 24, ") && (← ada.reads "2 of 2")
  ada.goTo 24
  scroll 100000
  checkSoon "Ada is in line 24 and at the end of the page about the index" isThere
  discard <| ada.apply "() => {
    window.seen = [];
    const look = () => {
      const page = document.querySelector('.page-number')?.textContent;
      if (page && seen.at(-1) !== page) seen.push(page);
      requestAnimationFrame(look);
    };
    look();
  }"
  ada.press "Typeproof, all projects"
  ada.press "Our paper"
  checkSoon "the paper opens there again" isThere
  check "and never shows another page" ((← ada.apply "() => seen.join()") == "2 of 2")
  ada.chrome.reload
  checkSoon "it does so when she loads the page again" isThere
  scroll 0
  checkSoon "she goes back to the first page" (ada.reads "1 of 2")

def share (ada grace : Person) : Checks Unit := do
  ada.press "Share"
  ada.press "Name of the person"
  ada.type grace.name
  ada.press "Add"
  checkSoon "Ada lets Grace in" (ada.reads "grace")
  ada.press "Done"
  grace.chrome.reload
  grace.press "Our paper"
  checkSoon "Grace reads what Ada wrote" (return (← grace.source) == paper)
  checkSoon "and sees the page" (sees grace [title, lastLine, picture] [afterLastLine])

def writeTogether (ada grace : Person) : Checks Unit := do
  grace.goTo 23
  ada.goTo 24
  checkSoon "Ada sees where Grace is" <|
    return (← ada.apply "() => document.querySelector('.peer-name')?.textContent") == "grace"
  let hers := "\nGrace joined in.".toList
  let others := " She went on.".toList
  for index in [0:max hers.length others.length] do
    if let some letter := hers[index]? then grace.typeLetter letter
    if let some letter := others[index]? then ada.typeLetter letter
  let both := paper.replace "Ada wrote this." "Grace joined in.\nAda wrote this. She went on."
  for person in [ada, grace] do
    checkSoon s!"{person.name} has what both typed at once" (return (← person.source) == both)
  grace.press "Compile"
  checkSoon "Grace compiles it and sees the longer line" <|
    sees grace [title, reference, lastLine, afterLastLine, picture] [afterReference]

/-- The browser keeps the page that Grace leaves, in case she comes back to it. -/
def leaveAndReturn (ada grace : Person) : Checks Unit := do
  let others : IO Json := ada.apply "() => [...document.querySelectorAll('.face')].map((face) => face.title)"
  checkSoon "Ada sees that Grace is in the paper" (return (← others) == json% ["grace is in main.tex"])
  discard <| grace.chrome.call "Page.navigate" (json% { url: "about:blank" })
  checkSoon "not any more once Grace is on another page" (return (← others) == json% [])
  discard <| grace.apply "() => history.back()"
  checkSoon "and again when she has come back" (return (← others) == json% ["grace is in main.tex"])

/-- What somebody types gets into the file that they have chosen, or nowhere. -/
def losePlace (ada grace : Person) : Checks Unit := do
  let paper ← ada.source
  grace.press "New file"
  grace.type "notes.tex\n"
  checkSoon "Grace makes a file" (return (← grace.apply "() => document.querySelector('.source textarea').readOnly") == false &&
    (← grace.source).isEmpty)
  grace.type "A thought."
  ada.key "k" Browser.mainModifier
  ada.type "notes\nxyz"
  checkSoon "Ada finds it by its name" (return (← ada.source).contains "A thought.")
  grace.press "More for notes.tex"
  grace.press "Delete"
  grace.press "Delete"
  checkSoon "Grace deletes it while Ada is there" (ada.reads "grace has deleted “notes.tex”.")
  ada.type "Lost.\n"
  ada.press "Open main.tex"
  checkSoon "nothing that Ada typed meanwhile is in the paper" (return (← ada.source) == paper)
  ada.type "x"
  checkSoon "until she goes back to it" (return (← ada.source).length == paper.length + 1)
  ada.key "Backspace"

/-- The text in the field that the page gives someone to copy. -/
def given (person : Person) : IO (Option String) :=
  return (← person.apply "() => document.querySelector('input[readonly]')?.value").getStr?.toOption

/-- Ada goes on in a terminal, with the command that the page shows her and a password that is only for Git. -/
def useGit (ada : Person) (terminal : System.FilePath) : Checks Unit := do
  ada.press "Use Git"
  checkSoon "Ada is shown how to clone the paper" (return (← given ada).isSome)
  let clone := (← given ada).getD ""
  ada.press "make one only for Git"
  ada.press "What the password is for"
  ada.type "laptop"
  ada.press "Make a password for Git"
  checkSoon "she makes a password for that" (return ((← given ada).getD "").startsWith "typeproof_")
  IO.FS.createDir terminal
  let password := terminal / "password"
  IO.FS.writeFile password s!"#!/bin/sh\necho '{(← given ada).getD ""}'\n"
  IO.setAccessRights password { user := { read := true, write := true, execution := true } }
  let run (command : String) : IO Unit := do
    let { exitCode, stderr, .. } ← IO.Process.output {
      cmd := "sh", args := #["-c", command], cwd := terminal
      env := #[("GIT_ASKPASS", password.toString), ("GIT_CONFIG_GLOBAL", "/dev/null"), ("GIT_CONFIG_NOSYSTEM", "1")] }
    unless exitCode == 0 do throw <| .userError s!"{command} fails: {stderr}"
  run s!"{clone} paper"
  ada.press "Typeproof, all projects"
  ada.press "Our paper"
  checkSoon "she goes back to the paper" (return (← ada.source).contains "Grace joined in.")
  let file := terminal / "paper" / "main.tex"
  checkEq "the clone has what both wrote" (← IO.FS.readFile file) (← ada.source)
  run "cd paper && echo '% Ada pushed this.' >> main.tex && git config user.name Ada &&
    git config user.email ada@example.org && git commit -q -a -m 'Say so' && git push -q"
  checkSoon "what she pushes is in the editor at once" (return (← ada.source).endsWith "% Ada pushed this.\n")

def invite (ada : Person) : Checks Unit := do
  ada.press "Share"
  ada.press "Make a link to read"
  let shown := given ada
  checkSoon "Ada makes a link" (return (← shown).isSome)
  let link := (← shown).getD ""
  let alan ← Person.signUp (← ada.chrome.visit link) "alan" (isInvited := true)
  checkSoon "whoever opens it makes an account and reads the paper" (return (← alan.source) == (← ada.source))
  let row (name : String) := ada.apply "(button) => document.querySelector(button)?.getBoundingClientRect().y ?? null"
    #[s!"[aria-label='Remove {name}']"]
  checkSoon "and Ada, whose list is open, sees that Alan has come" (return (← row "alan") != .null)
  checkSoon "and sees the page" (sees alan [title, reference, lastLine, picture])
  ada.press "Done"
  ada.press "Share"
  checkSoon "Ada finds the same link again" (return (← shown) == some link)
  let place ← row "grace"
  ada.press "Turn off the link to read"
  checkSoon "Ada turns the link off" (return (← shown).isNone)
  check "and nobody in the list moves" ((← row "grace") == place)
  let edsger ← Person.signUp (← ada.chrome.visit link) "edsger" (isInvited := true)
  checkSoon "then it leads nowhere" (edsger.reads "That link does not work any more.")

def renameAndCopy (ada grace : Person) : Checks Unit := do
  ada.press "Done"
  let written := (← ada.source).replace "Grace joined in." "Grace joined in. Then she left."
  grace.goTo 24
  grace.type " Then she left."
  checkSoon "Ada reads what Grace adds" (return (← ada.source) == written)
  ada.press "Typeproof, all projects"
  checkSoon "the list says that Grace was the last to write" (ada.reads "by grace")
  ada.press "Rename Our paper"
  ada.type "Their paper"
  ada.press "Rename"
  checkSoon "Ada gives the paper another name, and Grace sees it" (grace.reads "Their paper")
  ada.press "Copy Their paper"
  ada.key "Enter"
  checkSoon "a copy has the same text" (return (← ada.reads "Copy of Their paper") && (← ada.source) == written)

/-- From one project straight to another, as a colleague's link and the browser's buttons lead. -/
def changeProjects (ada : Person) : Checks Unit := do
  let arrive (name : String) : Checks Unit := do
    checkSoon s!"Ada is in “{name}”" (return (← ada.apply "() => document.title") == s!"{name} · Typeproof")
    checkSoon "and sees its page, as large as there is room" <|
      return (← sees ada [title, lastLine]) &&
        (← ada.apply "() => document.querySelector('.page canvas').getBoundingClientRect().width > 300") == true
  let copy ← ada.apply "() => location.hash"
  arrive "Copy of Their paper"
  ada.press "Typeproof, all projects"
  ada.press "Their paper"
  arrive "Their paper"
  discard <| ada.apply "(address) => { location.hash = address; }" #[copy]
  arrive "Copy of Their paper"
  discard <| ada.apply "() => history.back()"
  arrive "Their paper"
  discard <| ada.apply "() => history.forward()"
  arrive "Copy of Their paper"

def dropFolder (ada : Person) (folder : System.FilePath) : Checks Unit := do
  let measured := folder / "measured"
  IO.FS.createDirAll (measured / "wind")
  IO.FS.writeFile (measured / "wind" / "north.tex") "From the north."
  ada.drop measured 24
  for name in ["measured", "wind", "north.tex"] do ada.press name
  checkSoon "a folder arrives with what is deep in it" (return (← ada.source) == "From the north.")
  ada.press "main.tex"

def dropPicture (ada : Person) : Checks Unit := do
  let picture : System.FilePath := "Tests" / "Latex" / "images" / "chart.png"
  ada.drop picture 24
  ada.type "Dropped."
  let figure := "\\begin{figure}[htbp]\n  \\centering\n  \\includegraphics[width=0.8\\linewidth]{chart-2.png}\n" ++
    "  \\caption{Dropped.}\n  \\label{fig:chart-2}\n\\end{figure}\n"
  checkSoon "a picture shows below the line that it was dropped on, under a name that is free"
    (return (← ada.source).contains figure)
  ada.press "chart-2.png"
  checkSoon "and is in the list of files" (looksAtPicture ada)
  let (x, y) ← ada.whenThere "the logo" "() => {
    const box = document.querySelector('a, button').getBoundingClientRect();
    return [box.x + box.width / 2, box.y + box.height / 2];
  }" #[]
  check "a file does not open where nothing takes it" (← ada.chrome.drop #[(← IO.FS.realPath picture).toString] x y)

def dragOver (ada : Person) : Checks Unit := do
  ada.press "main.tex"
  for (what, place) in [("the source", ".paper"), ("the list of files", "[role=tree]"), ("the PDF", ".viewer")] do
    let (x, y) ← ada.whenThere what "(place) => {
      const box = document.querySelector(place)?.getBoundingClientRect();
      return box?.width && [box.x + 30, box.y + 30];
    }" #[place]
    checkEq s!"words from another program are copied over {what}" (← ada.chrome.drag x y) "copy"
  let file ← ada.chrome.lift "[draggable=true]"
  let (x, y) ← ada.whenThere "another file" "() => {
    const box = [...document.querySelectorAll('[draggable=true]')].at(-1).getBoundingClientRect();
    return [box.x + 30, box.y + box.height / 2];
  }" #[]
  checkEq "and a file of the list is moved" (← ada.chrome.drag x y file 19) "move"
  discard <| ada.apply "() => document.querySelector('[draggable=true]').dispatchEvent(new DragEvent('dragend', { bubbles: true }))"

/-- Many changes at once are one edit with as many steps. A page has far less room than a program for functions that call
themselves for each of them. -/
def changeEveryLine (ada grace : Person) (folder : System.FilePath) : Checks Unit := do
  let file := folder / "wheels.tex"
  IO.FS.writeFile file (String.join (List.replicate 30000 "A wheel.\n"))
  ada.press "Typeproof, all projects"
  ada.press "Their paper"
  ada.upload file
  for person in [ada, grace] do
    person.press "wheels.tex"
    checkSoon s!"{person.name} opens a file with 30000 lines" (return (← person.source).startsWith "A wheel.\nA wheel.")
  ada.goTo 1
  ada.key "a" Browser.mainModifier
  ada.key "/" Browser.mainModifier
  for person in [ada, grace] do
    checkSoon s!"{person.name} sees all of them become comments" (return (← person.source).contains "% A wheel.\n% A wheel.")
  ada.key "z" Browser.mainModifier
  for person in [ada, grace] do
    checkSoon s!"{person.name} sees that taken back" <|
      return (← person.source).contains "A wheel.\nA wheel." && !(← person.source).contains "%"

/-- Ada was mailed new files. She uploads them in the place of the old ones while Grace is in the same files. -/
def replaceFiles (ada grace : Person) (folder : System.FilePath) : Checks Unit := do
  let mailed := folder / "mailed"
  IO.FS.createDir mailed
  let replace (name : String) (content : ByteArray) : IO Unit := do
    IO.FS.writeBinFile (mailed / name) content
    ada.upload (mailed / name)
    ada.press "Replace"
  for person in [ada, grace] do
    person.press "main.tex"
    checkSoon s!"{person.name} is back in the paper" (return (← person.source).contains "Then she left.")
  grace.goTo 24
  let new := (← ada.source).replace "\\maketitle" "\\maketitle\n% Zoë was here."
  replace "main.tex" ⟨(new.toList.map (·.toNat.toUInt8)).toArray⟩
  for person in [ada, grace] do
    checkSoon s!"{person.name} has the text that Ada was mailed" (return (← person.source) == new)
  checkSoon "which was written in an old editor" (ada.reads "It was read as Windows-1252, so please check the accents.")
  ada.press "Earlier versions of this file"
  checkSoon "it still has those before it" (return (← ada.apply "() => document.querySelectorAll('.version').length > 1") == true)
  ada.press "Back to the text"
  grace.type " Not for long."
  checkSoon "Grace goes on where she was" <|
    return (← ada.source) == new.replace "Then she left." "Then she left. Not for long."
  for person in [ada, grace] do
    person.press "chart.png"
    checkSoon s!"{person.name} looks at the picture" (looksAtPicture person)
  replace "chart.png" (← IO.FS.readBinFile ("Tests" / "Latex" / "images" / "alpha.png"))
  for person in [ada, grace] do
    checkSoon s!"{person.name} sees the new one in its place" (looksAtPicture person 40)

def story (chrome : Chrome) (address : String) (folder : System.FilePath) : Checks Unit := do
  let ada ← Person.signUp chrome "ada"
  begin ada
  write ada
  illustrate ada
  lookAcross ada
  zoomIn ada
  countWords ada
  lookUp ada
  spell ada
  index ada
  comeBack ada
  let grace ← Person.signUp (← chrome.visit address) "grace"
  checkSoon "Grace has no project yet" (grace.reads "Nothing here yet")
  checkSoon "a link below that leads to the licences" <|
    return (← grace.apply "async () => (await (await fetch(document.querySelector('footer a').href)).text())
      .includes('The Independent JPEG Group\\'s JPEG software')") == true
  share ada grace
  writeTogether ada grace
  leaveAndReturn ada grace
  losePlace ada grace
  useGit ada (folder / "terminal")
  invite ada
  renameAndCopy ada grace
  changeProjects ada
  dropFolder ada folder
  dropPicture ada
  dragOver ada
  changeEveryLine ada grace folder
  replaceFiles ada grace folder
  checkEq "nothing on their consoles" (← chrome.console.get) #[]

def test : IO UInt8 :=
  IO.FS.withTempDir fun folder => do
    let began ← IO.monoMsNow
    let (server, address) ← start folder
    IO.println s!"Typeproof started in {(← IO.monoMsNow) - began} ms."
    Chrome.giveUpAfter 120 (leave := server.kill)
    try
      let ((), failed) ← Chrome.visiting address fun chrome => (story chrome address folder).run 0
      IO.println s!"{failed} failed"
      return if failed == 0 then 0 else 1
    finally server.kill

end Tests.EndToEnd

/-- Exits at once instead of waiting for the timer. -/
def main : IO Unit := do
  let status ← try Tests.EndToEnd.test catch error => IO.eprintln error; pure 1
  IO.Process.exit status
