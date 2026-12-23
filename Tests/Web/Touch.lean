import Tests.Web.Places

/-! The client on a phone: fingers on the text and on the PDF, and a keyboard on the screen. -/

open Web Collab

namespace WebTests

/-- The thesis on a phone, with some words in a file of its own. -/
def onPhone (backend : Backend := placed) (width height : Float) (fragment : String := "#p1") : Session :=
  let (host, commands) := Host.start
  let session : Session := { host, browser := Browser.runAll {} commands, backend := { backend with user := some "ada" } }
  (session.happen (.environment { Session.environment fragment with view := windowOf width height, touch := true })).settle

def phone (backend : Backend := placed) : Session := onPhone backend 390 664

/-- The first element that has this class. -/
def Session.withClass (session : Session) (name : String) : Option NodeId :=
  (session.elements fun _ element => (((element.settings.lookup "class").getD "").splitOn " ").contains name).head?

/-- What shows of the text once `top` pixels of it have been scrolled away. The lowest `covered` of its room are under a
keyboard. -/
def Session.showText (session : Session) (covered : Float := 0) (top : Float := 0) (kind : EventKind := .resize) : Session :=
  let session := session.happen (.dom .resize NodeId.window NodeId.window (.view (windowOf 390 664 covered)))
  session.dispatch kind ((session.withClass "editor").getD 0) (.view {
    left := 0, top, width := 390, height := 440 - covered, contentWidth := 390, contentHeight := 5000 })

/-- Goes to the files, the source or the PDF. -/
def Session.showTab (session : Session) (name : String) : Session :=
  match session.elements fun node element => element.tag == "button" && session.words node == name with
  | tab :: _ => session.dispatch .click tab (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
  | [] => session

/-- Something that a finger can come down on. `pointed` is what the events of a pointer say there. -/
structure Touched where
  node : NodeId
  finger : Finger
  pointed : Pointer

/-- The character at a row and column of the text. -/
def inText (session : Session) (row column : Nat) : Touched :=
  let (x, y) := ((6 + column.toFloat + 0.2) * 8.4, (row.toFloat + 0.5) * 22)
  { node := (session.withClass "paper").getD 0, finger := { id := 0, x, y, offsetX := x, offsetY := y }
    pointed := { x, y, offsetX := x, offsetY := y, clicks := 1 } }

/-- A letter on the first page of the PDF, once that has a view. -/
def inPdf (session : Session) (line letter : Nat) : Touched :=
  let (x, y) := (18 + 2 * (50 + 5 * letter.toFloat + 1), 18 + 2 * (48 + 14 * line.toFloat))
  { node := (session.withClass "pages").getD 0
    finger := { id := 0, x, y, offsetX := x, offsetY := y }, pointed := { x, y, offsetX := x, offsetY := y, clicks := 1 } }

namespace Session

/-- Whether the client has kept the browser from doing what it does about the last event. -/
def isPrevented (session : Session) : Bool := session.browser.other.contains .preventDefault

def putDown (session : Session) (spot : Touched) : Session :=
  let session := session.dispatch .pointerDown spot.node (.pointer { spot.pointed with buttons := 1 })
  session.dispatch .touchStart spot.node (.touch #[spot.finger])

def moveTo (session : Session) (spot : Touched) : Session :=
  let session := session.dispatch .pointerMove spot.node (.pointer { spot.pointed with buttons := 1 })
  session.dispatch .touchMove spot.node (.touch #[spot.finger])

/-- The finger goes. Unless the client is against it, the browser makes up what a mouse would have done. -/
def lift (session : Session) (spot : Touched) (isTap : Bool := true) : Session :=
  let session := session.dispatch .pointerUp spot.node (.pointer spot.pointed)
  let session := session.dispatch .touchEnd spot.node (.touch #[])
  if session.isPrevented || !isTap then session
  else
    let session := session.dispatch .mouseDown spot.node (.pointer { spot.pointed with buttons := 1 })
    session.dispatch .mouseUp spot.node (.pointer spot.pointed)

def tap (session : Session) (spot : Touched) (times : Nat := 1) : Session :=
  times.fold (init := session) fun _ _ session => (session.putDown spot).lift spot

/-- A finger stays where it is, or none comes, for a while. -/
def pause (session : Session) : Session :=
  if session.browser.timers.contains Alarm.finger.timer then session.happen (.timer Alarm.finger.timer) else session

/-- The name of what has the focus. -/
def focus (session : Session) : Option String :=
  session.browser.focused.bind fun node => (session.browser.nodes[node]?).bind (·.settings.lookup "aria-label")

/-- Whether an element of this class is on the page. -/
def shows (session : Session) (name : String) : Bool := (session.withClass name).isSome

end Session

/-- The introduction, open on a phone. -/
def introOnPhone (backend : Backend := placed) : Session :=
  (((phone backend).click "chapters").click "intro.tex").settle.showText

/-- Fingers on the text, whose second line is `Some words here.`. -/
def touchTextTests : Check Unit := do
  let session := introOnPhone
  let text := inText session
  expect "opening a file leaves the keyboard away" (session.focus, session.shows "keys", selectedIn session) (none, false, some "d3", "")
  let once := session.tap (text 1 6)
  expect "a tap puts the caret there" once.text "\\section{Intro}\nSome w|ords here.\n"
  expect "and brings up the keyboard" (once.focus, once.shows "keys") (some "Source", true)
  expect "two taps select the word" (selectedIn (session.tap (text 1 6) 2)).2 "words"
  expect "three the line" (selectedIn (session.tap (text 1 6) 3)).2 "Some words here.\n"
  expect "unless they are far apart" (selectedIn ((session.tap (text 1 1)).tap (text 1 12))).2 ""
  expect "or come late" (selectedIn ((session.tap (text 1 6)).pause.tap (text 1 6))).2 ""

  let down := session.putDown (text 1 6)
  check "the browser can scroll with a finger" (!down.isPrevented)
  let resting := down.pause
  expect "a finger that rests selects the word" ((selectedIn resting).2, resting.focus) ("words", none)
  let dragged := resting.moveTo (text 1 13)
  expect "and goes on from there word by word" (selectedIn dragged).2 "words here"
  check "which does not scroll" dragged.isPrevented
  let lifted := dragged.lift (text 1 13)
  expect "what it has selected stays when it is gone" ((selectedIn lifted).2, lifted.focus) ("words here", some "Source")
  expect "and can be written over" (lifted.write "x").text "\\section{Intro}\nSome x|.\n"
  expect "a finger that is not quite steady rests, too" (selectedIn (down.moveTo (text 1 7)).pause).2 "words"
  let moved := down.moveTo (text 9 6)
  check "one that moves on scrolls" (!moved.isPrevented && (selectedIn moved.pause).2.isEmpty)
  expect "and does not tap" ((moved.lift (text 9 6) (isTap := false)).tap (text 1 6)).text "\\section{Intro}\nSome w|ords here.\n"
  let taken := (down.dispatch .pointerCancel (text 1 6).node (.pointer (text 1 6).pointed)).dispatch .touchCancel (text 1 6).node (.touch #[])
  expect "nor does one that the browser has taken over" ((selectedIn taken.pause).2, taken.pause.focus) ("", none)
  expect "no mistakes in the text" (once.browser.mistakes ++ lifted.browser.mistakes ++ taken.browser.mistakes) #[]

/-- A keyboard that puts `text` in place of what is around the caret, and tells of no key. -/
def Session.retype (session : Session) (back : Nat) (text : String) (ahead : Nat := 0) (kinds : List EventKind := [.input]) : Session :=
  let node := session.browser.focused.getD 0
  let (value, (start, stop)) := (session.value node, session.browser.selection)
  let caret := start - back + text.length
  let value := (value.take (start - back)).copy ++ text ++ (value.drop (stop + ahead)).copy
  let session := { session with browser := { session.browser.set node ".value" value with selection := (caret, caret) } }
  kinds.foldl (init := session) fun session kind =>
    session.dispatch kind node (.edit { value, selectionStart := caret, selectionStop := caret })

/-- Android has keyboards that tell the text area what to hold, and compose each word there. -/
def composingKeyboardTests : Check Unit := do
  let session := introOnPhone
  let first := session.tap (inText session 1 0)
  expect "the start of a line can be deleted" (first.retype 1 "").text "\\section{Intro}|Some words here.\n"
  expect "and what is selected" ((session.tap (inText session 1 6) 2).retype 0 "").text "\\section{Intro}\nSome | here.\n"
  let writing := session.tap (inText session 1 16)
  let pair := writing.click "{"
  expect "a brace takes the one with it that it brought along" (pair.retype 1 "").text writing.text
  let item := ((writing.press "Enter").write "  \\item one")
  expect "a line break does what its key does" (item.retype 0 "\n").text (item.press "Enter").text
  let inside := session.tap (inText session 1 6)
  expect "a word can be corrected around the caret" (inside.retype 1 "swords" (ahead := 4)).text "\\section{Intro}\nSome swords| here.\n"

  let begin (session : Session) : Session := session.retype 0 "" (kinds := [.compositionStart])
  let started := (begin (writing.click "\\")).retype 0 "s"
  let composed := (started.retype 1 "se").retype 2 "sec"
  expect "a word that is composed shows at once" (composed.text, composed.workspace.source.shown?.map (·.editor.shown.buffer.toString))
    ("\\section{Intro}\nSome words here.\\|\n", some "\\section{Intro}\nSome words here.\\sec\n")
  check "and is completed" (composed.says "\\section")
  let taken := composed.dispatch .mouseDown ((composed.withClass "offer").getD 0) (.pointer default)
  let done (session : Session) : Session := session.retype 0 "" (kinds := [.compositionEnd])
  expect "by a tap" ((done taken).text, taken.workspace.source.offered?.isSome) ("\\section{Intro}\nSome words here.\\section{|}\n", false)
  expect "or stays as it is" (done composed).text "\\section{Intro}\nSome words here.\\sec|\n"
  let left := composed.tap (inText composed 1 4)
  expect "also when the caret goes elsewhere" (done left).text "\\section{Intro}\nSome| words here.\\sec\n"
  expect "where the next word is composed" (done ((begin (done left)).retype 0 "one")).text "\\section{Intro}\nSomeone| words here.\\sec\n"
  let mended := done ((begin inside).retype 1 "Wo")
  expect "a word that is there is composed again" mended.text "\\section{Intro}\nSome Wo|ords here.\n"
  let mended := done ((begin inside).retype 1 "crosswords" (ahead := 4))
  expect "all of it" (mended.text, (mended.click "Undo").text) ("\\section{Intro}\nSome crosswords| here.\n", inside.text)
  expect "no mistakes with such a keyboard" (pair.browser.mistakes ++ taken.browser.mistakes ++ left.browser.mistakes ++ mended.browser.mistakes) #[]

/-- What is on the page above a keyboard on the screen, and the keys that this one lacks. -/
def keyRowTests : Check Unit := do
  let session := introOnPhone
  let writing := session.tap (inText session 1 16)
  expect "without a keyboard everything shows" (writing.shows "cramped") false
  let covered := writing.showText 300
  expect "above one there is only the text" (covered.shows "cramped") true
  expect "and all of it once that is away" (covered.showText.shows "cramped") false
  let tablet := onPhone placed 1024 1366
  let tablet := tablet.happen (.dom .resize 0 0 (.view (windowOf 1024 1366 500)))
  expect "a tablet has room for both" (tablet.shows "cramped") false

  let long := { placed with docs := placed.docs.insert "d3" (.ofText (.ofString (String.join (List.replicate 60 "A line.\n")))) }
  let long := introOnPhone long
  let low := long.tap (inText long 18 2)
  let scrolls (session : Session) : List Float := (session.browser.scrolls.toList.map (·.2)).filter (· > 0)
  expect "the caret stays above the keyboard" (scrolls low, scrolls (low.showText 300)) ([], [19 * 22 + 35 - 140])
  let far := (low.showText (top := 800) (kind := .scroll)).showText 300 800
  expect "unless it was out of view" (scrolls far) []

  let typed := ["\\", "{", "$"].foldl (init := writing) fun session key => session.click key
  expect "the keys write" typed.text "\\section{Intro}\nSome words here.\\{$|$\\}\n"
  expect "and close what they open" (writing.click "{").text "\\section{Intro}\nSome words here.{|}\n"
  let offered := ["\\", "e"].foldl (init := writing) fun session key => if key == "\\" then session.click key else session.write key
  check "commands are offered after one of them" (offered.shows "offers")
  expect "they move" ((writing.click "Left").click "Left").text "\\section{Intro}\nSome words her|e.\n"
  let undone := typed.click "Undo"
  expect "and take back" (undone.text, (undone.click "Redo").text) (writing.text, typed.text)
  expect "the text keeps the focus" ((typed.dispatch .mouseDown ((typed.called "Undo").getD 0) (.pointer (inText typed 0 0).pointed)).isPrevented) true
  expect "there is nothing to copy yet" (writing.called "Copy", writing.called "Cut") (none, none)
  let selected := session.tap (inText session 1 6) 2
  let cut := selected.click "Cut"
  expect "what is selected can be cut" (cut.text, cut.browser.clipboard) ("\\section{Intro}\nSome | here.\n", some "words")
  expect "or copied" (selected.click "Copy").browser.clipboard (some "words")
  let asked := writing.click "Paste"
  check "pasting asks for the clipboard" (asked.browser.other.contains .readClipboard)
  expect "and puts in what it has" (asked.happen (.clipboard (some "a\r\nb"))).text "\\section{Intro}\nSome words here.a\nb|\n"
  check "or says why not" ((asked.happen (.clipboard none)).says "does not let this page read the clipboard")
  expect "everything can be selected" (selectedIn (writing.click "Select all")).2 wordedText
  let away := writing.click "Hide the keyboard"
  expect "the keyboard goes when it is asked to" (away.focus, away.shows "keys", away.text) (none, false, writing.text)
  let reader := introOnPhone { placed with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  let reader := reader.tap (inText reader 1 6) 2
  expect "who only reads can copy" ((reader.called "Copy").isSome, (reader.called "Cut").isSome, (reader.called "\\").isSome) (true, false, false)
  expect "no mistakes in the keys" (typed.browser.mistakes ++ cut.browser.mistakes ++ away.browser.mistakes ++ reader.browser.mistakes) #[]

/-- Fingers on the PDF. -/
def touchPdfTests : Check Unit := do
  let session := widen (phone.showTab "PDF")
  let words := inPdf session 1 6
  let double := (session.tap words 2).settle
  expect "two taps lead to the source" (double.workspace.tab, selectedIn double) (.source, some "d3", "words")
  check "without the keyboard" (double.focus != some "Source")
  let resting := (session.putDown words).pause
  let held := (resting.moveTo (inPdf session 1 13)).lift (inPdf session 1 13)
  expect "a finger that rests selects in the PDF" (resting.workspace.viewer.copied, held.workspace.viewer.copied) (some "words", some "words here")
  expect "and stays there" ((resting.lift words).settle.workspace.tab, held.settle.workspace.tab) (.pdf, .pdf)
  expect "what it has selected can be copied" ((session.called "Copy").isSome, (held.click "Copy").browser.clipboard) (false, some "words here")
  let writing := introOnPhone.tap (inText introOnPhone 1 6)
  let read := widen (writing.showTab "PDF")
  let read := read.tap (inPdf read 1 6)
  expect "a tap on the PDF puts the keyboard away" (writing.focus, read.focus) (some "Source", some "PDF")

  let viewer (session : Session) : Viewer := session.workspace.viewer
  let pane := pdfPane session
  let hold (session : Session) (kind : EventKind) (places : List (Float × Float)) : Session :=
    session.dispatch kind pane (.touch (places.toArray.mapIdx fun id (x, y) => { id, x := x + 5, y := y + 90, offsetX := x, offsetY := y }))
  let pinch (session : Session) (places : List (List (Float × Float))) : Session :=
    places.foldl (init := hold session .touchStart ((places.headD []).take 2)) fun session places => hold session .touchMove places
  let under (session : Session) (x y : Float) : Nat × Int × Int :=
    match (viewer session).pointAt ((viewer session).shown.left + x) ((viewer session).shown.top + y) with
    | some (page, x, y) => (page, x.round.toInt64.toInt, y.round.toInt64.toInt)
    | none => (9, 0, 0)
  let start : List (Float × Float) := [(200, 300), (300, 300)]
  let wide := pinch session [start, [(180, 300), (320, 300)], [(150, 300), (350, 300)], [(150, 320), (350, 320)]]
  check "two fingers belong to the page alone" wide.isPrevented
  expect "they make the pages larger" ((viewer wide).scale / (viewer session).scale * 100).round (200 / 140 * 100 : Float).round
  expect "and keep hold of what is between them" (under wide 250 320) (under session 250 300)
  let sizes (session : Session) : Nat × Nat := let picture := (viewer session).picture 0; (picture.width, picture.height)
  expect "the pages are stretched meanwhile" (sizes wide) (sizes session)
  let done := hold wide .touchEnd [(150, 320)]
  expect "and painted again after that" (sizes done).1 ((sizes session).1.toFloat * (viewer wide).scale / (viewer session).scale).round.toUInt64.toNat
  let scrolled := pinch session [start, [(200, 200), (304, 200)], [(200, 100), (296, 100)]]
  expect "side by side they only scroll" ((viewer scrolled).zoom, (viewer scrolled).shown.top) (.fit, 200)
  let small := pinch session [start, [(230, 300), (270, 300)], [(249, 300), (251, 300)], [(250, 300), (250, 300)]]
  expect "the pages do not get smaller without end" ((viewer small).scale * 7200 / 96).round 20
  let back := hold (pinch session [start, [(180, 300), (320, 300)], [(150, 300), (350, 300)], [(182, 300), (318, 300)]]) .touchEnd []
  expect "pages that nearly fit the width do so in the end" (viewer back).zoom .fit
  let one := (hold done .touchEnd []).pause
  expect "nothing is selected by that" (viewer one).copied none
  expect "no mistakes with fingers on the PDF" (double.browser.mistakes ++ held.browser.mistakes ++ wide.browser.mistakes ++ done.browser.mistakes) #[]

/-- In a narrow window what someone asks for comes to the front. -/
def narrowTouchTests : Check Unit := do
  let files := phone.showTab "Files"
  let lines := introOnPhone.showTab "Files"
  let lines := lines.dispatch .click ((lines.withClass "toc").getD 0) (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
  expect "a line of the outline leads to the source" (lines.workspace.tab, lines.focus) (.source, none)
  let failing := phone { placed with log := failingLog, pdf := none }
  let problems := (failing.showTab "PDF").click "Show the problems"
  expect "the problems show under the source" (problems.workspace.tab, problems.shows "log") (.source, true)
  let left := problems.click "Close"
  expect "and once they are gone, no keyboard comes up" (left.shows "log", left.focus) (false, none)
  let search := (phone.showTab "PDF").press "k" command
  let search := (search.fill "Go to a file or run a command" "Find in this").press "Enter"
  expect "a search in the source, too" (search.workspace.tab, search.focus) (.source, some "Find")
  expect "rows are high enough for a finger" (files.elements fun _ element => element.settings.contains ("~--row", "28px")).length 0
  check "and people in the project come without the keyboard" ((phone.click "Share").focus.isNone)
  let cover (session : Session) (covered : Float) : Session :=
    let session := { session with browser := { session.browser with other := #[] } }
    session.happen (.dom .resize NodeId.window NodeId.window (.view (windowOf 390 664 covered)))
  let reveals (session : Session) : Bool := session.browser.other.contains .revealFocus
  let covered := cover ((phone.click "Typeproof, all projects").settle.click "Account").settle 290
  expect "a keyboard does not hide the field that it came up for" (reveals covered, reveals (cover covered 0)) (true, false)
  let writing := introOnPhone.tap (inText introOnPhone 1 6)
  check "the source sees to that itself" !(reveals (cover writing 290))
  expect "no mistakes in a narrow window" (lines.browser.mistakes ++ problems.browser.mistakes ++ search.browser.mistakes) #[]

def touchTests : Check Unit := do
  touchTextTests
  composingKeyboardTests
  keyRowTests
  touchPdfTests
  narrowTouchTests

end WebTests
