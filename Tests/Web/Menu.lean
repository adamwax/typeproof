import Tests.Web.Selecting
import Tests.Web.Touch

/-! The browser's own menu, which only cuts, copies and pastes over a field. -/

open Web Collab

namespace WebTests

/-- A long line, one with wide letters, one with tabs, and a short one at the end. -/
private def various : String :=
  "First\n" ++ " ".intercalate ((List.range 90).map fun index => s!"word{index}") ++ "\nSome 漢字仮名 with é\n\tone\ttwo\nlast"

/-- The first file of the project in a view that is 60 cells wide. -/
private def showing (text : String) (backend : Backend := thesis) : Session :=
  let session := openThesis { backend with docs := backend.docs.insert "d1" (.ofText (.ofString text)) }
  session.dispatch .resize ((session.withClass "editor").getD 0) (.view {
    left := 0, top := 0, width := 504, height := 660, contentWidth := 504, contentHeight := 2000 })

/-- A point in the left half of the last letter of a word, or so many cells further to the right. -/
private def on (session : Session) (word : String) (beyond : Int := 0) : Pointer :=
  match session.workspace.source.shown? with
  | none => default
  | some { editor := { sheet, .. }, .. } =>
    let { row, cell, .. } := sheet.place (((sheet.buffer.toString.splitOn word).headD "").length + word.length)
    let cells := Float.ofInt (Frame.gutter sheet.lines.lineCount + cell - 1 + beyond) + 0.4
    { x := 0, y := 0, offsetX := cells * session.workspace.source.frame.cell, offsetY := (row * Frame.rowHeight + 9).toFloat, clicks := 1 }

private def paper (session : Session) : NodeId := (session.withClass "paper").getD 0

private def pressLeft (session : Session) (pointer : Pointer) : Session :=
  (session.dispatch .mouseDown (paper session) (.pointer { pointer with buttons := 1 })).dispatch .pointerUp (paper session) (.pointer pointer)

/-- Presses the other button, and lets the browser open its menu. -/
private def ask (session : Session) (pointer : Pointer) (button : Int := 2) (modifiers : Modifiers := {}) : Session :=
  let pointer := { pointer with button, modifiers }
  (session.dispatch .mouseDown (paper session) (.pointer pointer)).dispatch .contextMenu (paper session) (.pointer pointer)

/-- Selects from one word to the end of another. -/
private def between (session : Session) (first last : String) : Session :=
  (pressLeft session (on session first (1 - first.length))).dispatch .mouseDown (paper session)
    (.pointer { on session last 1 with buttons := 1, modifiers := { shift := true } })

private def field (session : Session) : NodeId := (session.called "Source").getD 0

/-- A length in a style, in cells. A letter is as high as one and two thirds of them. -/
private def lengthOf (session : Session) (node : NodeId) (name : String) : Float :=
  let written := (((session.browser.nodes[node]?).bind (·.settings.lookup s!"~{name}")).getD "").splitOn " " |> String.join
  let number (text : String) : Float := ((text.toInt?).map Float.ofInt).getD 0
  match ((written.dropPrefix "calc(").toString.dropSuffix "em)").toString.splitOn "ch-" with
  | [cells, letters] => number cells - number letters * 14 / 8.4
  | _ => number (written.dropEnd 2).copy / Frame.rowHeight.toFloat

/-- The word of the text area that a browser finds at a point of the page. -/
private def wordAt (session : Session) (pointer : Pointer) : String := Id.run do
  let node := field session
  let some around := (session.browser.nodes[node]?).bind (·.parent) | return "no field"
  unless ((session.browser.nodes[around]?).bind (·.settings.lookup "class")) == some "input-place asked" do return "not there"
  let row := pointer.offsetY / Frame.rowHeight.toFloat - lengthOf session around "top" - lengthOf session node "top"
  let gutter := (session.workspace.source.shown?.map (Frame.gutter ·.editor.sheet.lines.lineCount)).getD 0
  let place := pointer.offsetX / 8.4 - gutter.toFloat - lengthOf session node "left"
  let line := ((session.value node).splitOn "\n").getD row.floor.toUInt64.toNat ""
  let mut left := 0.0
  let mut word := ""
  let mut isPassed := false
  for c in line.toList do
    if c == ' ' || c == '\t' then
      if isPassed then return word
      word := ""
    else word := word.push c
    left := if c == '\t' then ((left / 4).floor + 1) * 4 else if c.toNat ≥ 0x3000 then left + 14 / 8.4 else left + 1
    isPassed := isPassed || place < left
  return word

/-- Goes on as if the browser had opened its menu. -/
private def wait (session : Session) : Session := session.happen (.timer Alarm.menu.timer)

/-- Has the browser select some of what the text area holds. -/
private def choose (session : Session) (start stop : Nat) : Session :=
  let session := { session with browser := { session.browser with selection := (start, stop) } }
  session.dispatch .select (field session) (.edit { value := session.value (field session), selectionStart := start, selectionStop := stop })

private def chooseWord (session : Session) (word : String) : Session :=
  let start := (((session.value (field session)).splitOn word).headD "").length
  choose session start (start + word.length)

private def chooseAll (session : Session) : Session := choose session 0 (session.value (field session)).length

private def selected (session : Session) : String := (selectedIn session).2

private def placingTests : Check Unit := do
  let session := showing various
  for word in ["First", "word0", "word9", "word31", "word89", "Some", "with", "one", "two", "last"] do
    let pointer := on session word
    expect s!"{word} is under the pointer in the text area, too" (wordAt (ask session pointer) pointer) word
    expect s!"also if {word} is selected, along with more" (wordAt (ask (between session word "last") pointer) pointer) word
  let below := { on session "last" with offsetY := 640 }
  expect "below the text, the caret goes to its end" (ask session below).text (various ++ "|")
  let asked := ask session (on session "word31")
  let isBack (session : Session) : Bool := !session.shows "asked"
  expect "it goes back once the menu is open, or with the next key or press"
    (isBack asked, [wait asked, asked.press "ArrowLeft", asked.dispatch .compositionStart (field asked) (.edit {}),
      pressLeft asked (on asked "with")].map isBack) (false, [true, true, true, true])
  let held := { on session "with" with button := 2 }
  let held := session.dispatch .mouseDown (paper session) (.pointer held)
  check "it stays for as long as the button is held" (!isBack held && !held.browser.timers.contains Alarm.menu.timer)
  let let_go := held.dispatch .pointerUp (paper held) (.pointer (on session "with"))
  check "since Windows opens the menu after that" (let_go.browser.timers.contains Alarm.menu.timer)
  expect "no mistakes with the place of the text area" (asked.browser.mistakes ++ let_go.browser.mistakes) #[]

private def askingTests : Check Unit := do
  let text := "Of all the words, some are chosen.\nOthers are not."
  let session := showing text
  let some_ := between session "words" "chosen"
  -- The browser of these tests is one on a Mac.
  let elsewhere (session : Session) : Session := { session with host.app.page := match session.host.app.page with
    | .workspace workspace => .workspace { workspace with source := { workspace.source with isMac := false } }
    | page => page }
  let withControl (session : Session) : Session := ask session (on session "some") 0 { control := true }
  let cases : List (String × Session × String × String) := [
    ("the caret goes where the pointer is", ask session (on session "some"), "", "Of all the words, som|e are chosen.\nOthers are not."),
    ("also if something else is selected", ask some_ (on session "Others"), "", "Of all the words, some are chosen.\nOther|s are not."),
    ("what is selected at the pointer stays", ask some_ (on session "some"), "words, some are chosen",
      "Of all the words, some are chosen|.\nOthers are not."),
    ("on a Mac also with Control", withControl some_, "words, some are chosen",
      "Of all the words, some are chosen|.\nOthers are not."),
    ("which is a press like any other elsewhere", withControl (elsewhere some_), "",
      "Of all the words, som|e are chosen.\nOthers are not.")]
  for (name, session, words, text) in cases do expect name (selected session, session.text) (words, text)
  expect "only one of the two asks for a menu" ([withControl some_, withControl (elsewhere some_)].map (·.shows "asked")) [true, false]
  let two := (pressLeft session (on session "all")).dispatch .mouseDown (paper session)
    (.pointer { on session "some" with buttons := 1, clicks := 2, modifiers := { alt := true } })
  let both := ask two (on session "some")
  expect "of several selections, the one at the pointer gets the menu, and the others stay"
    (selected both, (both.workspace.source.shown?.map (·.editor.selections.others.size)).getD 0) ("some", 1)
  expect "no mistakes with asking" (both.browser.mistakes ++ (withControl some_).browser.mistakes) #[]

private def choosingTests : Check Unit := do
  let text := "One line.\nAnother line.\n" ++ String.join (List.replicate 90 "More of it.\n")
  let session := showing text
  let asked := ask session (on session "Another")
  expect "the menu's “Select all” selects the whole file" (selected (chooseAll (wait asked))) text
  expect "and leaves the view where it is" (chooseAll (wait asked)).workspace.source.frame.top asked.workspace.source.frame.top
  let word := chooseWord asked "Another"
  expect "a Mac selects the word at the pointer" (selected word, session.value (field word) != "") ("Another", true)
  expect "but not another one" (selected (chooseWord asked "line")) ""
  let more := ask (between session "line" "Another") (on session "Another")
  let put := chooseWord more "Another"
  expect "nor one that is selected with more" (selected put, put.browser.selection) ("line.\nAnother", more.browser.selection)
  let first := ask (showing "word") (on (showing "word") "word")
  expect "a file of one word is still one of its words" (selected (chooseAll first)) "word"
  let typed := session.write "Now a"
  let steps (session : Session) (kinds : List String) : Session := kinds.foldl (init := session) fun session intent =>
    { session with browser := session.browser.set (field session) ".value" "?" }.dispatch .input (field session) (.edit { intent, value := "?" })
  let undone := steps typed ["historyUndo", "historyUndo"]
  let redone := steps undone ["historyRedo", "historyRedo"]
  expect "its “Undo” and “Redo” do what the keys do" (undone.text, redone.text) (((typed.press "z" command).press "z" command).text, typed.text)
  expect "and the text area holds what is there then" (undone.value (field undone), redone.value (field redone)) ("One line.", "Now aOne line.")
  expect "no mistakes with choosing" (word.browser.mistakes ++ put.browser.mistakes ++ redone.browser.mistakes) #[]

private def windowTests : Check Unit := do
  let long := String.join ((List.range 3000).map fun index => s!"{index} ")
  let sheet := Sheet.ofBuffer (.ofString long) .tex 60
  for (start, stop) in [(0, 0), (5000, 5000), (100, 3000), (300, 9000), (0, long.length)] do
    let window := InputWindow.ofSheet sheet { anchor := start, head := stop }
    let isShort := stop - start ≤ InputWindow.longest
    let places := (List.range (window.stop + window.after.length + 1 - window.start)).map (window.start + ·)
    let shown := if isShort then places else places.filter fun place => place ≤ start + InputWindow.reach || stop - InputWindow.reach ≤ place
    check s!"places from {start} to {stop} lead into the text area and back"
      (shown.all fun place => window.positionOf (window.offsetOf place) == place)
    check s!"and none leads out of it" (places.all fun place => window.offsetOf place ≤ window.value.length)

/-- The menu on selected words of the PDF. -/
private def paperTests : Check Unit := do
  let session := openThesis { thesis with pdf := some (paperWith [["Words on paper", "and a few more"], ["The second page"]]) }
  let node (session : Session) (label : String) : NodeId := (session.called label).getD 0
  let session := session.dispatch .resize (node session "PDF") (.view {
    left := 0, top := 0, width := 636, height := 700, contentWidth := 636, contentHeight := 1300 })
  let tell (session : Session) (kind : EventKind) (pointer : Pointer) : Session :=
    session.dispatch kind ((session.withClass "pages").getD 0) (.pointer pointer)
  let at_ (line letter : Nat) : Pointer := { (inPdf session line letter).pointed with buttons := 1 }
  let selected := tell (tell (tell session .mouseDown (at_ 0 9)) .pointerMove (at_ 1 5)) .pointerUp (at_ 1 5)
  let selected := selected.dispatch .focus (node selected "PDF") .none
  let ask (session : Session) (pointer : Pointer) (button : Int := 2) (modifiers : Modifiers := {}) : Session :=
    tell session .mouseDown { pointer with button, modifiers }
  let asked := ask selected (at_ 0 11)
  let field := node asked "Selected words"
  expect "a field with the selected words is under the pointer" (asked.value field, asked.browser.selection, asked.browser.focused)
    ("paper\nand a", (0, 11), some field)
  let copied := asked.dispatch .copy field .none
  expect "from which they are copied" copied.browser.clipboard (some "paper\nand a")
  expect "then the PDF has the keyboard again" (copied.browser.focused, copied.shows "word-field") (some (node copied "PDF"), false)
  let given := asked.press "Escape"
  expect "also with the next key" (given.browser.focused, given.shows "word-field") (some (node given "PDF"), false)
  for (name, session) in [("other words", ask selected (at_ 0 1)), ("nothing selected", ask session (at_ 0 11)),
      ("the edge of the page", ask selected { at_ 0 11 with offsetX := 20 })] do
    expect s!"on {name} there is none" (session.shows "word-field") false
  expect "what is selected stays then" (((ask selected (at_ 0 1)).press "c" command).browser.clipboard) (some "paper\nand a")
  expect "no mistakes with the menu of the PDF" (copied.browser.mistakes ++ given.browser.mistakes) #[]

def browserMenuTests : Check Unit := do
  placingTests
  askingTests
  choosingTests
  windowTests
  paperTests

end WebTests
