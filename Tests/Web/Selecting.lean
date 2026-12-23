import Tests.PdfFile
import Tests.Web.Client
import Tests.Web.PageText
import Tests.Web.Viewer

/-! Selecting and copying text in the PDF. -/

open Web

namespace WebTests

/-- Some pages with words on them. -/
def lettered (count : Nat := 3) : Book where
  sizes := Array.replicate count (612, 792)
  page index := {
    width := 612, height := 792
    text := if count ≤ index then #[]
      else if index == 0 then setLines 50 100 wordy ++ setLines 50 160 ["The next paragraph is a short one."]
      else #[setAt 50 100 s!"Page {index + 1} is", setAt 50 112 "a short page"] }

/-- A point of a page, in points. -/
abbrev Mark := Nat × Float × Float

/-- The place of the first letter of some words, a little inside it. -/
def markOf (viewer : Viewer) (page : Nat) (words : String) (share : Float := 0.2) : Mark := Id.run do
  let text := viewer.textOf page
  let position := ((text.text.splitOn words).headD "").length
  for line in text.lines do
    for piece in line.pieces do
      if piece.start ≤ position && position < piece.stop then return (page, pointIn line piece (position - piece.start) share)
  return default

def pointerAt (viewer : Viewer) : Mark → (clicks : Nat := 1) → (isExtending : Bool := false) → Pointer
  | (page, x, y), clicks, shift =>
    let place := viewer.places.getD page default
    let (x, y) := (place.left + x * viewer.scale, place.top + y * viewer.scale)
    { x := x - viewer.shown.left, y := y - viewer.shown.top, offsetX := x, offsetY := y, clicks, buttons := 1, modifiers := { shift } }

/-- Holds the pointer down at one place and lets go of it at another, after which the view is at `top`. -/
def select (viewer : Viewer) (start stop : Mark) (clicks : Nat := 1) (isExtending : Bool := false) (top : Float := 0) : Viewer :=
  let viewer := doing viewer (Viewer.update (.press (pointerAt viewer start clicks isExtending)))
  let viewer := doing viewer (Viewer.update (.scrolled (seen top 736 900)))
  let viewer := doing viewer (Viewer.update (.drag (pointerAt viewer stop)))
  doing viewer (Viewer.update .release)

def viewerSelectionTests : Check Unit := do
  let viewer := doing {} (Viewer.update (.scrolled (seen 0 736 900)))
  let viewer := doing viewer (Viewer.show_ "/a.pdf" (lettered))
  let mark := markOf viewer
  let click (viewer : Viewer) (place : Mark) (clicks : Nat := 1) (shift : Bool := false) : Viewer := select viewer place place clicks shift
  let (page, x, y) := mark 0 "another"
  let cases : List (String × Viewer × Option String) := [
    ("a drag selects from one letter to another", select viewer (mark 0 "long as") (mark 0 " they"), some "long as one another, because"),
    ("also backwards", select viewer (mark 0 " they") (mark 0 "long as"), some "long as one another, because"),
    ("and on to the next page", select viewer (mark 0 "a short one") (mark 1 " is"), some "a short one.\nPage 2"),
    ("over all of one between", select viewer (mark 0 "one.") (mark 2 " 3") (top := 1500), some "one.\nPage 2 is\na short page\nPage"),
    ("a click selects nothing", click viewer (mark 0 "another"), none),
    ("nor does a hand that is not quite steady", select viewer (page, x, y) (page, x + 2, y + 1), none),
    ("a double click selects a word", click viewer (mark 0 "other") 2, some "another"),
    ("which a drag goes on from word by word", select viewer (mark 0 "other") (mark 0 "ng as") 2, some "long as one another"),
    ("three clicks select a paragraph", click viewer (mark 0 "another") 3, some wordyText),
    ("a click with Shift selects up to there", click (click viewer (mark 0 "long as")) (mark 0 " one") 1 true, some "long as"),
    ("also what comes before", click (click viewer (mark 0 " one")) (mark 0 "long as") 1 true, some "long as"),
    ("and keeps the word it starts from", click (click viewer (mark 0 "other") 2) (mark 0 "as one") 1 true, some "as one another"),
    ("without a start it is a click", click viewer (mark 0 "long as") 1 true, none),
    ("everything can be selected", doing viewer Viewer.selectAll,
      some s!"{wordyText}\nThe next paragraph is a short one.\nPage 2 is\na short page\nPage 3 is\na short page"),
    ("and let go", doing (doing viewer Viewer.selectAll) (Viewer.update .unselect), none)]
  for (name, viewer, expected) in cases do expect name viewer.copied expected

  let selected := select viewer (mark 0 "long as") (mark 0 " one")
  let changed : Book := { lettered with page := fun _ => lettered.page 1 }
  let after (viewer : Viewer) (book : Book) : Option String := (doing viewer (Viewer.show_ "/b.pdf" book)).copied
  expect "what is selected stays selected in the next PDF" (after selected lettered, after selected (lettered 1)) (some "long as", some "long as")
  expect "if it is still there" (after selected changed, after (select viewer (mark 1 "Page") (mark 1 " is")) (lettered 1)) (none, none)

  let hold (viewer : Viewer) (start : Mark) (x y : Float) : Viewer :=
    let viewer := doing viewer (Viewer.update (.press (pointerAt viewer start)))
    let offset := y + viewer.shown.top
    let viewer := doing viewer (Viewer.update (.drag { x, y, offsetX := x, offsetY := offset, buttons := 1 }))
    (List.range 400).foldl (init := viewer) fun viewer _ => doing viewer Viewer.keepScrolling
  let held := hold viewer (mark 0 "a short one") 700 898
  expect "a drag at the end of the view scrolls on" held.shown.top (Viewer.contentHeight viewer.places - 900)
  expect "and selects what comes into view" held.copied (some "a short one.\nPage 2 is\na short page\nPage 3 is\na short page")
  let back := hold (doing held (Viewer.update .release)) (mark 2 "short") 20 (-20)
  expect "also up to the start" (back.shown.top, back.copied)
    (0, some s!"{wordyText}\nThe next paragraph is a short one.\nPage 2 is\na short page\nPage 3 is\na ")
  let resting := doing (doing viewer (Viewer.update .release)) Viewer.keepScrolling
  expect "and stops when the pointer is let go" resting.shown.top 0

/-- A PDF with these lines on its pages, in letters that are half as wide as they are high. Spaces can have another width, in
thousandths of the height. -/
def paperWith (pages : List (List String)) (space : Nat := 500) : ByteArray :=
  let widths := " ".intercalate (toString space :: List.replicate 223 "500")
  let font := s!"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /FirstChar 32 /LastChar 255 /Widths [{widths}] >>"
  let page (lines : List String) : String × String :=
    let shown := String.join (lines.map fun line => s!"({line}) Tj T* ")
    (s!"BT /F 10 Tf 14 TL 50 250 Td {shown}ET", s!"/Resources << /Font << /F {font} >> >>")
  Tests.fileOf (Tests.book (pages.map page).toArray)

/-- Selecting with the mouse and the keyboard in the whole page. -/
def pdfPaneTests : Check Unit := do
  let pdf := paperWith [["Words on paper", "and a few more"], ["The second page"]]
  let session := openThesis { thesis with pdf := some pdf }
  let node (session : Session) (isIt : List (String × String) → Bool) : NodeId :=
    (session.elements fun _ element => isIt element.settings).headD 0
  let pane (session : Session) : NodeId := node session (·.contains ("aria-label", "PDF"))
  let session := session.dispatch .resize (pane session) (.view {
    left := 0, top := 0, width := 636, height := 700, contentWidth := 636, contentHeight := 1300 })
  let tell (session : Session) (kind : EventKind) (pointer : Pointer) : Session :=
    session.dispatch kind (node session fun settings => ((settings.lookup "class").getD "").startsWith "pages") (.pointer pointer)
  -- A page is 600 pixels wide, twice as many as it has points, and 18 from the corner of the view.
  let at_ (line letter : Nat) : Pointer :=
    let (x, y) := (18 + 2 * (50 + 5 * letter.toFloat + 1), 18 + 2 * (48 + 14 * line.toFloat))
    { x, y, offsetX := x, offsetY := y, clicks := 1, buttons := 1 }
  let selected := tell (tell (tell session .mouseDown (at_ 0 9)) .pointerMove (at_ 1 5)) .pointerUp (at_ 1 5)
  let selected := selected.dispatch .focus (pane selected) .none
  expect "the PDF has the keyboard while text is selected in it" selected.browser.focused (some (pane selected))
  expect "what is selected is marked" (selected.elements fun _ element => element.settings.contains ("class", "selected")).length 1
  expect "and copied with the keyboard" (selected.press "c" command).browser.clipboard (some "paper\nand a")
  let again := (selected.click "Compile").settle
  expect "it is still selected after a compile" (again.press "c" command).browser.clipboard (some "paper\nand a")
  let everything := (selected.press "a" command).press "c" command
  expect "everything can be selected" everything.browser.clipboard (some "Words on paper\nand a few more\nThe second page")
  let let_go := selected.press "Escape"
  expect "Escape lets go of it" ((let_go.press "c" command).browser.clipboard, let_go.workspace.viewer.passage?) (none, none)
  expect "keys do not reach the source" ((selected.press "x").text, selected.stored "d1") (session.text, mainText)
  let source := selected.dispatch .blur (pane selected) .none
  expect "in which they mean what they did" (source.press "c" command).browser.clipboard none
  expect "no mistakes in the PDF" (everything.browser.mistakes ++ again.browser.mistakes ++ let_go.browser.mistakes) #[]

def selectingTests : Check Unit := do
  viewerSelectionTests
  pdfPaneTests

end WebTests
