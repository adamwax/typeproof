import Tests.Web.Selecting

/-! Looking for words in the PDF. -/

open Web

namespace WebTests

/-- What questions find in a text. -/
def questionTests : Check Unit := do
  let find (question : Question) (text : String) : List String :=
    (question.places text).toList.map fun (start, stop) => ((text.drop start).take (stop - start)).copy
  let cases : List (String × Question × String × List String) := [
    ("small letters stand for all", { query := "the" }, "The other THE", ["The", "the", "THE"]),
    ("unless capitals matter", { query := "The", matchCase := true }, "The other THE", ["The"]),
    ("parts of words do not have to count", { query := "the", wholeWord := true }, "The other the.", ["The", "the"]),
    ("accents do not matter", { query := "poincare" }, "Poincaré, Poincare\u0301.", ["Poincaré", "Poincare"]),
    ("also in the question", { query := "Éx", matchCase := true }, "Ex ex", ["Ex"]),
    ("nor does what a gap is made of", { query := "of the  page" }, "of\nthe\tpage of the page", ["of\nthe\tpage", "of the page"]),
    ("a word goes on after the hyphen at the end of a line", { query := "paragraph" }, "para-\u200Bgraph", ["para-\u200Bgraph"]),
    ("which can belong to it", { query := "well-known" }, "well-\u200Bknown", ["well-\u200Bknown"]),
    ("a hyphen elsewhere always does", { query := "wellknown" }, "well-known", []),
    ("a dash can be typed as a hyphen", { query := "17-19" }, "17–\u200B19", ["17–\u200B19"]),
    ("and quotes as they are on the keyboard", { query := "don't \"go\"" }, "don’t “go”", ["don’t “go”"]),
    ("some letters are two", { query := "strasse" }, "Straße", ["Straße"]),
    ("Hebrew points do not matter", { query := "ירושלים" }, "יְרוּשָׁלַיִם, ירושלים", ["יְרוּשָׁלַיִם", "ירושלים"]),
    ("nor do the signs that Hebrew has for quotes and hyphens", { query := "תנ\"ך בית-ספר" }, "תנ״ך בית־ספר", ["תנ״ך בית־ספר"]),
    ("nor the forms of an Arabic letter", { query := "الاسلامي" }, "الإسلامى الاســلَامي", ["الإسلامى", "الاســلَامي"]),
    ("nor what keeps two letters from joining", { query := "میشود ۱۲" }, "می‌شود 12", ["می‌شود 12"]),
    ("matches do not overlap", { query := "aa" }, "aaaaa", ["aa", "aa"]),
    ("nothing is found with nothing", { query := "" }, "abc", []),
    ("or with only an accent", { query := "\u0301" }, "abc", [])]
  for (name, question, text, expected) in cases do expect name (find question text) expected
  -- In plain words the search in the source finds the same.
  for round in [0:400] do
    let write (length : Nat) : Check String := do
      let mut text := ""
      for _ in [0:length] do
        let c ← pick #['a', 'A', 'b', '-', ' ', '1']
        unless c == ' ' && text.endsWith " " do text := text.push c
      return text
    let text ← write 60
    let question : Question := { query := ← write (← random 1 3), matchCase := (← random 0 1) == 0, wholeWord := (← random 0 1) == 0 }
    expect s!"both searches agree {round}" (question.places text) (Finder.search { toQuestion := question } text)

/-- Many pages, of which every fifth has a hare. -/
def hares : Book where
  sizes := Array.replicate 30 (612, 792)
  page index := {
    width := 612, height := 792
    text := #[setAt 50 100 s!"Page {index + 1} is", setAt 50 112 "a short page"] ++
      if index % 5 == 2 then #[setAt 50 600 "with a hare"] else #[] }

/-- Lets a search go on until it has looked through all pages. -/
def searched (viewer : Viewer) : Viewer := (List.range 100).foldl (fun viewer _ => doing viewer Viewer.lookOn) viewer

def viewerSearchTests : Check Unit := do
  let viewer := doing {} (Viewer.update (.scrolled (seen 0 736 900)))
  let viewer := doing viewer (Viewer.show_ "/a.pdf" hares)
  let tell (viewer : Viewer) (message : Search.Msg) : Viewer := doing viewer (Viewer.update (.find message))
  let type (viewer : Viewer) (query : String) : Viewer := tell viewer (.ask (.type query))
  let summary (viewer : Viewer) : String := (viewer.search.map (·.summary 30)).getD "closed"
  /- The page whose hare is chosen, if it is in view. -/
  let hare (viewer : Viewer) : Option Nat := do
    let (page, start, stop) ← (← viewer.search).range?
    let place ← viewer.places[page]?
    let ((_, y) :: _) ← (((viewer.textOf page).boxes #[(start, stop)])[0]?) | none
    let y := place.top + y * viewer.scale - viewer.shown.top
    guard (0 < y && y < 900)
    return page
  let first := type (tell viewer .open_) "hare"
  expect "one page is read at a time" (summary first, first.words.size) ("Searching…", 1)
  let soon := doing (doing first Viewer.lookOn) Viewer.lookOn
  expect "the first match shows as soon as it is found" (summary soon, hare soon) ("1…", some 2)
  let found := searched first
  expect "in the end all pages have been looked through" (summary found, hare found) ("1 of 6", some 2)
  let second := tell found .next
  expect "the next match comes into view" (summary second, hare second) ("2 of 6", some 7)
  expect "and the one before" (summary (tell second .previous), hare (tell second .previous)) ("1 of 6", some 2)
  expect "before the first comes the last" (summary (tell found .previous), hare (tell found .previous)) ("6 of 6", some 27)
  expect "after which it starts over" (summary (tell (tell found .previous) .next)) "1 of 6"
  let longer := type second "hares"
  expect "nothing is found that is not there" (summary longer, longer.shown.top) ("No matches", second.shown.top)
  expect "another letter does not lead away" (summary (type (type second "ha") "har")) "2 of 6"
  let elsewhere := doing found (Viewer.update (.scrolled (seen 13000 736 900)))
  let pressed := doing elsewhere (Viewer.update (.press (pointerAt elsewhere (markOf elsewhere 14 "short"))))
  expect "it goes on from where the pointer is pressed" (summary (tell pressed .next), summary (tell pressed .previous)) ("4 of 6", "3 of 6")
  let later := searched (type (tell { elsewhere with search := none } .open_) "hare")
  expect "and starts from what is in view" (summary later, hare later) ("4 of 6", some 17)
  let backwards := tell (doing first Viewer.lookOn) .previous
  expect "backwards it reads the last pages first" (summary (doing backwards Viewer.lookOn), hare (doing (doing backwards Viewer.lookOn) Viewer.lookOn))
    ("Searching…", some 27)

  let selected := select viewer (markOf viewer 1 "short") (markOf viewer 1 " page")
  expect "it starts with what is selected" (summary (searched (tell selected .open_))) "2 of 30"
  let closed := tell second .close
  expect "afterwards the match is selected" (closed.copied, summary closed) (some "hare", "closed")
  let again := doing { second with shown := { second.shown with top := 40 } } (Viewer.show_ "/b.pdf" hares)
  expect "in a new PDF it finds the same" (summary (searched again), (searched again).shown.top) ("2 of 6", 40)
  let shorter := searched (doing (tell found .previous) (Viewer.show_ "/b.pdf" { hares with sizes := Array.replicate 8 (612, 792) }))
  expect "also if that is shorter" ((shorter.search.map (·.summary 8)).getD "closed") "1 of 2"

/-- Searching with the keyboard in the whole page. -/
def pdfSearchTests : Check Unit := do
  let session := openThesis { thesis with pdf := some (paperWith [["Words on paper", "and a few more words"], ["The second page"]]) }
  let pane (session : Session) : NodeId := (session.elements fun _ element => element.settings.contains ("aria-label", "PDF")).headD 0
  let session := session.dispatch .resize (pane session) (.view {
    left := 0, top := 0, width := 636, height := 700, contentWidth := 636, contentHeight := 1300 })
  let rec look (session : Session) : Nat → Session
    | 0 => session
    | times + 1 => look (session.happen (.timer Alarm.lookOn.timer)) times
  let inPdf := session.dispatch .focus (pane session) .none
  let opened := inPdf.press "f" command
  let field := opened.called "Find in the PDF"
  expect "the PDF has a search of its own" (opened.browser.focused, opened.workspace.source.finder.isNone) (field, true)
  let opened := (opened.dispatch .blur (pane opened) .none).dispatch .focus (field.getD 0) .none
  let found := look (opened.fill "Find in the PDF" "words") 5
  check "it counts what it finds" (found.says "1 of 2") fun _ => found.words
  expect "and marks it" (found.elements fun _ element => ["found", "chosen"].any fun name => element.settings.contains ("class", name)).length 2
  check "Enter goes on" ((found.press "Enter").says "2 of 2")
  check "as in the source" ((found.press "g" command).says "2 of 2")
  let closed := (found.press "Enter").press "Escape"
  expect "Escape leads back to the PDF" (closed.browser.focused, closed.workspace.viewer.search.isNone) (some (pane closed), true)
  let copied := (closed.dispatch .focus (pane closed) .none).press "c" command
  expect "where the match can be copied" copied.browser.clipboard (some "words")
  let inSource := session.press "f" command
  expect "in the source nothing has changed" (inSource.browser.focused, inSource.workspace.viewer.search.isNone) (inSource.called "Find", true)
  expect "no mistakes while searching the PDF" (found.browser.mistakes ++ copied.browser.mistakes ++ inSource.browser.mistakes) #[]

def searchingTests : Check Unit := do
  questionTests
  viewerSearchTests
  pdfSearchTests

end WebTests
