import Tests.Web.Places
import Tests.Web.Searching

/-! Pages that are newer than the PDF, which the server makes while people type. -/

open Collab Web
open Pdf (Sources)

namespace WebTests

/-- Where things in a text are after it has changed. -/
def movesTests : Check Unit := do
  let mark (text : String) : String × Nat × Nat := match text.splitOn "|" with
    | [before, within, after] => (before ++ within ++ after, before.length, before.length + within.length)
    | _ => (text, 0, 0)
  let cases := [
    ("what comes before stays", "a |word| here", "a |word| there and here"),
    ("what comes after moves along", "a |word|", "a new |word|"),
    ("a word keeps its place when the lines end elsewhere", "one two\n|three| four", "one new\ntwo |three|\nfour"),
    ("also behind a hyphen", "one another\n|three| four", s!"one new an-{PageText.wordBreak}other |three|\nfour"),
    ("one that is changed is still selected", "a |word| here", "a |wooord| here"),
    ("without what comes right behind it", "a |word| here", "a |word|s here")]
  for (name, before, after) in cases do
    let ((old, start, stop), (new, start', stop')) := (mark before, mark after)
    let moves := Moves.between old new
    expect name (moves.start start, moves.stop stop) (start', stop')
  for round in [0:400] do
    /- Words of a letter each, with the ends of lines anywhere. -/
    let write (words : List Char) : Check String := do
      let mut text := ""
      for word in words do
        text := text ++ "".pushn word 3 ++ (← pick #[" ", " ", "\n", s!"-{PageText.wordBreak}"])
      return text
    let words := "abcdefghijkl".toList.take (← random 1 12)
    let (one, other) := (← random 0 words.length, ← random 0 words.length)
    let (before, after) := (words.take (min one other), words.drop (max one other))
    let (old, new) := (← write words, ← write (before ++ "xyz".toList.take (← random 0 3) ++ after))
    let moves := Moves.between old new
    let places := (List.range (old.length + 1)).map fun place => (moves.start place, moves.stop place)
    check s!"places stay in order {round}" ((places.zip (places.drop 1)).all fun (one, next) => one.1 ≤ next.1 && one.2 ≤ next.2)
    check s!"and within the text {round}" (places.all fun (start, stop) => start ≤ new.length && stop ≤ new.length)
    let place (text : String) (word : Char) : Nat := (text.toList.takeWhile (· != word)).length
    for word in words do
      let (start, stop) := (moves.start (place old word), moves.stop (place old word + 3))
      if before.contains word || after.contains word then
        expect s!"a word that stays is found again {round}" (start, stop) (place new word, place new word + 3)
      else check s!"nothing is left of one that is gone {round}" (stop ≤ start)

/-- A page of its own, with lines 12 points below each other. -/
def pageWith (lines : List String) (height : Float := 792) : NewPage where
  pdf := "/a.pdf"
  book := {
    sizes := #[(612, height)]
    page _ := {
      width := 612, height
      text := (lines.zipIdx.map fun (line, index) => setAt 50 (100 + 12 * index.toFloat) line).toArray
      -- Something to paint that depends on the lines.
      commands := (lines.map fun line => .fill #[.move 50 line.length.toFloat] .nonzero (.solid {})).toArray } }

/-- A newer page takes the place of an older one, and nothing else changes. -/
def renewTests : Check Unit := do
  let viewer := doing {} (Viewer.update (.scrolled (seen 0 736 900)))
  let viewer := doing viewer (Viewer.show_ "/a.pdf" lettered)
  let renew (viewer : Viewer) (index : Nat) (page : NewPage) : Viewer := doing viewer (Viewer.renew index page)
  let all (viewer : Viewer) : Option String := (doing viewer Viewer.selectAll).copied
  let words := pageWith ["Page 2 is", "a quite short page"]
  expect "a newer page is shown" (all (renew viewer 1 words))
    (some s!"{wordyText}\nThe next paragraph is a short one.\nPage 2 is\na quite short page\nPage 3 is\na short page")
  let editions (viewer : Viewer) : List Nat := (List.range 3).map viewer.editionOf
  let twice := renew (renew viewer 1 words) 1 words
  expect "only that one is painted, and not again if it looks the same" (editions twice) [1, 2, 2]
  let longer := renew viewer 3 (pageWith ["Page 4 is new"])
  check "one behind the last page is added" ((all longer).any (·.endsWith "a short page\nPage 4 is new"))
  let late := renew viewer 4 (pageWith ["Page 5 is new"])
  expect "but not if there is one missing before it" (all late) (all viewer)
  check "which may still come" ((all (renew late 3 (pageWith ["Page 4 is new"]))).any (·.endsWith "Page 4 is new\nPage 5 is new"))

  let selected := select viewer (markOf viewer 1 "short") (markOf viewer 1 " page")
  expect "what is selected on it stays selected" (renew selected 1 words).copied (some "short")
  expect "also on another page" (renew selected 0 words).copied (some "short")
  expect "unless it is gone" (renew selected 1 (pageWith ["Page 2 is", "a page"])).selected none
  let clicked := doing viewer (Viewer.update (.press (pointerAt viewer (markOf viewer 1 "short"))))
  expect "Shift still selects from where the pointer was pressed" (select (renew clicked 1 words)
    (markOf (renew clicked 1 words) 1 "short") (markOf (renew clicked 1 words) 1 "page") (isExtending := true)).copied (some "short ")

  let below := doing viewer (Viewer.update (.scrolled (seen 1000 736 900)))
  let under (viewer : Viewer) : Option (Nat × Float × Float) := under viewer 368 450
  let taller := renew below 0 (pageWith ["Tall"] 1000)
  check "a taller page before the one in view does not move that" (taller.shown.top > 1000 && match under below, under taller with
    | some (page, x, y), some (page', x', y') => page == page' && near x x' 1 && near y y' 1
    | _, _ => false)
  check "if nothing moves, the browser is left alone" (!(Viewer.renew 1 words below #[]).2.any (· matches .scroll .. | .scrollBy ..))

  let found := searched (doing (doing viewer (Viewer.update (.find .open_))) (Viewer.update (.find (.ask (.type "short")))))
  let summary (viewer : Viewer) : String := ((searched viewer).search.map (·.summary viewer.book.sizes.size)).getD "closed"
  let second := doing found (Viewer.update (.find .next))
  expect "a search counts what is on it" (summary found, summary second, summary (renew second 0 words)) ("1 of 3", "2 of 3", "2 of 3")
  expect "and stays with its match" ((renew second 1 (pageWith ["A short one", "Page 2 is", "a short page"])).search.bind (·.chosen)) (some (1, 1))
  expect "or goes to the next one if that is gone" (summary (renew second 1 (pageWith ["Page 2"]))) "2 of 2"
  expect "it looks through a page that is added" (summary (renew second 3 (pageWith ["Page 4 is short"]))) "2 of 4"
  let show_ (viewer : Viewer) (address : String) (lines : List String) : Viewer := searched <| doing viewer <|
    Viewer.show_ address { lettered with page := fun index => if index == 1 then (pageWith lines).book.page 0 else lettered.page index }
  let whole := show_ second "/b.pdf" ["One that is short", "and a short page"]
  expect "it goes on with the same match in a whole PDF, too"
    (summary whole, summary (show_ whole "/c.pdf" ["It is short", "and a short page"])) ("3 of 4", "3 of 4")

def pdfAt (name : String) (kind : String := "pdf") : String := s!"/api/projects/p1/pdfs/{name}.{kind}"

/-- What the PDF on screen says. -/
def pdfText (session : Session) : String := ((doing session.workspace.viewer Viewer.selectAll).copied).getD ""

/-- The server has a page in a PDF of its own. The first and the last numbers are where its words are in the introduction. -/
def withPage (session : Session) (name : String) (lines : List String) (sources : Option Sources := none) : Session :=
  { session with backend := { session.backend with lone := (name, some (paperWith [lines]), sources) :: session.backend.lone } }

/-- What the page is like once everything has arrived but the answers for these addresses. -/
def without (addresses : List String) (session : Session) : Session := go 60 session
where
  isHeld : Command → Bool
    | .fetch _ _ url _ _ => addresses.contains url
    | _ => false
  go : Nat → Session → Session
    | 0, session => session
    | fuel + 1, session =>
      match session.outgoing.filter (!isHeld ·), session.incoming with
      | command :: rest, _ =>
        let served := { session with outgoing := [command] }.serve
        go fuel { served with outgoing := session.outgoing.filter isHeld ++ rest ++ served.outgoing }
      | [], _ :: _ => go fuel session.hear
      | [], [] => session

/-- Pages that arrive while someone types. -/
def newPageTests : Check Unit := do
  let session := widen (openThesis placed)
  let asked (session : Session) (count : Nat) : List String := (session.backend.requests.take count).reverse
  let one := withPage (withPage session "a" ["1 Intro", "Some new words here."]) "b" ["1 Intro", "Some newer words here."]
  let told := (one.announce (.page (pdfAt "0") 1 (pdfAt "a") (pdfAt "0"))).hear
  let half := told.serve.hear
  expect "a page waits until it is known where everything on it comes from" (pdfText half) (pdfText session)
  expect "then it is there" (pdfText half.settle) "1 Intro\nSome new words here.\nTheorem 1"
  let more := (((half.announce (.page (pdfAt "0") 1 (pdfAt "gone") (pdfAt "0"))).announce
    (.page (pdfAt "0") 1 (pdfAt "b") (pdfAt "0"))).hear).hear.settle
  expect "one that is older by now is left out" (pdfText more, asked more 4)
    ("1 Intro\nSome newer words here.\nTheorem 1", [pdfAt "a", pdfAt "a" "sources", pdfAt "b", pdfAt "b" "sources"].map ("GET " ++ ·))
  let lost := (session.announce (.page (pdfAt "0") 1 (pdfAt "gone") (pdfAt "0"))).settle
  expect "one that is gone changes nothing" (pdfText lost, lost.host.app.notice) (pdfText session, none)

  let long := widen (openThesis { placed with pdf := some (paperWith (List.replicate 6 ["Some words"])), sources := none })
  let far := ((withPage long "a" ["The end"]).announce (.page (pdfAt "0") 6 (pdfAt "a") (pdfAt "0"))).settle
  expect "a page that nobody can see is not fetched" (asked far 1) (asked long 1)
  let down := (far.dispatch .scroll (pdfPane far) (.view {
    left := 0, top := 2900, width := 636, height := 700, contentWidth := 636, contentHeight := 3700 })).settle
  check "until somebody comes there" ((pdfText down).endsWith "Some words\nThe end")

  /- The next PDF is already older than the text when it comes. -/
  let next := { session.backend with pdf := some (paperWith [["1 Intro", "Some other words here."], ["Theorem 2"]]) }
  let typed := { more with backend := { next with lone := ("c", some (paperWith [["1 Intro", "Some other newest words here."]]), none) :: more.backend.lone } }
  let both := (((typed.announce (.page (pdfAt "1") 1 (pdfAt "c") (pdfAt "1"))).announce (.pages (pdfAt "1") false)).hear).hear
  let waiting := without [pdfAt "c", pdfAt "c" "sources"] both
  expect "a PDF waits for the page that is newer" (pdfText waiting, waiting.workspace.viewer.address) (pdfText more, pdfAt "0")
  expect "and comes with it" (pdfText waiting.settle, waiting.settle.workspace.viewer.address)
    ("1 Intro\nSome other newest words here.\nTheorem 2", pdfAt "1")
  let early := without [pdfAt "1"] both
  expect "a page does not wait for its PDF" (pdfText early) "1 Intro\nSome other newest words here.\nTheorem 1"
  let failed := { waiting with backend := { waiting.backend with lone := [] } }.settle
  expect "one that is gone keeps no PDF waiting" (pdfText failed) "1 Intro\nSome other words here.\nTheorem 2"
  let after := ((waiting.settle.announce (.pages (pdfAt "2") false)).settle)
  expect "the PDF after that has everything" (pdfText after) "1 Intro\nSome other words here.\nTheorem 2"
  let draft := ((typed.announce (.pages (pdfAt "d") true)).announce (.page (pdfAt "d") 1 (pdfAt "c") (pdfAt "d"))).settle
  expect "a page can belong to a draft, which is not shown" (pdfText draft, draft.workspace.viewer.address)
    ("1 Intro\nSome other newest words here.\nTheorem 1", pdfAt "0")
  expect "no mistakes with new pages" (more.browser.mistakes ++ down.browser.mistakes ++ after.browser.mistakes ++ draft.browser.mistakes) #[]

/-- Between the source and pages that were made from several revisions of it. -/
def newPlaceTests : Check Unit := do
  let grace (session : Session) (doc : DocId) (op : Op) : Session := (session.remote "grace" doc op).settle
  let draft (session : Session) (doc : DocId) : Session := grace session doc [.insert "% Draft\n"]
  let session := grace (draft (widen (openThesis placed)) "d1") "d3" [.retain 21, .insert "new "]
  let session := withPage session "a" ["1 Intro", "Some new words here."] <| some {
    files := #[{ name := "d1", revision := 1 }, { name := "d3", revision := 1 }]
    pages := #[pageOf (made 1 0 "1 " ++ following 1 9 "Intro" ++ following 1 16 "Some new words here.")] }
  let session := draft (draft (session.announce (.page (pdfAt "0") 1 (pdfAt "a") (pdfAt "0"))).settle "d3") "d1"
  let source := (clickOn session 0 1 6 2).settle
  expect "a double click on a new word leads to it" (selectedIn source) (some "d3", "new")
  let main := (clickOn session 1 0 2 2).settle
  expect "and on an older page to what that was made from" (selectedIn main) (some "d1", "\\input")
  let across (session : Session) (before : String) : Session :=
    (toPdfTests.doing' session before).press "Enter" { command := true, shift := true }
  let shown (session : Session) : Option String := session.workspace.viewer.copied
  expect "a new word is shown in the PDF" (shown (across source "Some ne").settle) (some "new")
  expect "and so is what is only on an older page" (shown (across main "\\inp").settle) (some "Theorem 1")
  let crossed := (across main "\\inp").serve
  check "the server is asked about both" (!crossed.outgoing.isEmpty)
  expect "someone can change the file meanwhile" (shown (draft crossed "d1")) (some "Theorem 1")
  let bare := widen (openThesis { placed with sources := none })
  let bare := { bare with backend := { bare.backend with lone := session.backend.lone } }
  let bare := (bare.announce (.page (pdfAt "0") 1 (pdfAt "a") (pdfAt "0"))).settle
  expect "a new page has places even if the PDF has none" (selectedIn (clickOn bare 0 1 5 2).settle).1 (some "d3")
  expect "no mistakes between the source and new pages" (source.browser.mistakes ++ main.browser.mistakes ++ crossed.settle.browser.mistakes) #[]

/-- A document whose pages say which version they are, and all show one figure, which has versions of its own. A page by itself leaves
out the data of the figure. -/
def figured (versions : Array Nat) (figure : Nat) (isApart : Bool := false) : ByteArray :=
  let font := "/Resources << /Font << /F << /Type /Font /Subtype /Type1 /BaseFont /Courier >> >>"
  let words (height : Nat) (text : String) : String := s!"BT /F 10 Tf 50 {height} Td ({text}) Tj ET"
  let data := (words 100 s!"Figure {figure}").toUTF8
  let form := s!"/Subtype /Form /BBox [0 0 300 300] {font} >>"
  Tests.fileOf <| (Tests.book (versions.map fun version => (words 250 s!"Version {version}" ++ " /Figure Do", s!"{font} /XObject << /Figure 5 0 R >> >>"))).push <|
    if isApart then Tests.stream 5 s!"{form} /Same {hash data}" .empty else Tests.stream 5 form data

/-- A page says that something is missing on it. Here that is a pattern of very small tiles, which would take too long to paint. -/
def noticeTests : Check Unit := do
  let paper (tile : Nat) : ByteArray :=
    let pattern := Tests.stream 5 s!"/PatternType 1 /PaintType 1 /TilingType 1 /BBox [0 0 {tile} {tile}] /XStep {tile} /YStep {tile}" "0 0 1 1 re f".toUTF8
    Tests.fileOf ((Tests.book #[("/Pattern cs /P scn 0 0 300 300 re f", "/Resources << /Pattern << /P 5 0 R >> >>"), ("", "")]).push pattern)
  let isTold (tile : Nat) : Bool := (widen (openThesis { thesis with pdf := some (paper tile) })).says "Part of this page is missing"
  expect "a page says so if something is missing on it, and only then" (isTold 30, isTold 1) (false, true)

/-- The server has one more PDF. -/
def withPdf (session : Session) (name : String) (pdf : ByteArray) : Session :=
  { session with backend := { session.backend with lone := (name, some pdf, none) :: session.backend.lone } }

/-- What the pages say that `figured` makes: their versions, each with that of the figure. -/
def versionsOf (session : Session) : Array (Nat × Nat) :=
  let { viewer, .. } := session.workspace
  (Array.range viewer.book.sizes.size).map fun page =>
    let numbers := (((viewer.textOf page).text.splitOn "\n").flatMap (·.splitOn " ")).filterMap (·.toNat?)
    (numbers.getD 0 0, numbers.getD 1 0)

/-- Pages that leave out data which a whole PDF has. -/
def sharingTests : Check Unit := do
  let session := widen (openThesis { thesis with pdf := some (figured #[0, 0] 0) })
  let tell (session : Session) (pdf page source : String) : Session := session.announce (.page (pdfAt pdf) 1 (pdfAt page) (pdfAt source))
  let told (session : Session) (pdf : String) : Session := session.announce (.pages (pdfAt pdf) false)
  let asked (session : Session) (address : String) : Nat := (session.backend.requests.filter (· == s!"GET {address}")).length
  let same := (tell (withPdf session "a" (figured #[1] 0 true)) "0" "a" "0").settle
  expect "what the PDF on screen has comes from there" (versionsOf same, asked same (pdfAt "0")) (#[(1, 0), (0, 0)], 1)

  /- A new figure is in the next PDF. The page is made after that, and comes first. -/
  let next := withPdf (withPdf same "b" (figured #[2] 1 true)) "1" (figured #[1, 0] 1)
  let waiting := without [pdfAt "1"] (told (tell next "1" "b" "1") "1")
  expect "a page waits for a PDF that has what it lacks" (versionsOf waiting) (versionsOf same)
  expect "both come together" (versionsOf waiting.settle, asked waiting.settle (pdfAt "1")) (#[(2, 1), (0, 1)], 1)
  let gone := { waiting with backend := { waiting.backend with lone := waiting.backend.lone.filter (·.1 != "1"), pdf := none } }.settle
  expect "without it, the page is left out" (versionsOf gone, gone.browser.mistakes) (versionsOf same, #[])

  /- People do not hear of a PDF with new errors, but pages can take data from it. -/
  let hidden := withPdf (withPdf next "c" (figured #[3] 1 true)) "d" (figured #[4] 1 true)
  let first := (tell hidden "0" "c" "1").settle
  let second := (tell first "0" "d" "1").settle
  expect "a page can take data from a PDF that nobody has been told of" (versionsOf first, first.workspace.viewer.address) (#[(3, 1), (0, 0)], pdfAt "0")
  expect "which is only fetched once" (versionsOf second, asked second (pdfAt "1")) (#[(4, 1), (0, 0)], 1)

  /- One PDF is on its way when the page comes that waits for the next one. -/
  let late := without [pdfAt "1", pdfAt "2"] <| told (told (withPdf next "2" (figured #[2, 0] 2)) "1") "2"
  let crossed := tell (withPdf late "e" (figured #[5] 2 true)) "2" "e" "2"
  expect "a PDF that waits for a page does not keep that from its data" (versionsOf crossed.settle, asked crossed.settle (pdfAt "2"))
    (#[(5, 2), (0, 2)], 1)
  expect "no mistakes with shared data" (waiting.settle.browser.mistakes ++ second.browser.mistakes ++ crossed.settle.browser.mistakes) #[]

/-- Text that moves from one page to the next is always on one of them. -/
def movingTests : Check Unit := do
  let start := widen (openThesis { thesis with pdf := some (figured #[0, 0] 0) })
  let tell (session : Session) (name : String) (page version : Nat) : Session :=
    (withPdf session name (figured #[version] 0 true)).announce (.page (pdfAt "0") (page + 1) (pdfAt name) (pdfAt "0"))
  let seen (session : Session) : List Nat := ((versionsOf session).map (·.1)).toList
  let alarm := Alarm.placePages.timer
  let isTicking (session : Session) : Bool := session.browser.timers.contains alarm

  let told := tell (tell start "b" 1 1) "a" 0 1
  let (one, other) := (without [pdfAt "b"] told, without [pdfAt "a"] told)
  expect "pages that have changed together wait for each other" (seen one, seen other) ([0, 0], [0, 0])
  expect "and come on screen together" (seen one.settle, seen other.settle) ([1, 1], [1, 1])
  expect "an alarm ends that" (isTicking one, isTicking one.settle) (true, false)
  let hurried := one.happen (.timer alarm)
  expect "a page does not wait long for a slow one" (seen hurried) [1, 0]
  expect "and the next one not at all" (seen (without [pdfAt "b"] (tell hurried "c" 0 2))) [2, 0]
  expect "the slow one comes when it is here" (seen hurried.settle) [1, 1]
  let later := tell (tell (tell start "a" 0 1) "c" 0 2) "b" 1 1
  expect "a page does not wait for one that the server tells of much later" (seen (without [pdfAt "b", pdfAt "c"] later)) [1, 0]
  let up := (start.dispatch .scroll (pdfPane start) (.view {
    left := 0, top := 700, width := 636, height := 400, contentWidth := 636, contentHeight := 1300 })).settle
  expect "nor for one that is out of view" (seen (without [pdfAt "a"] (tell (tell up "a" 0 1) "b" 1 1))) [0, 1]

  for round in [0:200] do
    let isHasty := round % 2 == 1
    let mut session := start
    /- The first line of the second page, and how often each of them has changed besides. -/
    let mut line := 0
    let mut letters := #[0, 0]
    let mut seen := #[0, 0]
    let mut count := 0
    let version (line letters : Nat) : Nat := 1000 * line + letters
    for _ in [0:100] do
      count := count + 1
      match ← random 0 7 with
      | 0 =>
        line := (line + (← random 1 8)) % 9
        let first ← random 0 1
        for page in [first, 1 - first] do session := tell session s!"{"ab".toList[page]!}{count}" page (version line letters[page]!)
      | 1 =>
        let page ← random 0 1
        letters := letters.modify page (· + 1)
        session := tell session s!"c{count}" page (version line letters[page]!)
      | 2 | 3 | 4 =>
        let turn ← random 0 (session.outgoing.length - 1)
        session := { session with outgoing := session.outgoing.drop turn ++ session.outgoing.take turn }.serve
      | 5 => if isHasty && isTicking session then session := session.happen (.timer alarm)
      | _ => session := session.hear
      let now := (versionsOf session).map (·.1)
      unless isHasty do
        check s!"a line that moves is always on one page {round}" (now[0]! / 1000 == now[1]! / 1000) fun _ => s!"{seen} {now}"
      check s!"no letter goes away while it does {round}" ((seen.zip now).all fun (one, next) => one % 1000 ≤ next % 1000) fun _ => s!"{seen} {now}"
      seen := now
    session := session.settle
    expect s!"in the end both pages are there {round}" ((versionsOf session).map (·.1)) (letters.map (version line))
    expect s!"and nothing waits {round}" (isTicking session, session.browser.mistakes) (false, #[])

/-- Whatever arrives when: what somebody has typed never goes away again. -/
def keepingTests : Check Unit := do
  for round in [0:80] do
    let mut session := widen (openThesis { thesis with pdf := some (figured #[0, 0] 0) })
    let mut latest := #[0, 0]
    /- The last PDF that people have heard of, and the last one that there is. -/
    let mut last := "0"
    let mut newest := "0"
    let mut figure := 0
    let mut finishing : Option (Array Nat) := none
    let mut seen := #[(0, 0), (0, 0)]
    let mut made := #[(0, 0)]
    let mut count := 0
    let tell (session : Session) (name : String) (page version figure : Nat) (pdf source : String) : Session :=
      (withPdf session name (figured #[version] figure true)).announce (.page (pdfAt pdf) (page + 1) (pdfAt name) (pdfAt source))
    for _ in [0:120] do
      count := count + 1
      match ← random 0 9 with
      | 0 | 1 =>
        let page ← random 0 1
        latest := latest.modify page (· + 1)
        made := made.push (latest[page]!, figure)
        session := tell session s!"p{count}" page latest[page]! figure last newest
      | 2 => if finishing.isNone then finishing := some latest
      | 3 =>
        if let some versions := finishing then
          finishing := none
          newest := s!"w{count}"
          if (← random 0 1) == 0 then figure := figure + 1
          made := made ++ versions.map (·, figure)
          session := withPdf session newest (figured versions figure)
          -- There may be new errors, which nobody hears of for now.
          let isTold := (← random 0 3) != 0
          if isTold then last := newest
          for page in [0, 1] do
            if versions[page]! < latest[page]! then
              made := made.push (latest[page]!, figure)
              session := tell session s!"p{count}{page}" page latest[page]! figure last newest
          if isTold then
            let isDraft := (← random 0 3) == 0
            session := session.announce (if (← random 0 1) == 0 then .pages (pdfAt last) isDraft else .compiled true "" (some (pdfAt last)))
      | 4 | 5 | 6 =>
        let turn ← random 0 (session.outgoing.length - 1)
        session := { session with outgoing := session.outgoing.drop turn ++ session.outgoing.take turn }.serve
      | _ => session := session.hear
      let now := versionsOf session
      check s!"nothing goes away {round}" ((seen.zip now).all fun (one, next) => one.1 ≤ next.1) fun _ => s!"{seen} {now}"
      check s!"each page has its own data {round}" (now.all made.contains) fun _ => s!"{now}"
      seen := now
    session := session.settle
    expect s!"in the end all of it is there {round}" ((versionsOf session).map (·.1)) latest
    expect s!"without mistakes {round}" session.browser.mistakes #[]

def pagesTests : Check Unit := do
  movesTests
  renewTests
  newPageTests
  newPlaceTests
  noticeTests
  sharingTests
  movingTests
  keepingTests

end WebTests
