import Tests.Web.Selecting

/-! Going from the PDF to the source and back. -/

open Collab Web
open Pdf (Shown SourcePlace Sources)

namespace WebTests

/-- The places of some glyphs that follow the source. -/
def following (file position : Nat) (text : String) : Array (Option SourcePlace) :=
  (Array.range text.length).map fun index => some { file, position := position + index }

/-- The places of some glyphs that a command makes. -/
def made (file position : Nat) (text : String) : Array (Option SourcePlace) :=
  .replicate text.length (some { file, position })

def pageOf (places : Array (Option SourcePlace)) : Pdf.SourcePage := Sources.write (places.foldl Sources.add #[])

/-- What `Sources.shown?` finds, by looking at every glyph. -/
def lookFor (pages : Array (Array (Option SourcePlace))) (file start stop line : Nat) : Option (Shown × Shown) :=
  let all := pages.zipIdx.flatMap fun (places, page) => places.zipIdx.filterMap fun (place?, number) => do
    let place ← place?.filter (·.file == file)
    return (({ page, number } : Shown), place.position)
  /- The last glyphs in a row for which `measure` is least, on the first page that has some. -/
  let row (all : Array (Shown × Nat)) (measure : Nat → Nat) : Option (Shown × Shown) :=
    let least := all.foldl (fun least (_, position) => min least (measure position)) 1000000
    let best := (all.filter fun (_, position) => measure position == least).map (·.1)
    let best := best.filter fun shown => (best[0]?).any (·.page == shown.page)
    best.back?.map fun last => (best.foldr (init := last) fun shown first => if first.number ≤ shown.number + 2 then shown else first, last)
  let within := all.filter fun (_, position) => start ≤ position && position < stop
  if within.isEmpty then row all fun position =>
    if line ≤ position && position < start then start - position
    else start - line + 1 + (max position start - min position start)
  else do
    let first ← row within (· - start)
    let last ← row within (stop - ·)
    let isInOrder := first.2.page < last.2.page || (first.2.page == last.2.page && first.2.number ≤ last.2.number)
    return (first.1, if isInOrder then last.2 else first.2)

/-- What is written about places can be read, and is found from both sides. -/
def sourcesTests : Check Unit := do
  for round in [0:600] do
    let pages ← (Array.range (← random 1 3)).mapM fun _ => do
      let mut places : Array (Option SourcePlace) := #[]
      let mut place : SourcePlace := { file := 0, position := 20 }
      for _ in [0:← random 0 30] do
        match ← random 0 11 with
        | 0 => place := { file := ← random 0 1, position := ← random 0 60 }
        | 1 | 2 | 3 => pure ()
        | _ => place := { place with position := place.position + 1 }
        places := places.push (if (← random 0 15) == 0 then none else some place)
      return places
    let sources : Sources := { files := #[{ name := "a", revision := 300 }, { name := "ä/b.tex", lists := #[0, 127, 5000] }], pages := pages.map pageOf }
    let some read := Sources.decode? sources.encode | check "places can be read" false
    expect s!"the files are the same {round}" read.files sources.files
    let found := read.pages.zip pages |>.map fun (page, places) => (Array.range (places.size + 1)).map page.placeOf?
    expect s!"so is every place {round}" found (pages.map (·.push none))
    for _ in [0:8] do
      let (file, start) := (← random 0 1, ← random 0 60)
      let (stop, line) := (start + (← random 0 9), start - (← random 0 20))
      let shown? := Sources.shown? (read.pages.map fun page => some (page, { file, start, stop, line }))
      expect s!"the source is found on the pages {round}" shown? (lookFor pages file start stop line)
  let whole := ({ files := #[{ name := "a.tex" }], pages := #[pageOf (following 0 3 "word")] } : Sources).encode
  check "places that are cut off are none" ((List.range whole.size).all fun size =>
    (Sources.decode? (whole.extract 0 size)).isNone)

/-- The commands that show lists of references are found in the source, and still are once the server has named the files. -/
def listTests : Check Unit := do
  let source := "% ä\n\\bibliographystyle{plain}\n\\bibliography{refs}\\printbibliography[title=A]\n\\mybibliography \\bibliographyown{b}\\\\bibliography"
  let texts := #[source.toUTF8, "No list.".toUTF8]
  let sources := Sources.ofDocument { fonts := #[], pages := #[], sources := #["main.tex", "a.tex"] } texts
  let before (words : String) : Nat := ((source.splitOn words).headD "").length
  let places := #[before "\\bibliography{", before "\\print", before "\\bibliographyown"]
  expect "every command that shows references is found" (sources.files.map (·.lists)) #[places, #[]]
  let named := sources.identify (.ofList [("main.tex", { name := "d1", revision := 7 })])
  expect "also once the files have ids" named.files #[{ name := "d1", revision := 7, lists := places }, { name := "" }]

/-- The places of what the engine puts on a page. -/
def markTests : Check Unit := do
  let source := "well-known größer office\nWörter\n"
  let glyphs (text : String) : List Tex.Mark := text.toList.map fun c => .glyph 0 c.toNat.toUInt8 0 0
  let word (text : String) (clusters : List Nat) : Tex.Mark := .word 0 0 0 {
    text := (text.toList.map (·.val)).toArray, width := 0, height := 0, depth := 0
    glyphs := (clusters.map fun cluster => { id := 1, x := 0, y := 0, cluster }).toArray }
  let from_ (start stop : Nat) : List (Option Nat) := (List.range' start (stop - start)).map some
  for (name, marks, expected) in ([
      ("letters", .source 0 1 0 :: glyphs "well-known", from_ 0 10),
      ("a hyphen that the engine adds", .source 0 1 5 :: glyphs "kno" ++ [.source 0 1 8] ++ glyphs "-" ++ [.source 0 1 8] ++ glyphs "wn",
        from_ 5 8 ++ [none] ++ from_ 8 10),
      ("a rule between letters", .source 0 1 0 :: glyphs "w" ++ [.rule 0 0 1 1] ++ glyphs "l", [some 0, some 2]),
      ("what nobody knows", .source 0 0 0 :: glyphs "a", [none]),
      ("a word with letters of two bytes", [.source 0 1 11, word "größer" [0, 1, 2, 3, 4, 5]], from_ 11 17),
      ("what comes after it", [.source 0 1 11, word "größer" [0, 1, 2, 3, 4, 5], .image 1 0 0 1 1], from_ 11 18),
      ("a ligature", [.source 0 1 20, word "office" [0, 1, 4, 5], .image 1 0 0 1 1], [some 18, some 19, some 22, some 23, some 24]),
      ("an accent of its own", [.source 0 2 0, word "Wörter" [0, 1, 1, 2, 3, 4, 5]], from_ 25 27 ++ from_ 26 31),
      ("a word from right to left", [.source 0 1 0, word "well" [3, 2, 1, 0]], (from_ 0 4).reverse),
      ("a word with a hyphen that the engine adds", [.source 0 1 11, word "grö-" [0, 1, 2, 3]], from_ 11 14 ++ [none]),
      ("and one with its own", [.source 0 1 0, word "well-known" (.range 10)], from_ 0 10)] : List (String × List Tex.Mark × List (Option Nat))) do
    let page : Tex.Page := { width := 0, height := 0, marks := marks.toArray }
    let places := (Sources.ofDocument { fonts := #[], pages := #[page], sources := #["a.tex"] } #[source.toUTF8]).pages.getD 0 default
    expect s!"the places of {name}" ((List.range (expected.length + 1)).map fun number => (places.placeOf? number).map (·.position))
      (expected ++ [none])

/-- Places are carried back over edits. -/
def carryingTests : Check Unit := do
  for round in [0:500] do
    let mut op : Op := []
    let mut new := 0
    for _ in [0:← random 0 6] do
      let count ← random 1 4
      match ← random 0 2 with
      | 0 => op := op ++ [.retain count]; new := new + count
      | 1 => op := op ++ [.insert ("".pushn 'x' count)]; new := new + count
      | _ => op := op ++ [.delete count]
    let before := (List.range (new + 3)).map (shiftBack op)
    check s!"every place comes from one that leads to it {round}" <| (List.range (new + 3)).all fun position =>
      let origin := shiftBack op position
      shift op origin .before ≤ position && position ≤ shift op origin .after
    check s!"in the same order {round}" ((before.zip (before.drop 1)).all fun (one, next) => one ≤ next)

/-- The introduction of the thesis, from which the first page is made. -/
def wordedText : String := "\\section{Intro}\nSome words here.\n"

/-- The sheet's idea of a word or command, for the character at the bar. -/
def tokenTests : Check Unit := do
  for (marked, expected) in [("so|me words", "some"), ("|some words", "some"), ("some| words", " "), ("a |\\section{b}", "\\section"),
      ("a \\section{|b}", "b"), ("\\nameref|*{b}", "\\nameref*"), ("a |* b", "*"), ("a|* b", "*"), ("|*", "*"), ("a |\\\\ b", "\\\\"),
      ("a |\\, b", "\\,"), ("a |$x$", "$"), ("|größer", "größer"), ("a|", ""), ("|\\", "\\")] do
    let position := (marked.splitOn "|").headD "" |>.length
    let sheet : Sheet := .ofBuffer (.ofString (marked.replace "|" "")) .tex 80
    expect s!"the word or command at {marked}" (sheet.buffer.slice (sheet.tokenStart position) (sheet.tokenEnd position)) expected

/-- The thesis with two pages. On the second one is what `\input` in the main file makes. -/
def placed : Backend := { thesis with
  docs := thesis.docs.insert "d3" (.ofText (.ofString wordedText))
  pdf := some (paperWith [["1 Intro", "Some words here."], ["Theorem 1"]])
  sources := some {
    files := #[{ name := "d1" }, { name := "d3" }, { name := "" }]
    pages := #[pageOf (made 1 0 "1 " ++ following 1 9 "Intro" ++ following 1 16 "Some words here."), pageOf (made 0 41 "Theorem 1")] } }

/-- The first element with a setting. -/
def nodeWith (session : Session) (isIt : List (String × String) → Bool) : NodeId :=
  (session.elements fun _ element => isIt element.settings).headD 0

def pdfPane (session : Session) : NodeId := nodeWith session (·.contains ("aria-label", "PDF"))

/-- Gives the PDF a view, in which a page is 600 pixels wide, twice as many as it has points. -/
def widen (session : Session) : Session :=
  session.dispatch .resize (pdfPane session) (.view {
    left := 0, top := 0, width := 636, height := 700, contentWidth := 636, contentHeight := 1300 })

/-- Presses the pointer on a line of the PDF that many times, that far from its start in points, and lets it go. -/
def clickAt (session : Session) (page line : Nat) (place : Float) (clicks : Nat := 1) : Session :=
  let top := 18 + 612 * page.toFloat
  let (x, y) := (18 + 2 * (50 + place), top + 2 * (48 + 14 * line.toFloat))
  let pages := nodeWith session fun settings => ((settings.lookup "class").getD "").startsWith "pages"
  (List.range clicks).foldl (init := session) fun session click =>
    let pointer : Pointer := { x, y, offsetX := x, offsetY := y, clicks := click + 1, buttons := 1 }
    let session := session.dispatch .mouseDown pages (.pointer pointer)
    let session := if click == 0 then session.dispatch .focus (pdfPane session) .none else session
    session.dispatch .pointerUp pages (.pointer { pointer with buttons := 0 })

/-- Presses the pointer on a letter of the PDF that many times, and lets it go. -/
def clickOn (session : Session) (page line letter : Nat) (clicks : Nat := 1) : Session :=
  clickAt session page line (5 * letter.toFloat + 1) clicks

/-- The file on screen and what is selected in it. -/
def selectedIn (session : Session) : Option DocId × String :=
  let selected := do
    let { editor, .. } ← session.workspace.source.shown?
    let selection := editor.selections.main
    return editor.sheet.buffer.slice selection.start selection.stop
  (session.workspace.source.current, selected.getD "")

def toSourceTests : Check Unit := do
  let session := widen (openThesis placed)
  let words (session : Session) : Session := (clickOn session 0 1 6 2).settle
  let there := words session
  expect "a double click in the PDF leads to the word in the source" (selectedIn there) (some "d3", "words")
  expect "where typing goes on" there.browser.focused (there.called "Source")
  expect "it stays selected in the PDF" there.workspace.viewer.copied (some "words")
  expect "one click leads nowhere" (selectedIn (clickOn session 0 1 6 1).settle) (some "d1", "")
  expect "what a command makes leads to the command" (selectedIn (clickOn there 1 0 2 2).settle) (some "d1", "\\input")
  expect "also a number" (selectedIn (clickOn session 0 0 0 2).settle) (some "d3", "\\section")
  let back := (clickOn there 0 1 6 1).settle
  let paragraph := (clickOn back 0 1 6 3).settle
  expect "a third click selects more in the PDF" (paragraph.browser.focused, paragraph.workspace.viewer.copied)
    (some (pdfPane back), some "Some words here.")

  let grace (session : Session) (op : Op) : Session := (session.remote "grace" "d3" op).settle
  let cases : List (String × Session × String) := [
    ("what others wrote before that does not mislead", words (grace there [.insert "% Draft\n"]), "words"),
    ("nor what they wrote before the file was open", words (session.remote "grace" "d3" [.insert "% Draft\n"]), "words"),
    ("nor what the server does not have yet", (clickOn (there.press "ArrowUp" |>.write "ab") 0 1 6 2), "words"),
    ("a word that has changed is still selected", words (grace there [.retain 23, .insert "xx"]), "woxxrds"),
    ("where it was deleted, the caret is", words (grace there [.retain 21, .delete 6]), "")]
  for (name, session, expected) in cases do expect name (selectedIn session) (some "d3", expected)
  let deleted := words (grace there [.retain 21, .delete 6])
  expect "between the words around it" deleted.text "\\section{Intro}\nSome |here.\n"
  let offline := (grace there [.insert "% Draft\n"]).lose
  expect "without a connection the way is as good as the page knows" (selectedIn (clickOn offline 0 1 6 2)).1 (some "d3")
  let gone := words ((session.announce (.treeChanged "grace" (.delete "d3"))).settle)
  check "a file that is gone says so" (gone.says "That file is not part of this project." && (selectedIn gone).1 == some "d1")

  let plain := widen (openThesis { placed with sources := none })
  let still := words plain
  expect "without the places a double click selects a word" (still.workspace.viewer.copied, selectedIn still) (some "words", some "d1", "")
  check "and the button says why it does nothing" ((still.click "Show this place in the source").says "Compile the project again")
  let clicked := (clickOn session 0 1 11 1).click "Show this place in the source"
  expect "the button goes to the word that was clicked" (selectedIn clicked.settle) (some "d3", "here")
  let strange := { placed with sources := placed.sources.map fun sources =>
    { sources with pages := #[pageOf (following 2 0 "1 IntroSome words here."), default] } }
  expect "what comes from no file of the project leads nowhere" (selectedIn (words (widen (openThesis strange)))) (some "d1", "")
  expect "no mistakes on the way to the source"
    (there.browser.mistakes ++ deleted.browser.mistakes ++ offline.browser.mistakes ++ clicked.browser.mistakes) #[]

def toPdfTests : Check Unit := do
  let session := (clickOn (widen (openThesis placed)) 0 1 6 2).settle
  /- Puts the caret after some text of the source, and asks where it is in the PDF. -/
  let jump (session : Session) (before : String) : Session :=
    let source := doing' session before
    (source.press "Enter" { command := true, shift := true }).settle
  let shown (session : Session) : Option String := session.workspace.viewer.copied
  let cases : List (String × Session × String) := [
    ("a word of the source is shown in the PDF", jump session "Some words he", "here"),
    ("also from its start", jump session "Some words ", "here"),
    ("a command leads to what it makes", jump session "\\sec", "1"),
    ("what is not in the PDF leads to what is close to it", jump session "Some words here.\n", "here"),
    ("what others wrote before that does not mislead",
      jump (session.remote "grace" "d3" [.insert "% Draft\n"]).settle "Some words he", "here"),
    ("a word that the PDF does not have yet leads to what is before it", jump (session.press "ArrowLeft" |>.write "big ") "Some big", "Some")]
  for (name, session, expected) in cases do expect name (shown session) (some expected)
  let far := jump (session.click "main.tex").settle "\\inp"
  expect "all of what a command makes is shown" (shown far) (some "Theorem 1")
  check "and comes into view" (far.workspace.viewer.shown.top > 0)
  expect "the source keeps the keyboard" far.browser.focused (far.called "Source")
  let whole := (session.press "a" command).press "Enter" { command := true, shift := true }
  expect "a selection is shown from its first letter to its last" (shown whole.settle) (some "1 Intro\nSome words here.")
  let button := (session.click "Show this place in the PDF (⇧⌘⏎)").settle
  expect "a button does the same" (shown button) (some "words")
  let bare := openThesis thesis
  let isOff (session : Session) : Bool := ((session.called "Show this place in the PDF (⇧⌘⏎)").bind (session.browser.nodes[·]?)).any
    (·.settings.contains (".disabled", "true"))
  check "without a PDF it says so" ((bare.press "Enter" { command := true, shift := true }).says "There is no PDF yet.")
  expect "and the button waits in its place" (isOff bare, isOff session) (true, false)
  let alone := openThesis { placed with sources := placed.sources.map fun sources => { sources with files := #[{ name := "" }, { name := "d3" }] } }
  check "a file that the PDF has nothing from says so"
    ((widen alone).press "Enter" { command := true, shift := true } |>.says "Nothing in the PDF comes from this file.")
  expect "no mistakes on the way to the PDF" (far.browser.mistakes ++ whole.browser.mistakes ++ button.browser.mistakes) #[]
where
  /-- Puts the caret after some text. -/
  doing' (session : Session) (before : String) : Session :=
    let text := (session.text.replace "|" "")
    let position := match text.splitOn before with
      | first :: _ :: _ => first.length + before.length
      | _ => 0
    let start := session.press "ArrowUp" command
    (List.range position).foldl (fun session _ => session.press "ArrowRight") start

/-- A picture leads to the command that shows it, and that to the picture. -/
def pictureTests : Check Unit := do
  let content := "BT /F 10 Tf 50 250 Td (Above) Tj ET q 100 0 0 80 100 100 cm /X Do Q BT /F 10 Tf 50 50 Td (Below) Tj ET"
  let font := "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>"
  let image := Tests.stream 30 "/Type /XObject /Subtype /Image /Width 1 /Height 1 /ColorSpace /DeviceGray /BitsPerComponent 8" ⟨#[128]⟩
  let pdf := Tests.fileOf (Tests.book #[(content, s!"/Resources << /Font << /F {font} >> /XObject << /X 30 0 R >> >>")] |>.push image)
  let sources : Sources := {
    files := #[{ name := "d1" }, { name := "d3" }]
    pages := #[pageOf (following 1 0 "Above" ++ made 1 6 "x" ++ following 1 29 "Below")] }
  let docs := thesis.docs.insert "d3" (.ofText (.ofString "Above\n\\includegraphics{plot}\nBelow\n"))
  let session := widen (openThesis { thesis with pdf := some pdf, docs, sources := some sources })
  let picture := (clickOn session 0 6 20 2).settle
  expect "a double click on a picture leads to its command" (selectedIn picture) (some "d3", "\\includegraphics")
  expect "the picture is selected, and no text" (picture.workspace.viewer.picked, picture.workspace.viewer.copied)
    (some { page := 0, number := 5 }, none)
  let marked (session : Session) : List String := (session.elements fun _ element => element.settings.contains ("class", "chosen")).filterMap
    fun node => (session.browser.nodes[node]?).bind (·.settings.lookup "d")
  expect "which shows" (marked picture) ["M10000 20000L20000 20000L20000 12000L10000 12000Z"]
  let text := (clickOn picture 0 0 1 1).settle
  expect "a click lets go of it" (text.workspace.viewer.picked, marked text) (none, [])
  let command := (clickOn picture 0 0 1 2).settle.press "ArrowDown"
  for (name, session) in [("the command", command), ("its argument", (command.press "End").press "ArrowLeft")] do
    let back := (session.press "Enter" { command := true, shift := true }).settle
    expect s!"{name} leads to the picture" back.workspace.viewer.picked (some { page := 0, number := 5 })

/-- A PDF is here a little before the places in it. What the person wants of them is done as soon as they are. -/
def waitingTests : Check Unit := do
  let address (name : String) (kind : String := "pdf") : String := s!"/api/projects/p1/pdfs/{name}.{kind}"
  let pages (name : String) : ServerMessage := .pages (address name) false
  let across (session : Session) : Session := session.press "Enter" { command := true, shift := true }
  let shown (session : Session) : Option String := session.workspace.viewer.copied
  /- Another PDF has arrived, and its places have not. -/
  let early (session : Session) : Session := ((session.announce (pages "1")).hear.serve).hear
  let session := early (widen (openThesis placed))
  expect "a PDF is shown before its places are here" (session.workspace.viewer.address, session.workspace.viewer.sources.isSome)
    (address "1", false)
  let clicked := clickOn session 0 1 6 2
  expect "until then a double click only selects" (selectedIn clicked, shown clicked) ((some "d1", ""), some "words")
  expect "then it leads to the source" (selectedIn clicked.settle) (some "d3", "words")
  expect "one that follows it takes its place" (selectedIn (clickOn clicked 0 1 11 2).settle) (some "d3", "here")
  let paragraph := (clickOn clicked 0 1 6 3).settle
  expect "a third click still selects more in the PDF" (selectedIn paragraph, shown paragraph) ((some "d1", ""), some "Some words here.")
  let elsewhere := ((clicked.click "chapters").click "intro.tex").settle
  expect "whoever goes to a file stays there" (selectedIn elsewhere) (some "d3", "")

  let source := (clickOn (widen (openThesis placed)) 0 1 11 2).settle
  let asked := across (early (toPdfTests.doing' source "Some words"))
  check "the way to the PDF waits, too" (shown asked == some "here" && !asked.says "Compile the project")
  expect "until it is known" (shown asked.settle) (some "words")
  let without (session : Session) : Session := { session with backend := { session.backend with sources := none } }
  check "it says so if there are no places" ((without asked).settle.says "Compile the project again")
  let two := (asked.announce (pages "2")).settle
  expect "every PDF gets its places before the next one comes" (two.backend.requests.take 4).reverse
    [s!"GET {address "1"}", s!"GET {address "1" "sources"}", s!"GET {address "2"}", s!"GET {address "2" "sources"}"]
  let helped := ((without asked).announce (pages "2")).hear.serve
  expect "which may help if there are none" (shown { helped with backend := asked.backend }.settle) (some "words")

  /- While the server is asked what has changed since the PDF was made, the next one arrives. -/
  let moved := placed.sources.map fun sources => { sources with
    files := #[{ name := "d1" }, { name := "d3", revision := 1 }]
    pages := #[pageOf (made 1 8 "1 " ++ following 1 17 "Intro" ++ following 1 24 "Some words here."), default] }
  let changed := (source.remote "grace" "d3" [.insert "% Draft\n"]).settle
  let asking := ((across (toPdfTests.doing' changed "Some words")).announce (pages "1")).hear
  let asking := { asking with backend := { asking.backend with sources := moved }, outgoing := asking.outgoing.reverse }
  let late := asking.serve.hear
  check "the next PDF can come before the server has said what has changed"
    (late.workspace.viewer.address == address "1" && late.workspace.errand.isNone && late.workspace.way == some .toPdf)
  expect "and the way leads there" (shown late.settle, late.settle.says "Nothing in the PDF") (some "words", false)

  let compiling := openThesis { placed with isSlow := true }
  check "a PDF that is still being made is not there yet" ((across compiling).says "The PDF is not ready yet.")
  let coming := across (compiling.announce (pages "1")).hear
  check "one that is on its way will be shown" (!coming.says "The PDF is not ready yet.")
  let first := (widen coming).settle
  expect "at the place that was asked for" (shown first) (some "Theorem 1")
  expect "no mistakes while waiting" (clicked.settle.browser.mistakes ++ two.browser.mistakes ++ late.settle.browser.mistakes ++
    first.browser.mistakes) #[]

/-- A narrow window has room for either the source or the PDF. -/
def narrowTests : Check Unit := do
  let session := openThesis placed
  let session := session.happen (.environment { Session.environment with view := windowOf 700 900 })
  let there := (session.press "Enter" { command := true, shift := true }).settle
  expect "a narrow window goes over to the PDF" there.workspace.tab .pdf
  let seen := widen there
  expect "which shows the place as soon as it has a size"
    (seen.workspace.viewer.copied, decide (seen.workspace.viewer.shown.top > 0)) (some "Theorem 1", true)
  let hidden := seen.dispatch .resize (pdfPane seen) (.view default)
  expect "and keeps it while it is hidden" hidden.workspace.viewer.shown seen.workspace.viewer.shown
  let back := (clickOn seen 0 1 6 2).settle
  expect "and back to the source" (back.workspace.tab, selectedIn back) (.source, some "d3", "words")
  let wide := ((openThesis placed).press "Enter" { command := true, shift := true }).settle
  let zoomed (session : Session) : Session := session.happen (.environment { Session.environment with view := windowOf 700 900 })
  expect "one that gets narrow shows the PDF to somebody who looks at it" (zoomed wide).workspace.tab .pdf
  expect "and the source to somebody who writes" (zoomed (wide.press "x")).workspace.tab .source

def placesTests : Check Unit := do
  sourcesTests
  listTests
  markTests
  carryingTests
  tokenTests
  toSourceTests
  toPdfTests
  pictureTests
  waitingTests
  narrowTests

end WebTests
