import Tests.Web.Outbox
import Tests.Web.Touch
import Web.Parts

/-! What is misspelled in a source: what the server is asked, what shows, and what can be done about it. -/

open Web Collab

namespace WebTests

/-- What is in each file, the main one, and the dictionary for each. -/
private def dictionaryTests : Check Unit := do
  for (name, files, expected) in ([
      ("without a word about it", [("main.tex", "\\input{a}"), ("a.tex", "")], [("main.tex", "en"), ("a.tex", "en")]),
      ("by a comment in the main file", [("main.tex", "% !TeX spellcheck = en_GB\n\\input{a}"), ("a.tex", ""), ("b.tex", "")],
        [("main.tex", "en_GB"), ("a.tex", "en_GB"), ("b.tex", "en_GB")]),
      ("by a comment in another one", [("main.tex", "\\usepackage[ngerman]{babel}\n\\input{a}"),
          ("a.tex", "% !TeX spellcheck = fr_FR\n\\input{b}"), ("b.tex", "")],
        [("main.tex", "de_DE"), ("a.tex", "fr_FR"), ("b.tex", "fr_FR")]),
      ("where it is read", [("a.tex", ""), ("b.tex", ""),
          ("main.tex", "\\usepackage[ngerman,english]{babel}\n\\input{a}\n\\selectlanguage{ngerman}\n\\input{b}\\input{a}")],
        [("a.tex", "en"), ("b.tex", "de_DE"), ("main.tex", "en")]),
      ("in a preamble of its own", [("main.tex", "\\input{preamble}\\input{a}"), ("preamble.tex", "\\usepackage[french]{babel}"),
          ("a.tex", "")],
        [("main.tex", "fr_FR"), ("preamble.tex", "fr_FR"), ("a.tex", "fr_FR")]),
      ("in a class", [("main.tex", "\\documentclass{thesis}"), ("thesis.cls", "\\RequirePackage[ngerman]{babel}"), ("refs.bib", "")],
        [("main.tex", "de_DE")]),
      ("in a document beside it", [("main.tex", ""), ("reply.tex", "\\usepackage[ngerman]{babel}")],
        [("main.tex", "en"), ("reply.tex", "de_DE")])
      ] : List (String × List (String × String) × List (String × String))) do
    let paths := (files.map fun (path, _) => (path, path)).toArray
    let index? (path : String) : Option FileIndex := (files.lookup path).map (Latex.index path)
    let parts := Parts.of paths "main.tex" fun path => (index? path).getD {}
    let found := Parts.dictionaries paths parts index?
    expect s!"the language is chosen {name}" (files.filterMap fun (path, _) => (found[path]?).map (path, ·)) expected

/-- What counts as right once the project has learned a word. -/
private def lessonTests : Check Unit := do
  for (small, capital) in [("straße", "STRAßE"), ("naïve", "NAÏVE"), ("žluťoučký", "ŽLUŤOUČKÝ"), ("łódź", "ŁÓDŹ"), ("ősz", "ŐSZ"),
      ("πλούς", "ΠΛΟΎΣ"), ("ещё", "ЕЩЁ"), ("÷ı2", "÷ı2")] do
    expect s!"{small} in capitals" (small.map Latex.capital) capital
  let spelling := ["submodular", "McKay", "étale", "Foo", "foo"].foldl Spelling.learn {}
  for (word, learned) in [("submodular", some "submodular"), ("Submodular", some "submodular"), ("SUBMODULAR", some "submodular"),
      ("subModular", none), ("submodularity", none), ("McKay", some "McKay"), ("MCKAY", some "McKay"), ("mckay", none),
      ("McKay's", some "McKay"), ("l'étale", some "étale"), ("L'Étale", some "étale"), ("d'étale's", some "étale"),
      ("étale'submodular", some "étale"), ("étale'other", none), ("'s", none), ("Foo", some "Foo"), ("foo", some "foo")] do
    expect s!"{word} is right because of" (spelling.learned? word) learned
  expect "each word is listed once, in the order of the alphabet" (Dictionary.sorted spelling.lessons)
    #["étale", "Foo", "foo", "McKay", "submodular"]

private def letter : String := "\nDear teh editor,\nour well-knwon proof of $x$ is \\emph{eazy}.\n"

private def letterWith (text : String) (backend : Backend := thesis) : Backend :=
  { backend with
    docs := backend.docs.insert "d1" (.ofText (.ofString text))
    wrong := [("teh", ["the", "tech"]), ("well-knwon", []), ("knwon", ["known"]), ("eazy", ["easy"]), ("Ada", []), ("ghijk", [])] }

/-- Waits until the page looks at the words. -/
private def look (session : Session) : Session :=
  if session.browser.timers.contains Alarm.checkWords.timer then (session.happen (.timer Alarm.checkWords.timer)).settle else session

/-- The letter, open in front of ada, once the server has looked at it. -/
private def openLetter (text : String := letter) (backend : Backend := thesis) : Session := look (openThesis (letterWith text backend))

/-- What is underlined on the page. -/
private def underlined (session : Session) : List String := session.under "misspelled"

/-- What the list at the word offers. An arrow is at the one that the Enter key takes. -/
private def listed (session : Session) : List String :=
  (session.elements fun _ element => (element.settings.lookup "role") == some "option").map (session.words ·)

private def selected (session : Session) : String :=
  (session.workspace.source.shown?.map (·.editor.copied)).getD ""

/-- Presses the right button of the mouse on the last letter of a word, or so many cells beyond its end. -/
private def pressRight (session : Session) (word : String) (beyond : Int := -1) : Session :=
  match session.workspace.source.shown?, session.elements fun _ element => element.settings.contains ("class", "paper") with
  | some { editor := { sheet, .. }, .. }, [paper] =>
    let before := ((sheet.buffer.toString.splitOn word).headD "").length
    let { row, cell, .. } := sheet.place (before + word.length)
    let left := (Frame.gutter sheet.lines.lineCount + cell + beyond).toNat.toFloat * session.workspace.source.frame.cell
    let pointer : Pointer := { x := 0, y := 0, offsetX := left, offsetY := (row * Frame.rowHeight + 9).toFloat, button := 2 }
    (session.dispatch .mouseDown paper (.pointer pointer)).dispatch .contextMenu paper (.pointer pointer)
  | _, _ => { session with browser := session.browser.mistake "no text" }

private def add (word : String) : String := s!"Add “{word}” to this project's dictionary"

private def notAmerican : String := "This is not English…"

private def run (session : Session) (name : String) : Session :=
  ((session.press "k" command).fill "Go to a file or run a command" name).press "Enter"

private def underliningTests : Check Unit := do
  expect "nothing is underlined before the server has looked at it" (underlined (openThesis (letterWith letter))) []
  let session := openLetter
  expect "what is misspelled is underlined, and only the wrong part of a word" (underlined session) ["teh", "knwon", "eazy"]
  expect "every word is asked for, whole and in parts" session.backend.checked
    [("en", ["Dear", "teh", "editor", "our", "well-knwon", "well", "knwon", "proof", "of", "is", "eazy"])]
  let session := session.write "teh"
  expect "a word is not underlined while someone writes it" (underlined session) ["teh", "knwon", "eazy"]
  expect "but once they go on" (underlined (session.write " ")) ["teh", "teh", "knwon", "eazy"]
  expect "or elsewhere" (underlined (session.press "ArrowDown")) ["teh", "teh", "knwon", "eazy"]
  let session := look (session.write " new Ada")
  expect "only new words are asked for, and none that is not finished" session.backend.checked.head? (some ("en", ["new"]))
  let session := look (session.write "'")
  expect "it can go on after an apostrophe" session.backend.checked.length 2
  let session := look (session.write "s ")
  expect "and is asked for then" session.backend.checked.head? (some ("en", ["Ada's"]))
  let written := look (session.remote "grace" "d1" [.insert "Hers\n"]).settle
  expect "what others write is looked at, too" written.backend.checked.head? (some ("en", ["Hers"]))
  let cut := (session.write "Two").press "ArrowDown"
  let cut := (cut.happen (.timer Alarm.checkWords.timer)).serveAll.lose
  expect "what got lost with the connection is asked again" (look cut.reconnect).backend.checked.head? (some ("en", ["Two"]))
  expect "no mistakes with underlined words" (session.browser.mistakes ++ written.browser.mistakes ++ cut.browser.mistakes) #[]

  let reader := openLetter letter { thesis with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  expect "readers can do nothing about it, and see nothing" (underlined reader, reader.backend.checked, listed (reader.press "F7").settle)
    ([], [], [])
  let number (value : Nat) : String := (toString value).map fun digit => Char.ofNat (digit.toNat + 49)
  let long := openLetter ("\n".intercalate ((List.range 1000).map fun line => s!"a{number line}"))
  let asked (session : Session) : Nat := (session.backend.checked.map (·.2.length)).sum
  let inView := long.workspace.source.frame.rowsInView
  expect "in a long file only what is around the view is looked at" (asked long) (inView + 61)

/-- The list at a word, and going from one misspelled word to the next. -/
private def correctionTests : Check Unit := do
  let session := openLetter
  let opened := pressRight session "teh"
  check "the browser shows no menu of its own" (opened.browser.other.contains .preventDefault)
  expect "until there are suggestions, it says so" (listed opened) ["Looking for suggestions…⏎", add "teh", notAmerican]
  expect "and the Enter key does nothing" (opened.press "Enter").text opened.text
  let opened := opened.settle
  expect "the right button lists what was probably meant" (listed opened, selected opened) (["the⏎", "tech", add "teh", notAmerican], "teh")
  let waited := ((pressRight session "teh").press "ArrowDown").settle
  expect "what is chosen by then stays chosen" (listed waited) ["the", "tech", add "teh" ++ "⏎", notAmerican]
  let corrected := opened.press "Enter"
  expect "the Enter key takes the first one" corrected.text (letter.replace "teh" "the|")
  expect "which is one step to undo" (corrected.press "z" command).text.length (letter.length + 1)
  let clickWith (button : Int) : Session :=
    opened.withNode "tech" fun row => opened.dispatch .mouseDown row (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1, button })
  let clicked := clickWith 0
  expect "a click takes any" clicked.text (letter.replace "teh" "tech|")
  expect "but not one with the right button" (clickWith 2).text opened.text
  let closed := opened.press "Escape"
  expect "Escape closes the list, and nothing else" (listed closed, selected closed, closed.browser.other.contains .stopPropagation)
    ([], "teh", true)
  expect "typing goes on in the text" ((opened.write "a").text, listed (opened.write "a")) (letter.replace "teh" "a|", [])
  let shifted := (opened.remote "grace" "d1" [.insert "Hello. "]).settle
  expect "others can write elsewhere" ((shifted.press "Enter").text) ("Hello. " ++ letter.replace "teh" "the|")
  expect "but once they change the word there is no list for it" (listed (opened.remote "grace" "d1" [.retain 7, .insert "e"]).settle) []
  let short := openLetter "Dear teh"
  expect "nor is there one beside it" ([0, 1, 3].map fun cells => (listed (pressRight short "teh" cells).settle).length) [4, 4, 0]
  let other := (pressRight session "Dear").settle
  expect "at any other word, the browser has its own menu" (listed other, other.browser.other.contains .preventDefault) ([], false)

  let next (session : Session) : Session := (session.press "F7").settle
  let second := next (next session)
  expect "a key goes from one to the next" ((listed (next session)).head?, listed second, selected second)
    (some "the⏎", ["known⏎", add "knwon", notAmerican], "knwon")
  expect "around the end of the file" (selected (next (next second)), selected (next second)) ("teh", "eazy")
  expect "so does the one that a Mac has for it, and a command" ([session.press ";" command, run session "next misspelled"].map fun session =>
    (listed session.settle).head?) [some "the⏎", some "the⏎"]
  let typed := next (session.write "teh")
  expect "it starts with the one at the caret" ((typed.press "Enter").text) ("the|" ++ letter)
  expect "and goes on after a correction" (selected (next (typed.press "Enter"))) "teh"

  let learned := ((next second).press "ArrowDown").press "Enter"
  expect "a learned word is right at once" (underlined learned) ["teh", "knwon"]
  let learned := learned.settle
  expect "for everyone" (learned.backend.learned, underlined learned) (["eazy"], ["teh", "knwon"])
  let again := (pressRight learned "eazy").settle
  expect "the right button takes it out again" (listed again) ["Take “eazy” out of this project's dictionary⏎"]
  let again := (again.press "Enter").settle
  expect "and then it is wrong again" (again.backend.learned, underlined again) ([], ["teh", "knwon", "eazy"])
  let shown := run learned "dictionary"
  check "all learned words are listed" (shown.says "count as right" && (shown.called "eazy").isSome) fun _ => shown.words
  check "and the key that opened them does not close them" (shown.browser.other.contains .preventDefault)
  let taken := (shown.click "Take out eazy").settle
  expect "and can be taken out there" (taken.backend.learned, taken.says "It has no words yet.") ([], true)
  check "Escape closes them" (!(taken.press "Escape").says "It has no words yet.")
  let off := run session "stop checking"
  expect "nothing is underlined when nobody wants it" (underlined off, (off.press "F7").settle.workspace.source.correction.isSome) ([], false)
  check "which the browser keeps" (off.browser.kept == some "theme=system follows=true spelling=false comments=false")
  expect "until they want it again" (underlined (run off "check the spelling")) ["teh", "knwon", "eazy"]

  let lost := (session.lose.press "F7")
  check "without a connection it says why not" (lost.says "You are offline." && (listed lost).isEmpty)
  let lines (words : String) : String := String.join (List.replicate 1000 s!"{words}\n")
  let far := openLetter s!"{lines "Dear editor,"}teh\n{lines "our"}eazy\n"
  let found := next far
  expect "the next one can be far below" (selected found, selected (next found)) ("teh", "eazy")
  let fine := next (openLetter "Dear editor,\n")
  check "it says so if there is none" (fine.says "No word in this file is misspelled.")
  let left := (far.press "F7").write "x"
  expect "whoever goes on writing is not led away" left.settle.text left.text
  expect "no mistakes with corrections" (corrected.browser.mistakes ++ clicked.browser.mistakes ++ again.browser.mistakes ++
    taken.browser.mistakes ++ off.browser.mistakes ++ found.browser.mistakes ++ left.settle.browser.mistakes) #[]

/-- The list at a word, on a phone. The second line of the letter is `Dear teh editor,`. -/
private def fingerTests : Check Unit := do
  let session := look ((phone (letterWith letter)).showText)
  let place (column : Nat) : Touched := inText session 1 column
  let all := ["the⏎", "tech", add "teh", notAmerican]
  let state (session : Session) : List String × String × Option String := (listed session, (selectedIn session).2, session.focus)
  let resting := (session.putDown (place 6)).pause
  let menu := resting.dispatch .contextMenu (place 6).node (.pointer (place 6).pointed)
  expect "the browser shows no menu while a finger rests" (menu.isPrevented, state menu) (true, [], "teh", none)
  let lifted := (menu.lift (place 6)).settle
  expect "a finger that has rested on a misspelled word lists what was probably meant" (state lifted) (all, "teh", some "Source")
  let text := (lifted.called "Source").getD 0
  let again := (lifted.dispatch .blur text .none).dispatch .focus text .none
  expect "which stays while the keyboard comes up" (listed again) all
  let chosen := again.withNode "tech" fun row => again.dispatch .mouseDown row (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
  expect "a tap takes one" (chosen.text, listed chosen) (letter.replace "teh" "tech|", [])
  expect "so do two taps" (state (session.tap (place 6) 2).settle) (all, "teh", some "Source")
  expect "but not one" (state (session.tap (place 6)).settle) ([], "", some "Source")
  let along := ((resting.moveTo (place 12)).lift (place 12)).settle
  expect "nor a finger that goes on to other words" (state along) ([], "teh editor", some "Source")
  let short := look ((phone (letterWith "\nDear teh\neditor")).showText)
  let (last, next) := (inText short 1 6, inText short 2 1)
  let below := (((short.putDown last).pause.moveTo next).lift next).settle
  expect "or lines" (state below) ([], "teh\neditor", some "Source")
  let right := ((session.putDown (place 1)).pause.lift (place 1)).settle
  expect "or one on a word that is right" (state right) ([], "Dear", some "Source")
  let lost := ((session.lose.putDown (place 6)).pause.lift (place 6)).settle
  expect "without a connection, it only selects" (state lost, lost.says "You are offline.") (([], "teh", some "Source"), false)
  expect "no mistakes with fingers" (chosen.browser.mistakes ++ along.browser.mistakes ++ lost.browser.mistakes) #[]

/-- Choosing the language that a document is in. -/
private def languageTests : Check Unit := do
  let british := "% !TeX spellcheck = en_GB\n"
  for (source, declared) in [("", british), ("Text\n", s!"{british}Text\n"), ("% !TeX spellcheck=de_DE\nText", s!"{british}Text"),
      ("% !TeX program = lualatex\n  %!tex spellcheck = de_DE  \nText", s!"% !TeX program = lualatex\n{british}Text"),
      ("%&latex\nText", s!"%&latex\n{british}Text"), ("%&latex", s!"{british}%&latex")] do
    let buffer := Buffer.ofString source
    expect s!"{repr source} says that it is British" ((buffer.apply (Change.toOp (Declaration.changes (.language "en_GB") buffer))).map toString)
      (some declared)

  let answer (session : Session) (language : String) : Session :=
    ((session.fill "Choose the language of the document" language).press "Enter").settle
  let asked := ((openLetter.press "F7").settle.press "ArrowUp").press "Enter"
  expect "the last thing that can be done is to choose another language" ((asked.called "Choose the language of the document").isSome,
    (asked.workspace.languages.filter (·.shortcut == "now")).map (·.name)) (true, #["English"])
  let chosen := look (answer asked "brit")
  expect "the document says so from then on" (chosen.stored "d1") (british ++ letter)
  check "and the page says what it did" (chosen.says "The spelling is that of British English now. A comment at the top of main.tex says so.")
  expect "its words are looked up in the other dictionary" (chosen.backend.checked.map (·.1)) ["en_GB", "en"]
  let german := look (answer (run chosen "spelling language") "swiss")
  expect "it can be changed again" (german.stored "d1", german.backend.checked.head?.map (·.1)) ("% !TeX spellcheck = de_CH\n" ++ letter, some "de_CH")

  let chapter (main : String) : Session :=
    let session := (((openThesis (letterWith main)).click "chapters").click "intro.tex").settle
    (answer (run (session.update.reconnect.ring .reload).renew.settle "spelling language") "brit")
  let part := chapter "\\input{chapters/intro}\n"
  expect "for a chapter, the main file says it, even if it was not open" (part.stored "d1", part.stored "d3", part.text)
    (british ++ "\\input{chapters/intro}\n", introText, "|" ++ introText)
  let alone := chapter ""
  expect "a file that is no part of the document says it itself" (alone.stored "d1", alone.stored "d3") ("", british ++ introText)
  expect "no mistakes with languages" (chosen.browser.mistakes ++ german.browser.mistakes ++ part.browser.mistakes ++
    alone.browser.mistakes) #[]

/-- Choosing what compiles the document. -/
private def compilerTests : Check Unit := do
  let line := "% !TeX program = xelatex\n"
  for (engine, source, declared) in ([
      (some .xelatex, "Text", s!"{line}Text"), (some .xelatex, "% !TEX TS-program = pdflatex\nText", s!"{line}Text"),
      (some .xelatex, "% !TeX spellcheck = de_DE\n%!TEX program=lualatex\n% !LW recipe = pdflatex", s!"% !TeX spellcheck = de_DE\n{line}"),
      (none, s!"% A paper\n{line}% !TeX program = pdflatex\nText", "% A paper\nText"), (none, "Text", "Text")] :
      List (Option Latex.Engine × String × String)) do
    let buffer := Buffer.ofString source
    expect s!"{repr source} for {repr engine}" ((buffer.apply (Change.toOp (Declaration.changes (.engine engine) buffer))).map toString)
      (some declared)
  let now (session : Session) : Array String := (session.workspace.compilers.filter (·.shortcut == "now")).map (·.name)
  let session := openLetter
  expect "at first the document decides on its compiler" (now session) #["Set the compiler by what the document loads"]
  let chosen := look (run (((session.click "chapters").click "intro.tex").settle) "set the compiler to xelatex")
  expect "the main file says which one it is, whichever file is open" (chosen.stored "d1", now chosen) (line ++ letter, #["Set the compiler to XeLaTeX"])
  check "and the page says what it did" (chosen.says "XeLaTeX compiles this project now. A comment at the top of main.tex says so.")
  let drawing := look (run chosen "compiler to latex")
  expect "LaTeX is found before pdfLaTeX, and takes the place of the last one" (drawing.stored "d1", now drawing)
    ("% !TeX program = latex\n" ++ letter, #["Set the compiler to LaTeX"])
  let back := look (run chosen "compiler by what")
  expect "that can be taken back" (back.stored "d1", now back) (letter, now session)
  let reader := (openThesis { letterWith letter with projects := [{ id := "p1", name := "Thesis", role := .commenter }] }).press "k" command
  check "it is up to those who can edit" !((reader.fill "Go to a file or run a command" "compiler").says "Set the compiler")
  expect "no mistakes with compilers" (chosen.browser.mistakes ++ drawing.browser.mistakes ++ back.browser.mistakes ++
    reader.browser.mistakes) #[]

def spellingTests : Check Unit := do
  dictionaryTests
  lessonTests
  underliningTests
  correctionTests
  fingerTests
  languageTests
  compilerTests

end WebTests
