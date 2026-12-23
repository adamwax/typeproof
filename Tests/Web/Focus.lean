import Git.Merge
import Tests.Web.Outbox
import Tests.Web.Selecting

/-! Keys only reach a text that the person has chosen, whatever comes and goes in the meantime. -/

open Web Collab

namespace WebTests

namespace Session

/-- Types without a look at the page, wherever the focus is. Letters only get into places to write, and the space and Enter press a
button. -/
def typeBlindly (session : Session) (text : String) : Session :=
  text.toList.foldl (init := session) fun session c =>
    let element? := session.browser.focused.bind (session.browser.nodes[·]?)
    let isIn (tags : List String) : Bool := element?.any fun { tag, settings, .. } => tags.contains tag && (settings.lookup "readonly").isNone
    let (isPressed, isWritten) := ((c == '\n' || c == ' ') && isIn ["button"], isIn (if c == '\n' then ["textarea"] else ["textarea", "input"]))
    let session := session.press (if c == '\n' then "Enter" else String.singleton c)
    if session.browser.other.contains .preventDefault then session
    else if isPressed then session.dispatch .click (session.browser.focused.getD 0) (.pointer default)
    else if isWritten then session.insert (String.singleton c)
    else session

/-- Presses the pointer on something, which takes the focus as in a browser, and lets go of it. -/
def point (session : Session) (name : String) : Session :=
  session.withNode name fun node =>
    let pressed := session.dispatch .mouseDown node (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
    let isHeld := pressed.browser.other.contains .preventDefault
    (if isHeld then pressed else pressed.moveFocus (focusable? pressed.browser node 100)).click name
where
  focusable? (browser : Browser) (node : NodeId) : Nat → Option NodeId
    | 0 => none
    | limit + 1 => do
      let { tag, settings, parent, .. } ← browser.nodes[node]?
      let takesKeys := ["button", "input", "textarea", "a"].contains tag || (settings.lookup "tabindex").isSome
      if takesKeys && (settings.lookup ".disabled").isNone then return node else focusable? browser (← parent) limit

/-- Somebody changes which files there are. The client hears of it if it is connected. -/
def rearrange (session : Session) (author : UserId) (change : TreeChange) : Session :=
  match session.backend.tree.change change with
  | some tree => { session with backend := { session.backend with tree } }.announce (.treeChanged author change)
  | none => { session with browser := session.browser.mistake "the files cannot change like that" }

def isInText (session : Session) : Bool :=
  session.browser.focused.isSome && session.browser.focused == session.host.page.bind (·.named "input")

end Session

/-- The thesis with the introduction on screen, in which ada has written something. -/
private def writingIntro : Session :=
  ((((openThesis.click "chapters").click "intro.tex").settle).typeBlindly "ab").settle

private def texts (session : Session) : List String := [session.stored "d1", session.stored "d3"]

/-- A file that goes while somebody writes in it. -/
private def vanishingTests : Check Unit := do
  let start := writingIntro
  expect "ada writes in the introduction" (start.isInText, texts start) (true, [mainText, "ab" ++ introText])
  for (what, change) in [("the file", TreeChange.delete "d3"), ("its folder", .delete "d2")] do
    let gone := (start.rearrange "grace" change).settle
    let typed := (gone.typeBlindly "cd\nef").settle
    expect s!"what is typed once {what} is gone gets into no other one" (texts typed) (texts start)
    check s!"the page says who has deleted {what}" (typed.says "grace has deleted “chapters/intro.tex”.") fun _ => typed.words
    expect s!"and opens nothing in its place" typed.text ""
    let opened := (typed.point "Open main.tex").settle
    expect s!"the main file is a click away after {what}" (opened.text, opened.isInText) ("|" ++ mainText, true)
    expect s!"no mistakes without {what}" opened.browser.mistakes #[]

  let mine := (start.rearrange "ada" (.delete "d3")).settle
  expect "what the same person deletes in another window takes no keys along" (texts (mine.typeBlindly "cd\nef").settle) (texts start)
  check "and the page says so" (mine.says "You have deleted “chapters/intro.tex”.") fun _ => mine.words
  let unsaved := ((start.typeBlindly "zz").rearrange "grace" (.delete "d3")).settle
  check "what the server lacks is offered as a file" (unsaved.says "That file has been deleted.") fun _ => unsaved.words
  expect "without going anywhere else" (texts (unsaved.typeBlindly "cd\nef").settle) (texts start)
  let asked := (unsaved.rearrange "grace" (.delete "d2")).settle
  expect "nor if its folder goes, too, before the person has decided" (texts (asked.typeBlindly "cd\nef").settle) (texts start)
  let pushed := (["d3", "d2", "d4"].foldl (init := start) fun session doc => session.rearrange "grace" (.delete doc)).settle
  check "many files can go at once" (pushed.says "grace has deleted “chapters/intro.tex”.") fun _ => pushed.words
  expect "as with Git" (texts (pushed.typeBlindly "cd\nef").settle) (texts start)
  let last := (pushed.rearrange "grace" (.delete "d1")).settle
  check "the last one leaves nothing to open" ((last.called "Open main.tex").isNone && (last.called "Start with main.tex").isSome)
  let moved := ((start.rearrange "grace" (.move "d3" none)).rearrange "grace" (.rename "d2" "parts")).settle
  expect "a file that is moved keeps the keys" (texts (moved.typeBlindly "cd").settle) [mainText, "abcd" ++ introText]

/-- A file that somebody else replaces while one writes in it. One hears of it at once, or after having been offline. -/
private def succeedingTests : Check Unit := do
  let start := writingIntro
  let atOnce (change : Session → Session) : Session := (change start).settle
  let later (change : Session → Session) : Session := (change start.cut).mend.reconnect.settle
  for (time, after) in [("at once", atOnce), ("after a while offline", later)] do
    -- For the server, a text in the place of a text is an edit.
    let edited := ((after (·.remote "grace" "d3" [.retain 11, .delete 5, .insert "Start"])).typeBlindly "cd").settle
    expect s!"whoever writes in a text that gives way to a text goes on in it, {time}" (edited.isInText, texts edited)
      (true, [mainText, "abcd" ++ introText.replace "Intro" "Start"])
    let picture := after (·.rearrange "grace" (.replace "d3" "other"))
    expect s!"what is no text shows in the place of a text, {time}" picture.workspace.current (some "other")
    let anew := after fun session =>
      let docs := session.backend.docs.insert "new" (.ofText (.ofString "Anew."))
      ({ session with backend := { session.backend with docs } }.rearrange "grace" (.delete "d3")).rearrange "grace"
        (.create "new" { parent := some "d2", name := "intro.tex", kind := .file })
    expect s!"so does a file that is made anew under the same name, {time}" (anew.workspace.current, anew.text) (some "new", "|Anew.")
    for session in [picture, anew] do
      let typed := (session.typeBlindly "cd\nef").settle
      expect s!"but another file does not get the keys, {time}" (typed.isInText, texts typed ++ [typed.stored "new"])
        (false, texts start ++ [session.stored "new"])
      expect s!"no mistakes when a file is replaced, {time}" typed.browser.mistakes #[]
    let there := ((anew.point "Source").typeBlindly "xy").settle
    expect s!"until one goes there, {time}" (there.stored "new") "xyAnew."

/-- Something that somebody else uploads in the place of the text that is open. -/
private def overwritingTests : Check Unit := do
  let start := writingIntro
  let new := "\\section{Introduction}\nBen has written it anew.\n"
  let typing := start.typeBlindly "cd"
  let same := ((typing.remote "ben" "d3" (Git.Merge.edit (start.stored "d3") new)).settle.typeBlindly "ef").settle
  expect "a text in the place of a text is the same file and keeps the keys" (texts same, same.text, same.isInText)
    ([mainText, "cdef" ++ new], "cdef|" ++ new, true)
  expect "no mistakes in the same file" same.browser.mistakes #[]

  let other := { start with backend := { start.backend with docs := start.backend.docs.insert "other" (.ofText (.ofString new)) } }
  let again : TreeChange := .create "other" { parent := some "d2", name := "intro.tex", kind := .file }
  for (what, changes) in [
      ("another text in its place", [TreeChange.replace "d3" "other"]), ("a file that is made anew", [.delete "d3", again])] do
    let typed := ((changes.foldl (init := other) (·.rearrange "ben" ·)).settle.typeBlindly "ef\ngh").settle
    expect s!"{what} gets no keys" (texts typed, typed.stored "other") (texts start, new)
    let there := ((typed.point "Source").settle.typeBlindly "ij").settle
    expect s!"{what} gets them once somebody goes there" (texts there, there.stored "other") (texts start, "ij" ++ new)
    expect s!"no mistakes with {what}" there.browser.mistakes #[]
  let picture := ((start.rearrange "ben" (.replace "d3" "other")).settle.typeBlindly "ef\ngh").settle
  expect "what is no text takes no keys" (texts picture, picture.workspace.picture) (texts start, some "other")
  expect "no mistakes with what is no text" picture.browser.mistakes #[]

/-- A file that somebody chooses over a slow connection. -/
private def choosingTests : Check Unit := do
  let start := openThesis
  let chosen := ((start.press "k" command).fill "Go to a file or run a command" "intr").press "Enter"
  let typed := chosen.typeBlindly "xy\nz"
  expect "what is typed before the chosen file is there gets into no other one" (texts typed.settle) [mainText, introText]
  let listed := ((start.point "chapters").point "intro.tex").typeBlindly "xy\nz"
  expect "also if it was chosen from the list" (texts listed.settle) [mainText, introText]
  let there := chosen.settle.typeBlindly "xy"
  expect "after that it gets there" (texts there.settle) [mainText, "xy" ++ introText]
  let again := (chosen.press "k" command).typeBlindly "pl"
  let again := again.settle.typeBlindly "ot"
  expect "a file that comes late leaves the palette its keys" (texts again.settle, again.workspace.chooser.map (·.query))
    ([mainText, introText], some "plot")
  let naming := (chosen.point "New file").typeBlindly "no"
  let naming := (naming.settle.typeBlindly "tes.tex\n").settle
  expect "and a name that is being typed" (texts naming, naming.workspace.current.map naming.workspace.nameOf)
    ([mainText, introText], some "notes.tex")
  let gone := (chosen.rearrange "grace" (.delete "d3")).settle
  check "it can be gone before it is there" (gone.says "grace has deleted “chapters/intro.tex”.") fun _ => gone.words
  expect "and then the text before it gets no keys, either" (texts (gone.typeBlindly "xy\nz").settle) [mainText, introText]
  let back := chosen.point "main.tex"
  expect "whoever goes back can write at once" (texts (back.typeBlindly "xy").settle) ["xy" ++ mainText, introText]
  let refused := ({ chosen with outgoing := [] }.announce (.failed "This is not a text.")).settle
  expect "one that does not open gets no keys" (texts (refused.typeBlindly "xy\nz").settle) [mainText, introText]
  for session in [typed, listed, again, naming, gone, back, refused] do
    expect "no mistakes while choosing" session.browser.mistakes #[]

/-- New files, and those that take the place of others. -/
private def makingTests : Check Unit := do
  let start := openThesis
  let named := (start.point "New file").typeBlindly "notes.tex\nxy\nz"
  check "the page says at once which file is about to open" (named.says "opening…" && !named.workspace.source.takesText)
  let made := (named.settle.typeBlindly "ab").settle
  expect "what is typed before a new file is there gets into no other one" (texts made, made.text) ([mainText, introText], "ab|")
  let left := (((start.point "New file").typeBlindly "notes.tex").point "Source").typeBlindly "xy"
  let left := (left.settle.typeBlindly "z").settle
  expect "a name that somebody leaves does not take the keys along" (texts left, left.workspace.current)
    (["xyz" ++ mainText, introText], some "d1")
  check "but makes the file" (left.workspace.files.leaves.any (·.node.name == "notes.tex"))
  let refused := ({ named with outgoing := [] }.announce (.failed "There is no room for more files.")).settle
  expect "without the new file the old one gets no keys" (texts (refused.typeBlindly "xy\nz").settle) [mainText, introText]
  check "until somebody goes there" ((refused.point "Source").typeBlindly "xy").workspace.source.takesText
  let lost := (named.lose.reconnect)
  check "a file that got lost with the connection does not come" (lost.notice.startsWith "“notes.tex” has not arrived") fun _ => lost.notice
  expect "and the old one gets no keys, either" (texts (lost.typeBlindly "xy\nz").settle) [mainText, introText]

  let tree := (thesis.tree.change (.create "u1" { parent := none, name := "a b.png", kind := .file })).getD ∅
  let replaced := (((openThesis { thesis with tree }).click "a b.png").pickFile "Upload files").settle.point "Replace"
  let stays := (replaced.typeBlindly "xy\nz").settle
  expect "what is typed while a file is replaced gets nowhere" (texts stays, stays.workspace.current)
    ([mainText, introText], some "u1-new")
  let away := ((replaced.point "main.tex").typeBlindly "xy").settle
  expect "a file that is replaced does not call anybody back" (texts away, away.workspace.current)
    (["xy" ++ mainText, introText], some "d1")
  for session in [made, left, refused, lost, stays, away] do expect "no mistakes with new files" session.browser.mistakes #[]

/-- A project that opens over a slow connection. -/
private def arrivingTests : Check Unit := do
  let server : Backend := { thesis with user := some "ada" }
  let invited : Backend := { server with projects := [], links := [{ role := .editor, secret := "good" }] }
  for (way, early) in [("its address", (Session.start server "#p1").serve.hear),
      ("a link", (Session.start invited "#join/good").serve.hear.serve.hear.serve.hear)] do
    let typed := (early.typeBlindly "xy\nz").settle
    expect s!"what is typed before a project is there gets nowhere, with {way}" (texts typed) [mainText, introText]
    check s!"then its main file has the keys, with {way}" typed.isInText
    let asked := ((early.press "k" command).typeBlindly "pl").settle.typeBlindly "ot"
    expect s!"unless the person has gone somewhere else, with {way}" (texts asked, asked.workspace.chooser.map (·.query))
      ([mainText, introText], some "plot")
    expect s!"no mistakes with {way}" (typed.browser.mistakes ++ asked.browser.mistakes) #[]

/-- Deleting files from the list. -/
private def clearingTests : Check Unit := do
  let start := openThesis
  let leaf (session : Session) (doc : DocId) : Option NodeId := session.host.page.bind (·.named (Files.leafName doc))
  let asked := (((start.click "chapters").point "intro.tex").settle.point "More for intro.tex").point "Delete"
  let deleted := (asked.point "Delete").settle
  expect "whoever deletes the open file sees another one" deleted.workspace.current (some "d1")
  expect "but stays in the list" deleted.browser.focused (leaf deleted "d1")
  let next := (deleted.press "Delete").settle
  check "so that the same key asks about the next one" (next.says "Delete “main.tex”?")
  expect "and deletes no letter" (next.stored "d1") mainText

/-- A name that is being typed for a file which goes. -/
private def renamingTests : Check Unit := do
  for (which, start) in [("the open file", writingIntro), ("another file", openThesis.click "chapters")] do
    let naming := ((start.point "More for intro.tex").point "Rename").typeBlindly "x"
    for (what, change) in [("it", TreeChange.delete "d3"), ("its folder", .delete "d2")] do
      let gone := (naming.rearrange "grace" change).settle
      let typed := (gone.typeBlindly "y.tex\nz").settle
      expect s!"the rest of a name for {which} gets into no text once {what} is gone" (texts typed) (texts start)

/-- Files that go while nobody here hears of it. -/
private def returningTests : Check Unit := do
  let away := (writingIntro.cut.rearrange "grace" (.delete "d3")).mend.reconnect
  let typed := (away.typeBlindly "cd\nef").settle
  expect "a file can go while somebody is offline" (texts typed) (texts writingIntro)
  let old := writingIntro.update.reconnect.ring .reload
  let renewed := ({ old with backend := { old.backend with tree := (old.backend.tree.change (.delete "d3")).getD ∅ } }).renew.settle
  let typed := (renewed.typeBlindly "cd\nef").settle
  expect "or while the page loads itself again" (texts typed) (texts writingIntro)
  check "which still says so after another time" ((typed.update.reconnect.ring .reload).renew.settle.says "The file that was open here is gone.")

/-- Fields that somebody is in when the server is replaced, and the page has to load itself again. -/
private def fillingTests : Check Unit := do
  let waits (session : Session) : Bool :=
    let session := session.ring .reload
    !session.isLeaving && session.browser.timers.contains Alarm.reload.timer
  let renew (session : Session) : Session := (session.ring .reload).renew.settle
  let nameOf (session : Session) : Option String := session.workspace.current.map session.workspace.nameOf
  let old := writingIntro.update.reconnect
  check "a page of an old build is about to load itself again" (old.ring .reload).isLeaving

  let naming := old.point "New file"
  check "it waits for a name that somebody is about to type" (waits naming)
  check "also in the middle of it" (waits (naming.typeBlindly "cha"))
  let named := ((naming.typeBlindly "cha").ring .reload).typeBlindly "pter.tex\n"
  check "but not after Enter" (named.ring .reload).isLeaving
  let made := renew named
  expect "then the next page makes the file and opens it" (nameOf made, texts made) (some "chapter.tex", texts writingIntro)
  let written := (made.typeBlindly "xy").settle
  expect "and it has what is typed from then on" (written.text, texts written) ("xy|", texts writingIntro)
  let left := renew ((naming.typeBlindly "a.tex").point "Source")
  check "a name that somebody leaves goes along as well" (left.workspace.files.leaves.any (·.node.name == "a.tex"))
  expect "but opens nothing" (nameOf left, left.isInText) (some "intro.tex", true)
  let other := ((old.point "More for intro.tex").point "Rename").typeBlindly "end"
  check "it waits for another name, too" (waits other)
  expect "which the file has after that" (nameOf (renew (other.typeBlindly "\n"))) (some "end.tex")
  check "whoever drops a name does not have to wait" (((naming.typeBlindly "cha").press "Escape").ring .reload).isLeaving

  let asked := (old.press "k" command).typeBlindly "pl"
  check "it waits for the palette" (waits asked)
  let people := (old.point "Share").settle
  check "and for somebody's name" (waits (people.typeBlindly "gra") && waits ((people.typeBlindly "gra").point "What they may do"))
  check "until that is closed" ((people.typeBlindly "gra").point "Done" |>.ring .reload).isLeaving

  let seeking := (old.press "f" command).typeBlindly "some"
  check "it waits as long as somebody types what to find" (waits seeking)
  let found := renew (seeking.point "Source")
  expect "after that, the search goes along" (found.workspace.source.finder.map (·.query), found.says "1 of 1", found.isInText)
    (some "some", true, true)
  let paper := openThesis { thesis with pdf := some (paperWith [["Words on paper", "and a few more words"]]) }
  let pane (session : Session) : Option NodeId :=
    (session.elements fun _ element => element.settings.contains ("aria-label", "PDF")).head?
  let seeking := ((paper.update.reconnect.moveFocus (pane paper)).press "f" command).typeBlindly "words"
  check "the same is true in the PDF" (waits seeking)
  let found := renew (seeking.moveFocus (pane seeking))
  let found := (found.ring .lookOn).ring .lookOn
  expect "where the search goes along, too" (found.workspace.viewer.search.map (·.query), found.says "1 of 2") (some "words", true)
  expect "and leaves the text alone" (texts (found.typeBlindly "xy\nz").settle) [mainText, introText]

  let away := old.dispatch .blur (old.browser.focused.getD 0) .none
  check "whoever is in another window can write on after that" (renew away).isInText
  let elsewhere := renew (old.moveFocus (old.called "New folder"))
  expect "whoever was not in the text has to go there first" (texts (elsewhere.typeBlindly "xy\nz").settle, elsewhere.isInText)
    (texts writingIntro, false)

  -- The search is there once they do not all fit into the window.
  let many : List ProjectInfo := (List.range 40).map fun index => { id := s!"q{index}", name := s!"Paper {index}", role := .owner }
  let start := openThesis { thesis with projects := thesis.projects ++ many }
  let list := (((start.cut.write "ab").click "Typeproof, all projects").settle.mend.update.ring .resend).settle
  check "the list of projects loads itself again" (list.ring .reload).isLeaving
  check "but waits for a search in it" (waits (list.point "Search the projects") && waits (list.fill "Search the projects" "the"))
  let project := (list.point "New project").typeBlindly "My pap"
  check "and for the name of a project" (waits project)
  let made := ((project.ring .reload).typeBlindly "er").click "Create" |>.settle
  expect "with which the next page opens" (made.isLeaving, made.renew.settle.workspace.project.name) (true, "My paper")
  let password := (((list.click "Account").settle.fill "What the password is for" "laptop").click "Make a password for Git").settle
  check "it does not take a password away that nobody gets to see again" (waits password)

  for session in [made, written, left, elsewhere, found, away, project, password] do
    expect "no mistakes when a page waits" session.browser.mistakes #[]

/-- The panel with the problems, which people close to go on writing. -/
private def closingTests : Check Unit := do
  let backend := { thesis with log := "(./main.tex\nLaTeX Warning: One.\n\n)\n", pdf := some (paperWith [["Words on paper"]]) }
  let list := (((openThesis backend).press "Enter" command).settle.typeBlindly "ab").settle
  let log := list.point "Full log"
  let panel := (list.elements fun _ element => element.settings.contains ("class", "log")).head?
  expect "the list opens and leaves the keyboard where it is, and the log takes it"
    (list.workspace.report.isOpen, list.isInText, log.isInText) (true, true, false)
  for (way, left) in [
      ("from the text", list.point "Close"), ("after a click beside its entries", (list.moveFocus panel).point "Close"),
      ("when nothing has the keyboard", (list.moveFocus none).point "Close"), ("in the status", list.point "Could not compile"),
      ("with Escape", (list.moveFocus (list.called "One")).press "Escape"),
      ("with Escape after such a click", (list.moveFocus panel).press "Escape"),
      ("from the log", log.point "Close"), ("with Escape in the log", log.press "Escape")] do
    expect s!"closing it {way} leads back to where somebody wrote"
      (left.workspace.report.isOpen, left.isInText, (left.typeBlindly "c").settle.stored "d1") (false, true, "abc" ++ mainText)
    expect s!"without mistakes {way}" left.browser.mistakes #[]
  let back := ((list.moveFocus panel).point "Full log").point "Problems"
  expect "going from the log to the list does that, too" (back.workspace.report.isOpen, back.isInText) (true, true)
  let tab := log.called "Problems"
  expect "but whoever got there with the keyboard goes on from there" ((log.moveFocus tab).click "Problems").browser.focused tab
  let pdf := (list.elements fun _ element => element.settings.contains ("aria-label", "PDF")).head?
  expect "whoever has gone to the PDF meanwhile stays there" ((list.moveFocus pdf).point "Close").browser.focused pdf
  check "Escape in the text leaves the list open" (list.press "Escape").workspace.report.isOpen
  let seeking := (list.press "f" command).moveFocus (list.called "One")
  let left := seeking.press "Escape"
  expect "and in the list the search in the text" (left.workspace.report.isOpen, left.workspace.source.finder.isSome) (false, true)

def focusingTests : Check Unit := do
  vanishingTests
  closingTests
  succeedingTests
  overwritingTests
  choosingTests
  makingTests
  arrivingTests
  clearingTests
  renamingTests
  returningTests
  fillingTests

end WebTests
