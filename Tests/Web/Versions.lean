import Tests.Web.Focus

/-! What changed between two texts, and the versions of a file as the client shows them. -/

open Web Collab

namespace WebTests

def momentTests : Check Unit := do
  let today := (Moment.of 1797933600000 0).day
  for (time, offset, clock, american, day, americanDay) in [
      (1797933600000, 0, "10:00", "10:00 AM", "today", "today"),
      (1797933600000, 840, "00:00", "12:00 AM", "Wednesday 23 December", "Wednesday, December 23"),
      (1797895800000, 0, "23:30", "11:30 PM", "yesterday", "yesterday"),
      (1797895800000, 60, "00:30", "12:30 AM", "today", "today"),
      (1797357900000, -300, "13:05", "1:05 PM", "Tuesday 15 December", "Tuesday, December 15"),
      -- The clocks in New York go back an hour between these two.
      (1793512740000, -240, "01:59", "1:59 AM", "Sunday 1 November", "Sunday, November 1"),
      (1793512800000, -300, "01:00", "1:00 AM", "Sunday 1 November", "Sunday, November 1"),
      (1767225600000, 0, "00:00", "12:00 AM", "Thursday 1 January", "Thursday, January 1"),
      (1767225600000, -1, "23:59", "11:59 PM", "31 December 2025", "December 31, 2025"),
      (1709208000000, 0, "12:00", "12:00 PM", "29 February 2024", "February 29, 2024"),
      (0, -60, "23:00", "11:00 PM", "31 December 1969", "December 31, 1969")] do
    let moment := Moment.of time offset
    expect s!"{time} at {offset}" (moment.clock false, moment.dayName today false) (clock, day)
    expect s!"{time} at {offset} in America" (moment.clock true, moment.dayName today true) (american, americanDay)

/-- A line of a comparison. What is gone stands in `[-…-]`, and what was added in `{+…+}`. -/
def wordDiff : Diff.Shown → String
  | .skipped count => s!"… {count}"
  | .row (.same line) => line
  | .row (.gone line) => s!"[-{line}-]"
  | .row (.added line) => "{+" ++ line ++ "+}"
  | .row (.changed runs) => "~" ++ String.join (runs.toList.map fun { kept, gone, added } =>
      kept ++ (if gone.isEmpty then "" else s!"[-{gone}-]") ++ (if added.isEmpty then "" else "{+" ++ added ++ "+}"))

/-- Lines that have words in common now and then. -/
def someLines : Check (List String) := do
  let mut lines := []
  for _ in [0:(← random 0 14)] do
    let mut line := ""
    for _ in [0:(← random 0 6)] do
      line := line ++ (← pick #["a", "big ", " wheel", "$x$", "\\foo", "{", "}", "%", "é", "  ", "\t", "\\verb|a|", "数", "🧑‍🔬"])
    lines := line :: lines
  return lines

def changesTests : Check Unit := do
  for (what, old, new, expected) in [
      ("nothing", "a\nb", "a\nb", []),
      ("a word", "The cat sat.", "The dog sat.", ["~The [-cat-]{+dog+} sat."]),
      ("words side by side", "It is a cat now, we say.", "It was the dog now, we say.",
        ["~It [-is a cat-]{+was the dog+} now, we say."]),
      ("a command", "\\ref{a} and \\ref{b}", "\\eqref{a} and \\ref{c}",
        ["~[-\\ref-]{+\\eqref+}{a} and \\ref{[-b-]{+c+}}"]),
      ("a line of another kind", "The quick brown fox jumps.", "Quite other words here.",
        ["[-The quick brown fox jumps.-]", "{+Quite other words here.+}"]),
      ("a line at the end", "a\nb\nc\nd", "a\nb\nc\nd\n", ["… 2", "c", "d", "{++}"]),
      ("two places", "a\nb\nc\nd\ne\nf\ng\nh\ni", "b\nc\nd\ne\nf\ng\ni",
        ["[-a-]", "b", "c", "… 2", "f", "g", "[-h-]", "i"]),
      ("places close together", "a\nb\nc\nd\ne\nf", "b\nc\nd\ne", ["[-a-]", "b", "c", "d", "e", "[-f-]"]),
      ("lines that trade places", "one x\ntwo y\nthree z", "two y\nthree z\none x",
        ["[-one x-]", "two y", "three z", "{+one x+}"]),
      ("items", "\\item one thing\n\\item another thing", "\\item another thing\n\\item a third thing",
        ["[-\\item one thing-]", "\\item another thing", "{+\\item a third thing+}"]),
      ("a line put in a comment", "We say so.", "% We say so.", ["~{+% +}We say so."]),
      ("words without spaces", "机器学习是人工智能的分支", "机器学习是计算机科学的分支",
        ["~机器学习是[-人工智能-]{+计算机科学+}的分支"])] do
    expect s!"what changed with {what}"
      ((Diff.shown (Diff.compareLines (old.splitOn "\n") (new.splitOn "\n"))).toList.map wordDiff) expected

  let colours (rows : Array ChangeRow) : List (Fate × Highlight.Style × String) :=
    rows.toList.flatMap fun
      | .line _ _ _ strokes => strokes.toList.map fun { fate, style, text } => (fate, style, text)
      | .skipped .. => []
  let sheet (text : String) : Sheet := .ofBuffer (.ofString text) .tex 80
  expect "words keep the colours that they have in their own text"
    (colours (Changes.since "$a\nb c$ d" (sheet "$a$\nc d")))
    [(.kept, .delimiter, "$"), (.kept, .math, "a"), (.added, .delimiter, "$"), (.gone, .math, "b "), (.kept, .text, "c"),
      (.gone, .delimiter, "$"), (.kept, .text, " d")]

  for round in [0:3000] do
    let old ← someLines
    let mut new := old
    for _ in [0:(← random 0 3)] do
      let place ← random 0 new.length
      new := new.take place ++ (← someLines).take 2 ++ new.drop (place + (← random 0 2))
    let text := "\n".intercalate new
    let oldLines := ("\n".intercalate old).splitOn "\n"
    let newLines := text.splitOn "\n"
    let rows := Changes.since ("\n".intercalate old) (sheet text)
    let join (strokes : Array Stroke) (other : Fate) : Option String :=
      some (String.join ((strokes.filter (·.fate != other)).toList.map (·.text)))
    check s!"the shown lines are in both texts {round}" (rows.all fun
        | .line key number fate strokes =>
          (fate == .added || oldLines[key.toNat!]? == join strokes .added) &&
            (fate == .gone || number.bind (fun number => newLines[number - 1]?) == join strokes .gone)
        | .skipped .. => true) fun _ => s!"{repr old} {repr new} {repr rows}"
    check s!"and there are none if nothing changed {round}" (rows.isEmpty == (oldLines == newLines))
    let keys := rows.toList.map fun | .line key .. | .skipped key _ => key
    expect s!"each has a key of its own {round}" keys.eraseDups.length keys.length

/-! ### The versions of a file -/

def oldPaper : String := "\\section{Intro}\nThe engine adds.\nIt is fast.\n\nMore to come.\n"

/-- What `paper` says now. -/
def newPaper : String := "\\section{Introduction}\nThe engine adds numbers.\nIt is very fast.\n\nDone.\n"

/-- Ten in the morning of 22 December 2026, when it is eleven where the browser is. -/
def morning : Time := 1797933600000

/-- Puts other words in the place of some. Without any they go to the end. -/
def rewrite (document : Document) (origin : Origin) (words others : String) : Document :=
  let before := ((document.text.toString.splitOn words).headD "").length
  (document.submit origin document.revision [.retain before, .delete words.length, .insert others]).1

/-- The thesis with a main file that two people wrote on three days. -/
def paper : Backend :=
  let minutes := 60000
  let edits : List (UserId × SessionId × Time × String × String) := [
    ("ada", "", 4 * 1440 + 48, "", oldPaper),
    ("grace", "g", 11 * 60 + 10, "adds", "adds numbers"),
    ("grace", "g", 10 * 60 + 50, "is fast", "is very fast"),
    ("ada", "a", 115, "come", "come soon"),
    ("grace", "g", 115, "Intro", "Introduction"),
    ("ada", "a", 30, "More to come soon", "Done")]
  let document := edits.foldl (init := Document.ofText (.ofString "")) fun document (author, session, ago, words, others) =>
    rewrite document { author, session, time := morning - ago * minutes } words others
  { thesis with now := morning, docs := thesis.docs.insert "d1" document }

/-- The elements with one of these classes. The words of their parts are a space apart. -/
def ofClass (session : Session) (kinds : List String) : List String :=
  (session.elements fun _ element => kinds.contains ((element.settings.lookup "class").getD "")).map fun node =>
    let element := (session.browser.nodes[node]?).getD {}
    " ".intercalate ((if element.text.isEmpty then [] else [element.text]) ++ element.children.toList.map (session.words ·))

def listed (session : Session) : List String := ofClass session ["day", "version", "version here"]

def chosen (session : Session) : List String := ofClass session ["version here"]

/-- What the page shows of the changes. Lines of the text now go with their numbers. -/
def compared (session : Session) : List String :=
  let kinds := ["change", "change gone", "change added", "skipped"]
  (session.elements fun _ element => kinds.contains ((element.settings.lookup "class").getD "")).map fun node =>
    let element := (session.browser.nodes[node]?).getD {}
    let number := ((element.settings.lookup "data-line").map (· ++ " ")).getD ""
    number ++ element.text ++ String.join (element.children.toList.map fun child =>
      match (session.browser.nodes[child]?).map (·.tag) with
      | some "del" => s!"[-{session.words child}-]"
      | some "ins" => "{+" ++ session.words child ++ "+}"
      | _ => session.words child)

/-- Whether the source and the PDF are on the page. -/
def showsText (session : Session) : Bool :=
  ["input", "viewer"].all fun name => (session.host.page.bind (·.named name)).isSome

def openVersions (session : Session) : Session := (session.click "Earlier versions of this file").settle

/-- The second passes that the client waits for before it takes in what others edited. -/
def wait (session : Session) : Session := (session.happen (.timer Alarm.refreshVersions.timer)).settle

def versionTests : Check Unit := do
  let start := openThesis paper
  expect "the paper is as they left it" start.text ("|" ++ newPaper)
  let session := openVersions start
  expect "versions are listed by day, with the time here and their authors" (listed session)
    ["Today", "10:30 ada now", "09:05 ada, grace", "00:10 grace", "Yesterday", "23:50 grace", "Friday 18 December", "10:12 ada"]
  expect "the last one before the text now is chosen" (chosen session) ["09:05 ada, grace"]
  check "the page says since when" (session.says "Changes since today at 09:05") fun _ => session.words
  expect "and what has changed" (compared session)
    ["2 lines without changes", "3 It is very fast.", "4 ", "[-More to come soon.-]", "5 {+Done.+}", "6 "]
  check "in place of the text and the PDF" (showsText start && !showsText session)
  expect "the keys go to the list" session.browser.focused (session.host.page.bind (·.named "chosen version"))

  let first := (session.click "10:12ada").settle
  check "another version can be chosen" (first.says "Changes since Friday 18 December at 10:12")
  expect "and compared" (compared first) ["1 \\section{[-Intro-]{+Introduction+}}", "2 The engine adds{+ numbers+}.",
    "3 It is {+very +}fast.", "4 ", "[-More to come.-]", "5 {+Done.+}", "6 "]
  let walk (keys : List String) : List String × Session :=
    keys.foldl (init := ([], first)) fun (seen, session) key =>
      let session := (session.press key).settle
      (seen ++ chosen session, session)
  let (seen, walked) := walk ["ArrowUp", "ArrowUp", "End", "ArrowDown", "Home", "ArrowUp"]
  expect "the arrow keys go through them" seen
    ["23:50 grace", "00:10 grace", "10:12 ada", "10:12 ada", "10:30 ada now", "10:30 ada now"]
  check "the newest is the text now" (walked.says "This is the text now" && !walked.says "Changes since" &&
    (walked.called "Restore this version").isNone)
  let hasty := (["ArrowUp", "ArrowUp", "ArrowUp"].foldl (·.press ·) first)
  expect "only one text is on its way at a time" hasty.outgoing.length 1
  check "and the last choice counts" (hasty.settle.says "Changes since today at 09:05")

  let edited := (first.remote "grace" "d1" [.insert "% new\n"]).remote "grace" "d1" [.retain 6, .insert "% two\n"]
  let edited := edited.settle
  expect "what others write does not show at once" (compared edited) (compared first)
  expect "it does once a second has passed" ((compared (wait edited)).take 3)
    ["1 {+% new+}", "2 {+% two+}", "3 \\section{[-Intro-]{+Introduction+}}"]
  expect "and is in the list" ((listed (wait edited)).take 3) ["Today", "11:00 grace now", "10:30 ada"]
  expect "the choice stays" (chosen (wait edited)) ["10:12 ada"]
  let ended := (session.press "Home").settle
  let grown := { ended with backend := { ended.backend with now := morning - 25 * 60000 } }
  let grown := (wait ((grown.remote "grace" "d1" [.insert "x"]).settle)).settle
  expect "a choice of the text now does not hold on to it" (chosen grown, (listed grown).take 3)
    (["10:30 ada"], ["Today", "10:35 grace now", "10:30 ada"])
  expect "and what came after it shows" (compared grown) ["1 {+x+}\\section{Introduction}", "2 The engine adds numbers.",
    "3 It is very fast.", "3 lines without changes"]

  let restored := (first.click "Restore this version").settle
  expect "a restore brings the text back" (restored.stored "d1", restored.text) (oldPaper, "|" ++ oldPaper)
  check "in front of the person who asked for it" (showsText restored &&
    restored.says "The version from Friday 18 December at 10:12 is back.") fun _ => restored.words
  let again := openVersions restored
  expect "it is a version of its own" ((listed again).take 3) ["Today", "11:00 ada now", "10:30 ada"]
  expect "next to what it replaced" (chosen again) ["10:30 ada"]
  let undone := (again.click "Restore this version").settle
  expect "which can be brought back in the same way" (undone.stored "d1") newPaper
  let busy := (((first.click "Restore this version").press "k" command).typeBlindly "pl").settle.typeBlindly "ot"
  expect "a restore that comes late leaves the palette its keys" (busy.stored "d1", busy.workspace.chooser.map (·.query))
    (oldPaper, some "plot")
  let once := (first.click "Restore this version").click "Restore this version"
  expect "a restore is asked for once" once.outgoing.length 1

  let reader := openThesis { paper with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  let reader := openVersions reader
  expect "readers see the same" (listed reader, compared reader) (listed session, compared session)
  check "but cannot restore" (reader.called "Restore this version").isNone

  let lost := first.lose
  expect "the comparison stays when the connection is lost" (compared lost) (compared first)
  let lost := lost.click "09:05ada, grace"
  check "another one has to wait" (lost.says "You are offline" && !lost.says "Changes since")
  let back := lost.reconnect
  expect "until the connection is back" (chosen back, compared back) (chosen session, compared session)
  let cut := (first.click "Restore this version").lose.reconnect
  expect "a restore that got lost has not happened" (cut.stored "d1", compared cut) (newPaper, compared first)
  check "and can be asked for again" ((cut.click "Restore this version").settle.stored "d1" == oldPaper)

  let refuse (session : Session) : Session :=
    ({ session with outgoing := [] }.announce (.failed "The history of main.tex is broken.")).settle
  let refused := refuse (session.click "10:12ada")
  check "a version that cannot be read says why" (refused.says "This version cannot be shown" &&
    refused.says "The history of main.tex is broken." && refused.host.app.notice.isNone)
  check "and does not keep others from being read" ((refused.click "00:10grace").settle.says "Changes since today at 00:10")
  let refused := refuse (start.click "Earlier versions of this file")
  check "neither can a list that is not there be shown" (refused.says "The versions cannot be shown")
  let refused := refuse (first.click "Restore this version")
  check "a refused restore says why" (refused.host.app.notice.any (·.startsWith "The history") && compared refused == compared first)

  let closed := (first.press "Escape").settle
  check "Escape goes back to the text" (closed.text == start.text && showsText closed)
  expect "and to typing in it" closed.browser.focused (closed.host.page.bind (·.named "input"))
  let other := ((first.click "chapters").click "intro.tex").settle
  expect "so does another file" other.text ("|" ++ introText)
  let compiled := (first.press "Enter" command).settle
  check "and compiling" (showsText compiled && compiled.backend.roots.length == start.backend.roots.length + 1)
  let gone := (first.announce (.treeChanged "grace" (.delete "d1"))).settle
  check "versions go with their file" ((gone.called "Versions of this file").isNone && (gone.called "main.tex").isNone &&
    gone.says "grace has deleted “main.tex”.")

  let young := openVersions (((start.click "New file").fill "Name" "new.tex").press "Enter").settle
  check "a new file has no versions" (young.says "No versions yet")
  let young := openVersions (((young.press "Escape").write "One.").settle)
  check "and one once something is in it" (listed young == ["Today", "11:00 ada now"] && young.says "Earlier versions are listed here")
  let american := openVersions ((Session.start { paper with user := some "ada" } "#p1" "en-US").settle)
  expect "Americans read the time in their way" ((listed american).drop 4) ["Yesterday", "11:50 PM grace", "Friday, December 18", "10:12 AM ada"]
  for session in [walked, grown, undone, reader, back, cut, refused, closed, other, compiled, gone, young] do
    expect "no mistakes with versions" session.browser.mistakes #[]

/-- Two people write while one of them looks at versions and restores some. In the end both have the same text, and
the comparison is one with that. -/
def restoringTests : Check Unit := do
  for round in [0:60] do
    let mut session := openThesis paper
    for _ in [0:(← random 10 60)] do
      let length := (session.stored "d1").length
      let position ← random 0 length
      let isOpen := session.workspace.versions.isSome
      match ← random 0 11 with
      | 0 | 1 => unless isOpen do session := session.write (← pick #["a", "bc", "d\n", "{"])
      | 2 | 3 =>
        if isOpen then session := session.press (← pick #["ArrowDown", "ArrowUp", "End", "Home", "Escape"])
        else session := session.click "Earlier versions of this file"
      | 4 =>
        let button := session.called "Restore this version"
        let isEnabled := (button.bind (session.browser.nodes[·]?)).any fun element => (element.settings.lookup ".disabled").isNone
        if isEnabled then session := session.click "Restore this version"
      | 5 | 6 => session := session.remote "grace" "d1" [.retain position, .insert (← pick #["X", "Y\nZ"])]
      | 7 => session := { session with backend := { session.backend with now := session.backend.now + (← random 0 900000) } }
      | 8 | 9 => session := session.serve
      | _ => session := session.hear
      if (← random 0 40) == 0 then session := session.lose.happen (.timer Alarm.reconnect.timer)
      if (← random 0 9) == 0 then session := session.happen (.timer Alarm.refreshVersions.timer)
    session := wait session.settle
    expect s!"both have the same text after restores {round}" (session.text.replace "|" "") (session.stored "d1")
    if let some versions := session.workspace.versions then
      let document := (session.backend.docs["d1"]?).getD default
      check s!"the list is that of the server {round}" (versions.all.map (·.toList.reverse) == some document.versions)
      check s!"one of them is chosen {round}" (document.versions.any (versions.chosen == some ·.revision))
      if versions.chosen != versions.newest then
        let old := ((versions.chosen.bind document.textAt).map (·.toString)).getD "?"
        expect s!"its text is compared with the text now {round}" (versions.compared.map (·.2)) (some old)
        if let some file := session.workspace.source.shown? then
          check s!"line by line {round}" (versions.changes == Changes.since old file.editor.sheet)
    expect s!"no mistakes with restores {round}" session.browser.mistakes #[]

end WebTests
