import Tests.Web.Client
import Web.Parts

/-! How long the document is, and what is selected in it, and what authors' own commands stand for in titles. -/

open Web Collab

namespace WebTests

/-- Files, what each reads, the main one, and what the document is made of. -/
private def partTests : Check Unit := do
  for (name, files, root, expected) in ([
      ("a file without its extension", [("main.tex", ["intro"]), ("intro.tex", [])], "main.tex", ["main.tex", "intro.tex"]),
      ("one that has none", [("main.tex", ["intro"]), ("intro", [])], "main.tex", ["main.tex", "intro"]),
      ("the order, and a file that is read twice", [("a.tex", ["c.tex", "b", "c"]), ("b.tex", ["d"]), ("c.tex", []), ("d.tex", [])], "a.tex",
        ["a.tex", "c.tex", "b.tex", "d.tex", "c.tex"]),
      ("files next to the main one, and at the top", [("paper/main.tex", ["part", "shared", "../shared", "./sub/part"]), ("part.tex", []),
        ("paper/part.tex", []), ("shared.tex", []), ("paper/sub/part.tex", ["figure"]), ("paper/sub/figure.tex", [])], "paper/main.tex",
        ["paper/main.tex", "paper/part.tex", "shared.tex", "shared.tex", "paper/sub/part.tex", "paper/sub/figure.tex"]),
      ("other capitals", [("main.tex", ["Chapters/Intro"]), ("chapters/intro.tex", [])], "main.tex", ["main.tex", "chapters/intro.tex"]),
      ("what is missing or outside", [("main.tex", ["gone", "../main", "/main", "main"])], "main.tex", ["main.tex"]),
      ("files that read each other", [("a.tex", ["b"]), ("b.tex", ["a", "c"]), ("c.tex", [])], "a.tex", ["a.tex", "b.tex", "c.tex"])
      ] : List (String × List (String × List String) × String × List String)) do
    let paths := (files.map fun (path, _) => (path, path)).toArray
    let parts := Parts.of paths root fun path => { reads := ((files.lookup path).getD []).map (·, none) }
    expect s!"the parts of a document: {name}" (parts.toList.map (·.1)) expected

private def longText : String := "\\documentclass{article}\n\\newcommand{\\pkg}[1]{\\textsf{#1}}\n\\begin{document}\n\\title{On words}\n\
  \\begin{abstract}Three short words.\\end{abstract}\n\\input{chapters/intro}\n\\end{document}\n"

private def unitsText : String := "\\section{Using \\pkg{siunitx}}\n\\label{sec:units}\nIt has $x$ five plain words.\n\
  \\begin{tabular}{l} one & two \\end{tabular}\n"

/-- A document in two files, and one more that is no part of it. -/
private def paper : Backend where
  tree := (FileTree.ofList [
    ("d1", { parent := none, name := "main.tex", kind := .file }),
    ("d2", { parent := none, name := "chapters", kind := .folder }),
    ("d3", { parent := some "d2", name := "intro.tex", kind := .file }),
    ("d4", { parent := none, name := "plot.png", kind := .file }),
    ("d5", { parent := none, name := "reply.tex", kind := .file }),
    ("d6", { parent := none, name := "notes.txt", kind := .file })]).getD ∅
  docs := .ofList [("d1", .ofText (.ofString longText)), ("d3", .ofText (.ofString unitsText)),
    ("d5", .ofText (.ofString "Dear editor, thank you.\n")), ("d6", .ofText (.ofString "Nothing counts here.\n"))]

/-- What the status line says about the length of the document. -/
private def length? (session : Session) : Option String := do
  let node ← (session.elements fun _ element => element.settings.contains ("title", "Show or hide the word count")).head?
  return session.words node

/-- The rows of the word count. -/
private def rows (session : Session) : List (List String) :=
  (session.elements fun _ element => element.tag == "tr").map fun row =>
    (((session.browser.nodes[row]?).elim #[] (·.children)).map (session.words ·)).toList

/-- The status line, and the numbers behind it. -/
private def lengthTests : Check Unit := do
  for (number, expected) in [(0, "0"), (999, "999"), (1000, "1,000"), (1002003, "1,002,003"), (12045, "12,045")] do
    expect s!"{number} is easy to read" (Count.written number) expected
  let session := openThesis paper
  expect "the status line says how long the document is" (length? session) (some "12 words")
  let card := (session.click "12 words").settle
  expect "a click on that shows where its words are" (rows card) [["", "This file", "Document"], ["Text", "0", "5"], ["Abstract", "3", "3"],
    ["Headings", "2", "4"], ["Total", "5", "12"], ["Tables", "0", "2"]]
  let typed := card.write "% not\nOne more "
  expect "it follows what is written" (length? typed, (rows typed)[1]?) (some "14 words", some ["Text", "2", "7"])
  let read := (card.click "chapters").click "intro.tex" |>.settle
  expect "a part of the document has a number of its own" (length? read, (rows read)[1]?) (some "12 words", some ["Text", "5", "5"])
  let selected := read.press "a" command
  expect "what is selected is counted, too" (length? selected, (rows selected).head?, (rows selected)[3]?)
    (some "7 of 12 words", some ["", "Selected", "This file", "Document"], some ["Headings", "2", "2", "4"])
  let written := (selected.remote "grace" "d1" [.insert "Hers "]).settle
  expect "others write, and it goes up" (length? written) (some "7 of 13 words")
  let finding := (selected.press "f" command).press "Escape"
  expect "Escape closes it last" ((rows finding).isEmpty, finding.workspace.source.finder.isSome, rows (finding.press "Escape")) (false, false, [])

  let reply := (session.click "reply.tex").settle
  expect "a file that is no part of the document counts for itself" (length? reply) (some "4 words")
  expect "beside the document" ((rows (reply.click "4 words"))[1]?) (some ["Text", "4", "5"])
  let notes := ((session.click "notes.txt").settle.press "a" command).click "12 words"
  expect "what is no source has no words" (rows notes).head? (some ["", "Document"])
  let versions := (card.click "Earlier versions of this file").settle
  expect "nor do earlier versions" (length? versions, rows versions) (none, [])
  let found := ((session.press "k" command).fill "Go to a file or run a command" "word count").press "Enter"
  expect "the palette has it, too" (rows found).length 6
  let pictures := openThesis { thesis with tree := (FileTree.ofList [("d4", { parent := none, name := "plot.png", kind := .file })]).getD ∅ }
  expect "a project without a source has no length" (length? pictures, (pictures.workspace.choices.any (·.name == "Show or hide the word count")))
    (none, false)
  expect "no mistakes with the count" (typed.browser.mistakes ++ written.browser.mistakes ++ reply.browser.mistakes ++
    notes.browser.mistakes ++ versions.browser.mistakes ++ found.browser.mistakes) #[]

/-- Titles with commands that the authors have defined in another file. -/
private def titleTests : Check Unit := do
  let intro := ((openThesis paper).click "chapters").click "intro.tex" |>.settle
  check "the outline says what own commands stand for" (intro.says "Using siunitx") fun _ => intro.words
  let referring := ((intro.press "ArrowDown" command).write "\\ref{").settle
  check "so do the labels that are offered" (referring.says "Section · Using siunitx") fun _ => referring.words
  let changed := (referring.remote "grace" "d1" [.retain 53, .insert "the "]).settle.happen (.timer Alarm.readIndex.timer) |>.settle
  check "another definition says something else" (changed.says "Section · Using the siunitx") fun _ => changed.words
  expect "no mistakes with titles" changed.browser.mistakes #[]

def countTests : Check Unit := do
  partTests
  lengthTests
  titleTests

end WebTests
