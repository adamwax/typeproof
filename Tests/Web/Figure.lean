import Tests.Web.Client
import Tests.Web.Editor
import Web.Report

/-! Pictures that are put into the source: what is written for them, and what is uploaded. -/

open Web Collab

namespace WebTests

private def showing (text : String) (paths : List String) (keys : List Action := []) : String :=
  let editor := marked text
  let (editor, _) := editor.showPictures editor.selections.main.head paths (["fig:old", "fig:old-2"].contains ·)
  show_ (keys.foldl (fun editor key => (editor.perform key).1) editor)

private def figure (path label : String) (caption : String := "|") (indent : String := "") : String :=
  let shown := if path.endsWith ".svg" then s!"\\includesvg[width=0.8\\linewidth]\{{path.dropSuffix ".svg"}}"
    else s!"\\includegraphics[width=0.8\\linewidth]\{{path}}"
  "\n".intercalate <| ["\\begin{figure}[htbp]", "  \\centering", s!"  {shown}",
    s!"  \\caption\{{caption}}", s!"  \\label\{{label}}", "\\end{figure}"].map (indent ++ ·)

private def writingTests : Check Unit := do
  for (before, paths, result) in ([
      ("|", ["a.png"], figure "a.png" "fig:a"),
      ("One.\n|\nTwo.", ["figures/a b.png"], s!"One.\n\n{figure "figures/a b.png" "fig:a-b"}\n\nTwo."),
      ("One.\n\n|\n\nTwo.", ["a.png"], s!"One.\n\n{figure "a.png" "fig:a"}\n\nTwo."),
      ("One |two\nthree.", ["a.png"], s!"One two\n{figure "a.png" "fig:a"}\nthree."),
      ("  One|", ["a.png"], s!"  One\n{figure "a.png" "fig:a" (indent := "  ")}"),
      ("|", ["old.png"], figure "old.png" "fig:old-3"),
      ("|", ["a.png", "b/a.pdf"], s!"{figure "a.png" "fig:a"}\n{figure "b/a.pdf" "fig:a-2" (caption := "")}"),
      ("|", ["b/a.svg"], figure "b/a.svg" "fig:a"),
      ("\\includesvg{ol|}", ["b/a.svg"], "\\includesvg{b/a|}"),
      ("\\begin{figure}\n  |\n\\end{figure}", ["a.svg"], "\\begin{figure}\n  \\includesvg[width=\\linewidth]{a}|\n\\end{figure}"),
      ("\\begin{figure}\n  |\n\\end{figure}", ["a.png"],
        "\\begin{figure}\n  \\includegraphics[width=\\linewidth]{a.png}|\n\\end{figure}"),
      ("\\begin{figure*}[t]|\n\\end{figure*}", ["a.png", "b.png"], "\\begin{figure*}[t]\n  \\includegraphics[width=\\linewidth]{a.png}\n" ++
        "  \\includegraphics[width=\\linewidth]{b.png}|\n\\end{figure*}"),
      ("\\begin{figure}\n\\end{figure}|", ["a.png"], s!"\\begin\{figure}\n\\end\{figure}\n{figure "a.png" "fig:a"}"),
      ("\\includegraphics{|}.", ["figures/a.png"], "\\includegraphics{figures/a.png|}."),
      ("\\includegraphics[width=3cm]{old|.png}", ["a.png"], "\\includegraphics[width=3cm]{a.png|}")] : List (String × List String × String)) do
    expect s!"{paths} in {repr before}" (showing before paths) result
  expect "Tab goes on to the label" (showing "|" ["a.png"] (typing "Hi" ++ [.indent] ++ typing "1"))
    (figure "a.png" "fig:a1|" (caption := "Hi"))
  expect "and then below" (showing "|" ["a.png"] [.indent, .indent]) s!"{figure "a.png" "fig:a" (caption := "")}|"
  expect "undoing takes it all back" (showing "One |two" ["a.png"] [.undo]) "One two|"

private def freeNameTests : Check Unit := do
  for (name, free) in [("image.png", "image-3.png"), ("plot 5%.v2.pdf", "plot 5-.v2.pdf"), ("a#b~c", "a-b-c")] do
    expect s!"a name for {name}" (Figure.nameFor name ["image.png", "image-2.png"].contains) free
  let home (nodes : List (DocId × Node)) : Option DocId := Figure.folder ((FileTree.ofList nodes).getD ∅)
  let at_ (parent : Option DocId) (name : String) (kind : NodeKind := .file) : Node := { parent, name, kind }
  let folders := [("f", at_ none "Figures" .folder), ("o", at_ none "other" .folder)]
  expect "the first picture goes into a folder that is there for it" (home folders) (some "f")
  expect "the next ones to where most of them are"
    (home (folders ++ [("1", at_ none "a.png"), ("2", at_ (some "o") "a.png"), ("3", at_ (some "o") "b.PDF"), ("4", at_ (some "f") "a.csv")]))
    (some "o")
  expect "which can be the top" (home (folders ++ [("1", at_ none "a.png")])) none

private def packageTests : Check Unit := do
  for (before, result) in [
      ("\\documentclass[\n  a4paper]{article} % paper\n\n\\begin{document}\n|\\end{document}",
        "\\documentclass[\n  a4paper]{article} % paper\n\\usepackage{graphicx}\n\n\\begin{document}\n|\\end{document}"),
      ("\\documentclass{article}\n\\usepackage{a}\n% \\usepackage{b}\n\\begin{document}|",
        "\\documentclass{article}\n\\usepackage{a}\n\\usepackage{graphicx}\n% \\usepackage{b}\n\\begin{document}|"),
      ("\\documentclass{article}\n\\usepackage{a,graphicx}\n\\begin{document}|",
        "\\documentclass{article}\n\\usepackage{a,graphicx}\n\\begin{document}|"),
      ("\\section{A part}|", "\\section{A part}|")] do
    expect s!"the package for pictures in {repr before}" (show_ ((marked before).loadPackages ["graphicx"]).1) result

private def bringingTests : Check Unit := do
  let image (name : String) (id : Nat := 7) (size : Nat := 3) : File := { id, name, size, mediaType := "image/png" }
  let paste (session : Session) (files : Array File) (text : String := "") : Session :=
    session.withNode "Source" fun node => session.dispatch .paste node (.transfer none text files)
  let over (session : Session) (kind : EventKind) (detail : Pointer → Detail) (row : Nat) : Session :=
    match session.elements fun _ element => element.settings.contains ("class", "paper") with
    | [node] => session.dispatch kind node (detail { x := 5, y := 5, offsetX := 80, offsetY := 22 * row.toFloat + 5 })
    | _ => { session with browser := session.browser.mistake "there is no text" }
  let uploads (session : Session) : List String :=
    (session.backend.requests.filter (·.startsWith "POST /api/projects/p1/files")).reverse.map (·.drop 28 |>.copy)
  let withPackage := mainText.replace "{article}" "{article}\n\\usepackage{graphicx}"
  let session := (openThesis.press "ArrowDown").press "ArrowDown"

  let pasted := paste session #[image "image.png"]
  expect "a picture shows below the line with the caret" pasted.text
    (withPackage.replace "{chapters/intro}" s!"\{chapters/intro}\n{figure "image.png" "fig:image"}")
  let twice := (paste pasted #[image "image.png"]).settle
  expect "one on its way keeps its name" (uploads twice) ["name=image.png", "name=image-2.png"]
  let taken := (paste session #[image "plot.png"]).settle
  expect "and so does one that is there" (uploads taken) ["name=plot-2.png"]

  let cells := paste session #[image "image.png"] "1\t2"
  check "cells come as text and not as their picture" ((cells.text.splitOn "\n1\t2|\\input").length == 2 && cells.browser.other.contains (.forgetFile 7))
  expect "without an upload" (uploads cells.settle) []
  let copied := paste session #[image "a.png"] "/home/ada/a.png"
  expect "a file that was copied is not its name" (uploads copied.settle) ["name=a.png"]

  let offline := paste session.lose #[image "image.png"]
  check "nothing goes up offline" (offline.says "You are offline." && offline.browser.other.contains (.forgetFile 7))
  expect "and nothing is written" offline.text session.text
  let large := paste session #[image "a.png" (size := 67108865)]
  check "what is too large stays here" (large.says "“a.png” is left out" && large.text == session.text)
  let viewer := openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  let viewer := (paste viewer #[image "image.png"]).settle
  check "a reader changes nothing" (viewer.text == "|" ++ mainText && uploads viewer == [])

  let hovering := over session .dragOver .pointer 1
  let isMarked (session : Session) : Bool :=
    !(session.elements fun _ element => element.settings.contains ("class", "landing")).isEmpty
  check "a line shows where it would go" (isMarked hovering)
  check "until it is dragged away" !(isMarked (hovering.happen (.timer Alarm.endDrag.timer)))
  let dropped := over hovering .drop (.transfer · "" #[image "photo.jpg", image "data.csv" 8]) 1
  check "a picture goes where it is dropped" ((dropped.text.splitOn s!"\\begin\{document}\n{figure "photo.jpg" "fig:photo"}\n").length == 2 &&
    !isMarked dropped)
  expect "along with other files" (uploads dropped.settle) ["name=photo.jpg", "name=data.csv"]
  let address := over session .drop (.transfer · "https://example.org/photo.jpg" #[image "photo.jpg"]) 1
  expect "a picture from another page comes without its address" address.text dropped.text
  let words := over session .drop (.transfer · "words" #[]) 1
  check "words can be dropped too" (words.text.contains "words|")

  let dragged := session.withNode "plot.png" fun node => session.dispatch .dragStart node (.pointer default)
  let dragged := over dragged .drop (.transfer · "" #[]) 1
  check "so can a picture from the list" (dragged.text.contains (figure "plot.png" "fig:plot"))
  expect "which is there already" (uploads dragged.settle) []

  let chapter := (((session.press "k" command).fill "Go to a file or run a command" "intr").press "Enter").settle
  let chapter := (chapter.announce (.commands "/api/projects/p1/commands/1")).settle
  let chapter := paste chapter #[image "image.png"]
  check "a chapter cannot load the package" (chapter.says "Add \\usepackage{graphicx} to main.tex.")
  expect "no mistakes with pictures"
    (pasted.browser.mistakes ++ twice.browser.mistakes ++ dropped.browser.mistakes ++ dragged.browser.mistakes ++ chapter.browser.mistakes) #[]

/-- Drawings that a document shows like photos, and what the list of problems says then. -/
private def drawingTests : Check Unit := do
  let nodes : List (DocId × Node) := [("f", { parent := none, name := "figures", kind := .folder }),
    ("1", { parent := some "f", name := "plot.svg", kind := .file })]
  let files := ({} : Files).withTree ((FileTree.ofList nodes).getD ∅)
  let said (log : String) : Array String := (({} : Report).next false log false files.hasPicture).problems.map (·.message)
  let error (message source : String) : String := s!"(./main.tex\n! LaTeX Error: {message}\n\nl.5 {source}\n\n)\n"
  for (message, source, name) in [
      ("Unknown graphics extension: .svg.", "\\includegraphics[width=3cm]{figures/plot.svg}", "figures/plot"),
      ("Cannot determine size of graphic in figures/plot.svg (no BoundingBox).", "\\show{figures/plot}", "figures/plot"),
      ("File `./figures/plot' not found.", "\\includegraphics{./figures/plot}", "./figures/plot"),
      ("File `plot' not found.", "\\includegraphics{plot}", "plot")] do
    let start := s!"\\includegraphics cannot show {name}.svg."
    expect message (said (error message source)) #[s!"{start} Add \\usepackage\{svg}, and write \\includesvg\{{name}} instead."]
    expect s!"{message} With the package" (said s!"(svg.sty\nPackage: svg 2020/11/26 v2.02k (include SVG pictures)\n)\n{error message source}")
      #[s!"{start} Write \\includesvg\{{name}} instead."]
  for name in ["lot", "plot.pdf", "../plot"] do
    let message := s!"File `{name}' not found."
    expect message (said (error message "\\includegraphics{}")) #[message]

def figureTests : Check Unit := do
  writingTests
  drawingTests
  freeNameTests
  packageTests
  bringingTests

end WebTests
