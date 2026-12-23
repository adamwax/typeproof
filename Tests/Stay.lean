import Pdf.Embed
import Pdf.Reader
import Pdf.Sources
import Tests.Server.Check
import Tex.Live
import Tex.Orders

/-!
An engine that stays, beside one that starts anew for each pass. While somebody changes a document at random, both have to write the
same files, byte for byte. When somebody types, each letter has to show up on a page, which then has to be as in the next whole PDF.

    lake exe test-stay [ROUNDS [SEED [DIR ROOT]]]

It needs a TeX Live with the packages of the document, which is one of `Tests/Sources` if none is named, and the formats that
`lake exe latex-format` makes. Without a name, there is also one for XeLaTeX, and one whose pages go to a DVI file.
-/

open System (FilePath)
open Tests.Server (Checks check)
open Tex (Order Place Report)

namespace Tests.Stay

/-! ## The engines -/

/-- Writes a file into a folder that may not be there yet. -/
def put (path : FilePath) (bytes : ByteArray) : IO Unit := do
  path.parent.forM IO.FS.createDirAll
  IO.FS.writeBinFile path bytes

/-- All files in a folder and in those inside it, by their paths there. -/
def filesIn (folder : FilePath) : IO (Array (String × ByteArray)) := do
  let files ← (← folder.walkDir).filterMapM fun file => do
    if ← file.isDir then return none
    return some ((file.toString.drop (folder.toString.length + 1)).copy, ← IO.FS.readBinFile file)
  return files.qsort (·.1 < ·.1)

/-- What it takes to run the engine on a document. -/
structure Bench where
  engine : FilePath
  trees : Array FilePath
  format : FilePath
  input : FilePath
  root : String
  options : Array String := #[]

namespace Bench

def arguments (bench : Bench) (output : FilePath) (options : Array String := #[]) : Array String :=
  #["--input", bench.input.toString, "--output", output.toString] ++ bench.trees.flatMap (#["--texmf", ·.toString]) ++
    #["--format", bench.format.toString, "--sources"] ++ bench.options ++ options ++ #[bench.root]

/-- Where a pass leaves a file that is called like the document. -/
def file (bench : Bench) (output : FilePath) (extension : String) : FilePath :=
  output / (FilePath.mk bench.root).withExtension extension

end Bench

/-- Both engines take this for the time at which they start. -/
def clock : Array (String × Option String) := #[("SOURCE_DATE_EPOCH", some "1700000000")]

/-- Runs a new engine for one pass. Returns its exit code and what it writes on the terminal. That need not be UTF-8, since TeX ends
lines that are too long within a character, if need be. -/
def Bench.pass (bench : Bench) (output : FilePath) (options : Array String := #[]) : IO (Nat × ByteArray) := do
  let engine ← IO.Process.spawn {
    cmd := bench.engine.toString, args := bench.arguments output options, env := clock, stdin := .null, stdout := .piped }
  let terminal ← engine.stdout.readBinToEnd
  return ((← engine.wait).toNat, terminal)

/-- An engine that stays. -/
structure Living where
  child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }
  /-- The number of its last order. -/
  last : IO.Ref Nat
  /-- What it has said about a whole pass while somebody waited for a page. -/
  early : IO.Ref (List (Report × ByteArray))

namespace Living

def start (bench : Bench) (output : FilePath) (options : Array String := #[]) : IO Living := do
  let child ← IO.Process.spawn {
    cmd := bench.engine.toString, args := bench.arguments output (#["--stay"] ++ options), env := clock, stdin := .piped, stdout := .piped }
  return { child, last := ← IO.mkRef 0, early := ← IO.mkRef [] }

variable (living : Living)

def send (order : Order) (bytes : ByteArray := .empty) : IO Unit := do
  living.child.stdin.write (s!"{order.line}\n".toUTF8 ++ bytes)
  living.child.stdin.flush

/-- Sends an order with the next number, and returns that. -/
def order (make : Nat → Order) : IO Nat := do
  let id ← living.last.modifyGet fun last => (last + 1, last + 1)
  living.send (make id)
  return id

/-- The next report, with the bytes that follow it. -/
def hear : IO (Report × ByteArray) := do
  let line ← living.child.stdout.getLine
  let some report := Report.ofLine? (line.dropEnd 1).copy | throw <| .userError s!"The engine says {repr line}."
  let .file _ size := report | return (report, .empty)
  let mut bytes := ByteArray.empty
  while bytes.size < size do
    let more ← living.child.stdout.read (size - bytes.size).toUSize
    if more.isEmpty then throw <| .userError "The engine has ended."
    bytes := bytes ++ more
  return (report, bytes)

/-- A page that somebody sees while typing. -/
structure Shown where
  number : Nat
  errors : Nat
  hasMore : Bool
  pdf : ByteArray
  sources : ByteArray

/-- The pages that come until some report. -/
def pagesUntil (isLast : Report → Bool) : IO (Array Shown) := do
  let mut (pdf, sources, shown) := (.empty, .empty, #[])
  repeat
    let (report, bytes) ← living.hear
    match report with
    | .file "page.pdf" _ => pdf := bytes
    | .file "page.sources" _ => sources := bytes
    | .shown _ number errors hasMore => shown := shown.push { number, errors, hasMore, pdf, sources }
    | .free _ | .ready _ => pure ()
    | _ => living.early.modify ((report, bytes) :: ·)
    if isLast report then break
  return shown

/-- Has the pages shown with some places in a new text. Those who type on only wait until the next order can come. -/
def type (path text : String) (places : List Place) (typesOn : Bool := false) : IO (Array Shown) := do
  let bytes := text.toUTF8
  living.send (.text path bytes.size) bytes
  let id ← living.order (.page · places)
  living.pagesUntil (· == if typesOn then .free id else .ready id)

/-- Waits for the end of a whole pass, and puts its files into a folder. Returns its exit code. -/
partial def finish (id : Nat) (output : FilePath) (files : Array (String × Option ByteArray) := #[]) : IO Nat := do
  let report ← match (← living.early.get).getLast? with
    | none => living.hear
    | some report => living.early.modify (·.dropLast); pure report
  match report with
  | (.file "page.pdf" _, _) | (.file "page.sources" _, _) => finish id output files
  | (.file path _, bytes) => finish id output (files.push (path, some bytes))
  | (.gone path, _) => finish id output (files.push (path, none))
  | (.done done code, _) =>
    if done != id then throw <| .userError s!"The engine has done {done} and not {id}."
    for (path, bytes?) in files do
      bytes?.elim (IO.FS.removeFile (output / path)) (put (output / path))
    return code
  | _ => finish id output files

end Living

/-! ## Changes -/

/-- What people type, often only a part of something. -/
def snippets : Array String := #["a", " ", ".", "\n\n", " word", "{", "}", "$", "$x^2$", "%", "\\emph{", "\\undefined", "\\label{new}",
  " \\ref{new}", "\\footnote{A note.}", "\\section{New}", "\n\\newpage\n", "\\begin{itemize}\\item One\\end{itemize}", "\\input{part}",
  "\\hspace{1em}", "\n\\begin{equation}\\label{new}E=mc^2\\end{equation}\n", " several more words that make a line longer"]

/-- A file that people work on. -/
structure Paper where
  path : String
  text : Array Char
  /-- Where changes can start. Most should be in the document itself. -/
  first : Nat
  /-- What it was like before each of the last changes. -/
  before : List (Array Char) := []
deriving Inhabited

namespace Paper

def content (paper : Paper) : String := .ofList paper.text.toList

/-- Changes something at random, or takes the last change back. Returns the new places. -/
def change (paper : Paper) : IO (Paper × List Place) := do
  let { path, text, first, before } := paper
  if let last :: before := before then if (← IO.rand 0 3) == 0 then return ({ paper with text := last, before }, [])
  let position ← IO.rand (min first text.size) text.size
  let after ← if (← IO.rand 0 3) == 0 then pure (text.extract (position + (← IO.rand 1 8)))
    else pure (snippets[← IO.rand 0 (snippets.size - 1)]!.toList.toArray ++ text.extract position)
  return ({ paper with text := text.extract 0 position ++ after, before := text :: before }, [{ path, position }])

end Paper

/-! ## Checks -/

/-- How long something takes, in milliseconds. -/
def timeOf {α : Type} (action : IO α) : IO (α × Nat) := do
  let began ← IO.monoMsNow
  return (← action, (← IO.monoMsNow) - began)

/-- Changes a document again and again, and compares what the engines write. Now and then, somebody types while a pass is under way. That
text is not in the folder, so it must not change what comes out. -/
def testChanges (bench : Bench) (rounds : Nat) (folder : FilePath) : Checks Unit := do
  let (living, fresh) := (folder / "living", folder / "fresh")
  IO.FS.createDir living
  IO.FS.createDir fresh
  let engine ← Living.start bench living
  let mut papers := (← filesIn bench.input).filterMap fun (path, bytes) => do
    guard (path.endsWith ".tex")
    let text := (← String.fromUTF8? bytes)
    let parts := text.splitOn "\\begin{document}"
    return { path, text := text.toList.toArray, first := if parts.length > 1 then parts.head!.length else 0 : Paper }
  let mut same := 0
  for round in [0:rounds] do
    let index ← IO.rand 0 (papers.size - 1)
    let mut places := []
    if round > 2 then
      let (paper, new) ← papers[index]!.change
      papers := papers.set! index paper
      if (← IO.rand 0 1) == 0 then discard <| engine.type paper.path paper.content new else places := new
      IO.FS.writeFile (bench.input / paper.path) paper.content
    let id ← engine.order (.finish · places)
    if (← IO.rand 0 1) == 0 then
      IO.sleep (← IO.rand 0 500).toUInt32
      let (paper, new) ← papers[index]!.change
      discard <| engine.type paper.path paper.content new
    let code ← engine.finish id living
    let (codeOfNew, terminal) ← bench.pass fresh
    IO.FS.writeBinFile (bench.file fresh "terminal") terminal
    let (ours, theirs) := (← filesIn living, ← filesIn fresh)
    if code == codeOfNew && ours == theirs then same := same + 1
    else
      let different := (ours.filter (!theirs.contains ·) ++ theirs.filter (!ours.contains ·)).map (·.1)
      check s!"pass {round + 1}, whose files are not the same: {", ".intercalate different.toList.eraseDups}" false
  check s!"{rounds} passes write the same as new processes" (same == rounds)
  engine.child.kill

/-- Without room for any state, an engine that stays starts each pass anew. That must take no longer than in a new process. -/
def testNoRoom (bench : Bench) (folder : FilePath) : Checks Unit := do
  let (living, fresh) := (folder / "living", folder / "fresh")
  IO.FS.createDir living
  IO.FS.createDir fresh
  let engine ← Living.start bench living #["--states", "0"]
  let ours ← (List.range 3).mapM fun _ => (·.2) <$> timeOf do engine.finish (← engine.order (.finish · [])) living
  let theirs ← (List.range 3).mapM fun _ => (·.2) <$> timeOf (bench.pass fresh)
  check s!"without room for states, a pass takes as long as in a new process ({ours} and {theirs} ms)" (ours.sum < 2 * theirs.sum + 1000)
  engine.child.kill

/-- A project can name folders in which to look for files. Those inside them come and go. -/
def testSearch (bench : Bench) (folder : FilePath) : Checks Unit := do
  let (living, fresh) := (folder / "living", folder / "fresh")
  IO.FS.createDir living
  IO.FS.createDir fresh
  let options := #["--search", "parts//", "--before", "\\def\\greeting{Hello}"]
  put (bench.input / bench.root) "\\documentclass{article}\\begin{document}\\greeting, \\input{verse}\\end{document}".toUTF8
  let verse (place : String) : FilePath := bench.input / s!"{place}verse.tex"
  let engine ← Living.start bench living options
  let steps : List (String × IO Unit) := [
    ("parts/middle/", put (verse "parts/middle/") "world".toUTF8),
    ("parts/first/", put (verse "parts/first/") "you".toUTF8),
    ("parts/first/", put (verse "parts/middle/more/") "all".toUTF8),
    ("parts/middle/", IO.FS.removeDirAll (bench.input / "parts" / "first")),
    ("parts/middle/more/", IO.FS.removeFile (verse "parts/middle/")),
    ("", put (verse "") "there".toUTF8)]
  for (place, step) in steps do
    step
    let code ← engine.finish (← engine.order (.finish · [])) living
    let (_, terminal) ← bench.pass fresh options
    IO.FS.writeBinFile (bench.file fresh "terminal") terminal
    let isFound := ((String.fromUTF8? terminal).getD "").contains s!"(./{place}verse.tex"
    check s!"a file is found in {if place.isEmpty then "the main folder" else place}, also by an engine that stays"
      (code == 0 && isFound && (← filesIn living) == (← filesIn fresh))
  IO.FS.removeFile (verse "")
  discard <| engine.finish (← engine.order (.finish · [])) living
  let shown ← engine.type "parts/middle/more/verse.tex" "all of you" [{ path := "parts/middle/more/verse.tex", position := 10 }]
  check "what somebody types into such a file shows up" (shown.map (fun { number, errors, .. } => (number, errors)) == #[(1, 0)])
  engine.child.kill

/-- Where everything on a page was read. -/
def placesOn (sources : ByteArray) (page : Nat) : Option (Array (Nat × Option (String × Nat) × Bool)) := do
  let { files, pages } ← Pdf.Sources.decode? sources
  return (← pages[page]?).foldl (init := #[]) fun places { count, place?, isMoving, .. } =>
    places.push (count, place?.map fun { file, position } => ((files.getD file default).name, position), isMoving)

/-- What a page of a PDF shows. -/
def shownOn (pdf : ByteArray) (page : Nat) : Option (Array Pdf.Command × Array Pdf.Path × Array Pdf.TextSpan) := do
  let reader ← (Pdf.Reader.ofBytes pdf).toOption
  guard (page < reader.pages.size)
  let { commands, glyphs, text, .. } := reader.draw page
  return (commands, glyphs.map (·.outline), text)

/-- Types some words letter by letter, after others in a file. Each letter has to show up at once, unless it belongs to a command that is not
complete. The page has to be as in the whole PDF that comes then. -/
def testTyping (bench : Bench) (path words : String) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output
  let engine ← Living.start bench output
  let finish : IO Nat := do engine.finish (← engine.order (.finish · [])) output
  for _ in [0:3] do discard finish
  let start :: rest := (← IO.FS.readFile (bench.input / path)).splitOn words | return
  let mut text := start ++ words
  let mut last? := none
  for letter in " and many more, as many as it takes until the line is full and the next one starts".toList do
    text := text.push letter
    let shown ← engine.type path (words.intercalate (text :: rest)) [{ path, position := text.length }]
    if let some page := shown.find? (·.errors == 0) then last? := some page
    else if letter != ' ' then return ← check s!"{letter} shows up when somebody types it into {path}" false
  for unfinished in ["\\undefined", "\\footnote{", "\\loop\\iftrue\\repeat "] do
    let shown ← engine.type path (words.intercalate ((text ++ unfinished) :: rest)) [{ path, position := text.length }]
    check s!"{unfinished} in {path} keeps the last page" (!shown.isEmpty && shown.all fun { errors, .. } => errors > 0)
  IO.FS.writeFile (bench.input / path) (words.intercalate (text :: rest))
  discard finish
  let (pdf, sources) := (← IO.FS.readBinFile (bench.file output "pdf"), ← IO.FS.readBinFile (bench.file output "sources"))
  check s!"what somebody types into {path} shows up as in the whole PDF" <| last?.any fun page =>
    (shownOn page.pdf 0).isSome && shownOn page.pdf 0 == shownOn pdf (page.number - 1)
  check "and leads to the same places in the text" <| last?.any fun page =>
    (placesOn page.sources 0).isSome && placesOn page.sources 0 == placesOn sources (page.number - 1)
  engine.child.kill

/-- Puts texts in place of each `|` in a small document, and returns it with the places after them, the last one first. -/
def fill (path : String) (document texts : List String) : String × List Place :=
  let pieces := ("\n".intercalate (["\\documentclass{article}"] ++ document ++ ["\\end{document}", ""])).splitOn "|"
  (pieces.tail.zip texts).foldl (init := (pieces.headD "", [])) fun (start, places) (piece, text) =>
    (start ++ text ++ piece, { path, position := (start ++ text).length } :: places)

/-- What comes of a change in a small document. -/
structure Typed where
  /-- The pages that show up at once, and how long that takes in milliseconds. -/
  shown : Array Living.Shown
  time : Nat
  /-- The whole PDFs before and after that, and how long the first one has taken. -/
  before : ByteArray
  after : ByteArray
  timeOfWhole : Nat

/-- Whether pages take the places of those in a PDF so that people see everything as in the next one. -/
def isComplete (shown : Array Living.Shown) (before after : ByteArray) : Bool :=
  let pages := (Pdf.Reader.ofBytes after).toOption.elim 0 (·.pages.size)
  0 < pages && (List.range pages).all fun k =>
    let seen := ((shown.filter (·.number == k + 1)).back?).elim (shownOn before k) (shownOn ·.pdf 0)
    seen.isSome && seen == shownOn after k

/-- Has people type texts into a small document that has others there. The order names the last place first, or else the first one. If they do not
type at once, that place has its text already when the others get theirs. -/
def typeInto (bench : Bench) (output : FilePath) (document : List String) (old : List String := [""]) (new : List String := ["word"])
    (isLastFirst isAtOnce : Bool := true) : IO Typed := do
  let path := bench.root
  let engine ← Living.start bench output
  let finish (texts : List String) : IO ByteArray := do
    IO.FS.writeFile (bench.input / path) (fill path document texts).1
    discard <| engine.finish (← engine.order (.finish · [])) output
    IO.FS.readBinFile (bench.file output "pdf")
  let (before, timeOfWhole) ← timeOf (finish old)
  let type (texts : List String) (count : Nat) : IO (Array Living.Shown) := do
    let (text, places) := fill path document texts
    engine.type path text ((if isLastFirst then places else places.reverse).take count)
  let texts := if isLastFirst then old.dropLast ++ new.drop (new.length - 1) else new.take 1 ++ old.drop 1
  let early ← type (if isAtOnce then old else texts) 1
  let (shown, time) ← timeOf (type new new.length)
  let after ← finish new
  engine.child.kill
  return { shown := early ++ shown, time, before, after, timeOfWhole }

/-- What is at the end of a path from the first page of a PDF. In place of a name, it can have `none` for the first entry. -/
def follow (pdf : ByteArray) (path : List (Option String)) : Option Pdf.Object := do
  let file ← (Pdf.File.ofBytes pdf).toOption
  let { dict, .. } ← Pdf.Embed.findPage? file (.number 1)
  path.foldlM (init := .dict dict) fun object name? => do
    let dict := object.toDict
    return file.resolve (← name?.elim (dict.entries[0]?.map (·.2)) dict.find?)

/-- Some lines of a paragraph. -/
def lines (count : Nat) : String := String.join (.replicate count "Some words that fill a line, and then others that fill the next one. ")

/-- An order can have the places of several people, and what they type can be on a page that comes much later than the text around it. Whatever place
the order names first, all pages have to show up that are different. -/
def testPlaces (bench : Bench) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output
  let float (kind place height caption : String) : String :=
    s!"\\begin\{{kind}}[{place}]\\rule\{1pt}\{{height}\\textheight}\\caption\{{caption}}\\end\{{kind}}\n"
  let figure := float "figure" "h" ".3" "A figure"
  for (name, document, old, new) in [
      ("two people type", ["\\begin{document}", "One|", "\\newpage Two \\newpage Three \\newpage", "|" ++ lines 100], ["", ""], ["word", lines 5]),
      -- While the loop runs, the engine keeps a state from which it can go on to the comment.
      ("one of two people types a comment", ["\\newcount\\n", "\\begin{document}", "One|", "\\newpage Two \\newpage Three",
        "\\loop\\ifnum\\n<300000 \\advance\\n1 \\repeat", "\\newpage", "%|", "Four \\newpage Five \\newpage Six"], ["", ""], [" word", " a comment"]),
      ("a figure moves on", ["\\begin{document}", lines 20, "|", lines 90, "|", lines 20], [figure, ""], ["", figure]),
      ("a figure moves back", ["\\begin{document}", lines 20, "|", lines 90, "|", lines 20], ["", figure], [figure, ""]),
      ("a table overtakes the figure with the change", ["\\begin{document}", "One|\n", float "figure" "p" ".8" "One", float "figure" "p" ".8" "\n|\n",
        float "table" "b" ".1" "One", lines 200], ["", ""], ["word", "Two"]),
      ("a figure comes out long after TeX has read it", ["\\newcount\\n", "\\begin{document}", "One|\n", float "figure" "b" ".8" "\n|\n"] ++
        .replicate 60 (lines 12 ++ "\n") ++ ["\\loop\\ifnum\\n<1000000 \\advance\\n1 \\repeat"], ["", ""], ["", "word\n\n"]),
      ("some text comes with a figure that waits", ["\\newcommand\\both{One\\begin{figure}[p]\\rule{1pt}{.8\\textheight}Two\\end{figure}}",
        "\\begin{document}", "|", lines 100], [""], ["\\both "]),
      -- The rows wait in box 0, which some classes need to put the page before together.
      ("a long table waits for the next page", ["\\usepackage{longtable}", "\\begin{document}",
        "\\toks0\\expandafter{\\the\\output}\\edef\\set{\\output{\\setbox0\\hbox{}\\the\\toks0}}\\set"] ++
        (List.range 45).map (s!"\\noindent Line {·}\\par") ++ ["\\begin{longtable}{ll}"] ++ .replicate 60 "A wide row & 1 \\\\" ++
        ["A row| & 1 \\\\", "\\end{longtable}"], [""], ["s"]),
      ("the head of each page has a mistake", ["\\makeatletter \\def\\@oddhead{\\undefined}", "\\begin{document}", "|"] ++
        .replicate 40 (lines 12 ++ "\n"), [""], [lines 60]),
      ("all later text moves on", ["\\begin{document}", "|"] ++ .replicate 40 (lines 12 ++ "\n"), [""], [lines 5])] do
    for isLastFirst in [true, false] do
      for isAtOnce in [true, false] do
        let typed ← typeInto bench output document old new isLastFirst isAtOnce
        check s!"{name}: the pages {typed.shown.map (·.number)} are all that are different" (isComplete typed.shown typed.before typed.after)

/-- Every letter from a package of the project leads to where the author has used it. What somebody types there shows up all the same, on all pages
that have it. -/
def testPackage (bench : Bench) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output
  let path := "own.sty"
  let package (text : String) : String := s!"\\newcommand\\name\{Name{text}}\n"
  IO.FS.writeFile (bench.input / bench.root) (fill bench.root ["\\usepackage{own}", "\\begin{document}", "\\name", "\\newpage Two",
    "\\newpage A \\name", "\\newpage Four"] []).1
  let engine ← Living.start bench output
  let finish (text : String) : IO ByteArray := do
    IO.FS.writeFile (bench.input / path) (package text)
    discard <| engine.finish (← engine.order (.finish · [])) output
    IO.FS.readBinFile (bench.file output "pdf")
  let before ← finish ""
  let shown ← engine.type path (package "s") [{ path, position := (package "").length - 1 }]
  let after ← finish "s"
  engine.child.kill
  check s!"what somebody types into a package shows up on all pages that have it ({shown.map (·.number)})" <|
    shown.map (·.number) == #[1, 3] && isComplete shown before after
  let files := shown.flatMap fun { sources, .. } => ((placesOn sources 0).getD #[]).filterMap fun (_, place?, _) => place?.map (·.1)
  check s!"it leads to where the author has used it ({files})" (!files.isEmpty && files.all (· == bench.root))

/-- Some of what a page shows is only there because of other pages. -/
def testPages (bench : Bench) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output

  -- As pgf does, this fills the object with its transparent colours only at the end.
  let { shown, after := whole, .. } ← typeInto bench output ["\\pdfobj reserveobjnum", "\\edef\\colours{\\the\\pdflastobj}",
    "\\edef\\set{\\pdfpageresources{/ExtGState \\colours\\space 0 R}}\\set",
    "\\AtEndDocument{\\immediate\\pdfobj useobjnum \\colours{<< /half \\half\\space 0 R >>}}", "\\begin{document}", "|", "\\newpage",
    "\\immediate\\pdfobj{<< /ca 0.5 >>}\\xdef\\half{\\the\\pdflastobj}The end"]
  check "a page has colours from the end of the document" <| shown.any fun { pdf, .. } =>
    (follow pdf [some "Resources", some "ExtGState", some "half", some "ca"]).isSome && shownOn pdf 0 == shownOn whole 0

  -- As cmap does, this says what text the letters of a font stand for.
  let { shown, .. } ← typeInto bench output ["\\begin{document}",
    "\\immediate\\pdfobj stream{a map}\\pdffontattr\\font{/ToUnicode \\the\\pdflastobj\\space 0 R}", "A |"]
  check "a page has what macros have given its fonts" <| shown.any fun { pdf, .. } =>
    follow pdf [some "Resources", some "Font", none, some "ToUnicode"] matches some (.stream ..)

  -- A picture shares its fonts with the document, so it can show glyphs that it lacks itself.
  IO.FS.writeFile (bench.input / "picture.tex") "\\documentclass{article}\\begin{document}Picture\\end{document}"
  discard <| { bench with root := "picture.tex" }.pass bench.input
  let { shown, after := whole, .. } ← typeInto bench output ["\\usepackage{graphicx}", "\\begin{document}", "|",
    "\\includegraphics[height=1cm]{picture}", "\\newpage", "The last word"]
  let font? (pdf : ByteArray) : Option Pdf.Object :=
    follow pdf [some "Resources", some "XObject", none, some "Resources", some "Font", none, some "FontDescriptor", some "FontFile"]
  check "a page has a picture with the fonts of the whole PDF" <|
    (font? whole).isSome && shown.any fun { pdf, .. } => font? pdf == font? whole

  -- Only the PDF of the picture has its colours, and nobody makes that anew while somebody types. So TikZ typesets it on the page.
  let { shown, .. } ← typeInto bench output ["\\usepackage{tikz}", "\\usetikzlibrary{external}", "\\tikzexternalize", "\\begin{document}",
    "\\tikz \\node[opacity=0.5] {A |};"]
  check "a picture with a PDF of its own shows what somebody types into it" <| shown.any fun { pdf, .. } =>
    (shownOn pdf 0).any (fun (_, _, text) => (String.join (text.toList.map (·.text))).contains "word") &&
      (follow pdf [some "Resources", some "ExtGState", some "pgf@ca0.5", some "ca"]).isSome

  let { shown, time, timeOfWhole, .. } ← typeInto bench output ["\\newcount\\n", "\\begin{document}", "One |", "\\newpage",
    "\\loop\\ifnum\\n<9000000 \\advance\\n1 \\repeat", "The end"]
  check s!"nobody waits long for the pages after the one with the word ({time} ms, and {timeOfWhole} ms for all)" <|
    shown.any (·.number == 1) && time + 500 < timeOfWhole

/-- As long as people do not have the next whole PDF, a page has its number from the last one. A mistake counts even if it hides others. -/
def testNumbers (bench : Bench) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output
  let path := bench.root
  let engine ← Living.start bench output
  let document := ["\\newcount\\n", "\\begin{document}", "|One \\newpage", lines 20, "Two| \\newpage", "\\loop\\ifnum\\n<9000000 \\advance\\n1 \\repeat", "Three"]
  let finish (texts : List String) : IO Nat := do
    IO.FS.writeFile (bench.input / path) (fill path document texts).1
    engine.order (.finish · [])
  let typeLast (texts : List String) : IO (Array Nat) := do
    let (text, places) := fill path document texts
    return (← engine.type path text (places.take 1)).map (·.number)
  discard <| engine.finish (← finish ["", ""]) output
  discard <| typeLast ["", ""]
  let id ← finish ["New \\newpage ", ""]
  repeat if (← engine.hear) matches (.progress _ 3, _) then break
  discard <| typeLast ["", ""]
  let shown ← typeLast ["", "word"]
  check s!"a page has its number in the last whole PDF while the next one is made ({shown})" (shown == #[2])
  discard <| engine.finish id output
  engine.child.kill
  let { shown, .. } ← typeInto bench output ["\\begin{document}", "|\\one \\two \\three\n\nText"] (new := ["\\textbf{"])
  check "a mistake counts although it hides others" (!shown.isEmpty && shown.all (0 < ·.errors))

/-- Text can move to a page that takes long, or be on one. Nobody waits for that page, and it still comes, without another order or with a whole
pass. -/
def testSlowPage (bench : Bench) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output
  let path := bench.root
  let document := ["\\newcount\\n", "\\begin{document}", "|"] ++ (List.range 60).map (s!"\\noindent Line {·}\\par") ++
    ["\\loop\\ifnum\\n<3000000 \\advance\\n1 \\repeat", "The end"]
  let engine ← Living.start bench output
  let finish (text : String) : IO (Array Living.Shown × ByteArray) := do
    IO.FS.writeFile (bench.input / path) (fill path document [text]).1
    let id ← engine.order (.finish · [])
    let shown ← engine.pagesUntil (· matches .done ..)
    discard <| engine.finish id output
    return (shown, ← IO.FS.readBinFile (bench.file output "pdf"))
  let type (text : String) : IO (Array Living.Shown) := do
    let (text, places) := fill path document [text]
    engine.type path text places (typesOn := true)
  let numbers (shown : Array Living.Shown) : Array (Nat × Bool) := shown.map fun { number, hasMore, .. } => (number, hasMore)
  let before := (← finish "").2
  let first ← type "One\\par"
  let second ← type "One more\\par"
  let rest ← engine.pagesUntil (· matches .ready _)
  check s!"people can type on while a page takes long ({numbers first}, {numbers second}, {numbers rest})" <|
    numbers first == #[(1, true)] && numbers second == #[(1, true)] && numbers rest == #[(2, false)]
  let after := (← finish "One more\\par").2
  check "that page comes, too" <| isComplete (first ++ second ++ rest) before after
  let third ← type "One more\\par And one\\par"
  engine.send .stop
  discard <| engine.pagesUntil (· matches .ready _)
  let (shown, last) ← finish "One more\\par And one\\par"
  check s!"a whole pass shows the page that is missing ({numbers third}, {numbers shown})" <|
    numbers third == #[(1, true)] && numbers shown == #[(2, false)] && isComplete (third ++ shown) after last
  engine.child.kill
  let { shown, before, after, .. } ← typeInto bench output <|
    ["\\newcount\\n", "\\widowpenalty10000 \\clubpenalty10000", "\\begin{document}"] ++ (List.range 45).map (s!"\\noindent Line {·}\\par") ++
    [s!"One| {lines 2}\n", "Two\n", "\\loop\\ifnum\\n<9000000 \\advance\\n1 \\repeat The end"]
  check s!"a slow page comes with a line that TeX has read for the page before ({shown.map (·.number)})" <|
    shown.map (·.number) == #[2] && isComplete shown before after

/-- An order to stop counts at once, also while the engine writes a PDF, which can take long. -/
def testStop (bench : Bench) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output
  let mut (noise, number) := (ByteArray.emptyWithCapacity 20000000, (1 : UInt64))
  for _ in [0:20000000] do
    noise := noise.push (number >>> 56).toUInt8
    number := number * 6364136223846793005 + 1
  IO.FS.writeBinFile (bench.input / "noise") noise
  IO.FS.writeFile (bench.input / bench.root)
    "\\documentclass{article}\\begin{document}\\immediate\\pdfobj stream file {noise}A page\\end{document}"
  let engine ← Living.start bench output
  discard <| engine.order (.finish · [])
  repeat if (← engine.hear) matches (.progress .., _) then break
  IO.sleep 100
  engine.send .stop
  let mut report := (← engine.hear).1
  while report matches .file .. do report := (← engine.hear).1
  check "an order to stop counts while the PDF is written" (report matches .dropped _)
  engine.child.kill

/-- While the engine waits for a file, people can type on. The answer does not get lost among their orders, and all pages come that change, even
if nobody waits for them. -/
def testMissingFile (bench : Bench) (output : FilePath) : Checks Unit := do
  IO.FS.createDir output
  let path := bench.root
  let line (number : Nat) : String :=
    let slow := if [100, 145].contains number then "\\n0 \\loop\\ifnum\\n<1000000 \\advance\\n1 \\repeat" else ""
    s!"\\noindent Line {number}{slow}\\par"
  let fill := fill path (["\\newcount\\n", "\\IfFileExists{|.tex}{}{}", "\\begin{document}", "|"] ++ (List.range 150).map line)
  let engine ← Living.start bench output #["--ask"]
  -- Otherwise, one that waits for ever would hold up the tests.
  discard <| IO.asTask (prio := .dedicated) do IO.sleep 60000; engine.child.kill
  let finish (texts : List String) : IO Nat := do
    IO.FS.writeFile (bench.input / path) (fill texts).1
    engine.order (.finish · [])
  discard <| finish ["first", ""]
  let mut asked := #[]
  repeat
    match (← engine.hear).1 with
    | .missing _ name =>
      asked := asked.push name
      let id ← engine.last.modifyGet fun last => (last + 1, last + 1)
      engine.send (.page id []) s!"{(Order.answer name false).line}\n".toUTF8
    | .done .. => break
    | _ => pure ()
  check s!"an answer counts although it comes behind another order ({asked})" (asked == #["first.tex"])
  let id ← finish ["second", ""]
  repeat if (← engine.hear).1 == .missing id "second.tex" then break
  let (text, places) := fill ["second", "One\\par"]
  let shown ← engine.type path text (places.take 1)
  check s!"all pages that change come while the engine waits ({shown.map (·.number)})" (shown.map (·.number) == #[1, 2, 3, 4])
  engine.send (.answer "second.tex" false)
  discard <| engine.finish id output
  engine.child.kill

/-- A document for XeLaTeX, with fonts for its words and others for its formulas. -/
def words : String := r"\documentclass{article}
\usepackage{fontspec,xcolor}
\begin{document}
\tableofcontents
\section{Words}\label{words}
An OpenType font has \emph{ligatures} and \textcolor{red}{colours}: ffi, Ελλάδα, Москва.
\section{Formulas}
\begin{equation}\label{formula}
  \sum_{k=1}^n \alpha_k = \sqrt{\beta}
\end{equation}
Section \ref{words} comes before (\ref{formula}).
\end{document}
"

/-- A document that runs LaTeX to make PDFs of its pictures. -/
def pictures : String := r"\documentclass{article}
\usepackage{tikz}
\usetikzlibrary{external}
\tikzexternalize
\begin{document}
\section{Pictures}\label{pictures}
\begin{tikzpicture}
  \draw (0,0) -- (2,1) node[right] {This is in section \ref{pictures}.};
\end{tikzpicture}

Between the pictures.
\tikz \fill[red, opacity=0.5] (0,0) circle (1ex);
\end{document}
"

/-- A document for LaTeX, with specials that go on from page to page. -/
def drawings : String := r"\documentclass{article}
\usepackage{pstricks,color}
\begin{document}
A page before.
\newpage
\color{blue}
Some words come before a drawing.

\begin{pspicture}(0,0)(4,2)
\psline[linecolor=red]{->}(0,0)(4,2)
\rput{30}(2,1){A label}
\end{pspicture}

\newpage
A page after.
\end{document}
"

end Tests.Stay

open Tests.Stay

def main (arguments : List String) : IO UInt32 := do
  let (rounds, seed) := ((arguments[0]?.bind (·.toNat?)).getD 40, (arguments[1]?.bind (·.toNat?)).getD 1)
  let (folder, root) := (arguments[2]?.getD "Tests/Sources", arguments[3]?.getD "article.tex")
  IO.setRandSeed seed
  let build : FilePath := ".lake" / "build"
  let bench : Bench := {
    engine := (← IO.appPath).withFileName "leantex", trees := ← Tex.findTexLive, format := build / "latex.fmt", input := folder, root }
  let test (name : String) (bench : Bench) (run : Bench → FilePath → Checks Unit) : Checks Unit := IO.FS.withTempDir fun folder => do
    let input := folder / "input"
    for (path, bytes) in ← filesIn bench.input do put (input / path) bytes
    try run { bench with input } folder catch problem => check s!"{name}: {problem}" false
  let (_, failed) ← StateRefT'.run (s := 0) do
    if arguments.length < 4 then
      test "typing into the document" bench (testTyping · root "Every theorem" <| · / "output")
      test "typing into a part of it" bench (testTyping · "part.tex" "brown" <| · / "output")
      test "pages" bench (testPages · <| · / "output")
      test "places" bench (testPlaces · <| · / "output")
      test "a package" bench (testPackage · <| · / "output")
      test "numbers" bench (testNumbers · <| · / "output")
      test "a slow page" bench (testSlowPage · <| · / "output")
      test "stopping" bench (testStop · <| · / "output")
      test "a missing file" bench (testMissingFile · <| · / "output")
      test "folders to search" bench testSearch
      IO.FS.withTempDir fun folder => do
        IO.FS.writeFile (folder / "pictures.tex") pictures
        test "changes in pictures" { bench with input := folder, root := "pictures.tex" } (testChanges · (rounds / 2) ·)
      IO.FS.withTempDir fun folder => do
        IO.FS.writeFile (folder / "words.tex") words
        let bench := { bench with format := build / "xelatex.fmt", input := folder, root := "words.tex" }
        test "typing with XeLaTeX" bench (testTyping · "words.tex" "An OpenType font" <| · / "output")
        test "changes with XeLaTeX" bench (testChanges · (rounds / 2) ·)
        test "without room" bench testNoRoom
      IO.FS.withTempDir fun folder => do
        IO.FS.writeFile (folder / "drawings.tex") drawings
        let bench := { bench with input := folder, root := "drawings.tex", options := #["--dvi"] }
        test "typing with a DVI file" bench (testTyping · "drawings.tex" "Some words" <| · / "output")
        test "changes with a DVI file" bench (testChanges · (rounds / 2) ·)
    test "changes" bench (testChanges · rounds ·)
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
