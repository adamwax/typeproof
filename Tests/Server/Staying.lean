import Tests.Server.Bench

/-! Tests of engines that stay after a compile, and of the pages that they show while someone types. -/

namespace Tests.Server

open Net
open System (FilePath)

private def root : String := "thesis/main.tex"

/-- A page as the engine has shown it: its number, its errors, what it shows, and the names and revisions of the files on it. -/
private abbrev Seen := Nat × Nat × String × List (String × Nat)

/-- A text of the project at some revision. -/
private def text (path : String) (revision : Nat) (text : String) : Engine.Text :=
  { path, version := { name := path, text := { revision } }, text := fun _ => text }

/-- The engine that stays for the document. -/
private def Bench.engine? (bench : Bench) : IO (Option Engine) :=
  bench.compiler.engines.bindM (·.find? (bench.folder / "compile"))

/-- Orders the pages with some places. Returns what becomes of that, and what the engine shows once it is ready. -/
private def Bench.order (bench : Bench) (places : List Tex.Place) (texts : List Engine.Text := []) (isBusy : Bool := false) :
    IO (Engine.Reply × Task (Option (Array Seen))) := do
  let some engine ← bench.engine? | return (.never, .pure none)
  let some engines := bench.compiler.engines | return (.never, .pure none)
  let seen ← IO.mkRef (#[] : Array Seen)
  let ready ← IO.Promise.new
  let see (page : Engine.Page) : BaseIO Unit := do
    let read : IO Unit := do
      let some pdf := page.pdf | return
      let sources := (← page.sources.mapM IO.FS.readBinFile).bind Pdf.Sources.decode?
      let files := (sources.map (·.files)).getD #[]
      let versions := files.toList.map fun { name, .. } =>
        ((page.versionOf name).map fun { name, text, .. } => (name, text.revision)).getD ("?", 0)
      let shown := ((String.fromUTF8Lossy (← IO.FS.readBinFile pdf)).dropPrefix "%PDF-1.7 ").dropSuffix "\n%%EOF\n"
      seen.modify (·.push (page.number, page.errors, shown.copy, versions))
    discard read.toBaseIO
  let finish (_ : Bool) : BaseIO Unit := do ready.resolve (← seen.get)
  let reply ← engine.page (← engines.next) places texts.toArray isBusy { see, free := return, finish } (return)
  return (reply, ready.result?)

/-- Orders pages, and returns those that come of it. -/
private def Bench.see (bench : Bench) (places : List Tex.Place) (texts : List Engine.Text := []) : IO (Option (Array Seen)) := do
  let (.taken, seen) ← bench.order places texts | return none
  return seen.get

/-- The number of a page, with a `+` if there is more. -/
private def nameOf (page : Engine.Page) : String := s!"{page.number}{if page.hasMore then "+" else ""}"

/-- Orders the page with a place, and returns when the next order can come, and what the engine has said in the end. -/
private def Bench.follow (bench : Bench) (place : Tex.Place) (text : Engine.Text) :
    IO (Option (Task (Option Unit) × Task (Option (List String)))) := do
  let some engine ← bench.engine? | return none
  let some engines := bench.compiler.engines | return none
  let said ← IO.mkRef []
  let (free, ready) := (← IO.Promise.new, ← IO.Promise.new)
  let say (word : String) : BaseIO Unit := said.modify (· ++ [word])
  let viewer : Engine.Viewer := {
    see := fun page => say (nameOf page)
    free := do say "free"; free.resolve ()
    finish := fun _ => do ready.resolve (← said.get) }
  let .taken ← engine.page (← engines.next) [place] #[text] (isBusy := false) viewer (return) | return none
  return some (free.result?, ready.result?)

private def Bench.logOf (bench : Bench) (lines : List String) : IO (List String) := do
  let (result, _) ← bench.compile lines
  return result.log.splitOn "\n"

/-- The number of the process that made the last pass. -/
private def Bench.process (bench : Bench) : IO String :=
  return "\n".intercalate (← bench.logOf ["process"])

private def checkPages (bench : Bench) : Checks Unit := do
  let chapter := "chapter.tex"
  let bench := { bench with others := #[{ path := chapter, content := .text "one" }] }
  let place (path : String) (position : Nat) : Tex.Place := { path, position }
  checkEq "without a pass, there are no pages" (← bench.see [place root 0]) none
  let (_, _) ← bench.compile ["say first"]
  checkEq "nor are there any without a PDF" (← bench.see [place root 0]) none
  let main := ["say first", "say second", s!"include {chapter}", "pdf whole"]
  let changed (line : String) : String := "\n".intercalate ["say first", line, s!"include {chapter}", "pdf whole"]
  let (_, _) ← bench.compile main
  checkEq "after it, the page with a change is shown, made from the text as it is now"
    (← bench.see [place root 12] [text root 2 (changed "say more")]) (some #[(2, 0, "say more", [(root, 2)])])
  checkEq "one that looks as before is not" (← bench.see [place root 12, place root 0]) (some #[])
  checkEq "nor does the engine get a text again that it knows" (← bench.see [place root 12] [text root 2 "say nothing"]) (some #[])
  checkEq "a change in another file is shown on its page"
    (← bench.see [place chapter 1, place root 12] [text chapter 3 "two", text root 4 (changed "say less")])
    (some #[(3, 0, "two", [(chapter, 3)]), (2, 0, "say less", [(root, 4)])])
  checkEq "errors that were not in the last pass are counted"
    (← bench.see [place root 12] [text root 5 (changed "wrong command")]) (some #[(2, 1, "wrong command", [(root, 5)])])
  let odd := "od\td.tex"
  checkEq "a place in a file whose name does not fit into a line is left out"
    (← bench.see [place odd 0, place chapter 0] [text odd 1 "", text chapter 6 "three"]) (some #[(3, 0, "three", [(chapter, 6)])])
  let (_, _) ← bench.compile main
  checkEq "after a pass, everything is as in the files again" (← bench.see [place chapter 0]) (some #[])
  checkEq "with the revisions that they have there" (← bench.see [place root 0] [text root 7 "say other"])
    (some #[(1, 0, "say other", [(root, 7)])])

/-- Checks what comes of a command that swallows the rest of the document, because nobody has completed it yet. -/
private def checkHalfTyped (bench : Bench) : Checks Unit := do
  let document (line : String) : List String := ["leave something", line, "pdf whole"]
  let (_, _) ← bench.compile (document "say one")
  let (result, _) ← bench.compile (document "fail")
  check "a document can break off" (!result.succeeded && result.pdf.isNone)
  let place : Tex.Place := { path := root, position := (document "").head!.length + 2 }
  checkEq "after that, pages take their places in the last PDF"
    (← bench.see [place] [text root 2 ("\n".intercalate (document "say two"))]) (some #[(2, 0, "say two", [(root, 2)])])
  let (result, _) ← bench.compile ["expect something", "pdf whole"]
  check "and the next pass starts from the auxiliary files of that" (result.succeeded && result.pdf.isSome)
  -- Without them, the second try never ends.
  let compile ← IO.asTask (prio := .dedicated) (bench.compile ["stall ", "leave nothing", "fail"] (stop := some 2000))
  let folder := bench.folder / "compile"
  checkSoon "the server tries again without them in another folder" (folder / "again" / "main.log").pathExists
  checkEq "so the engine that stays still has them" (← IO.FS.readFile (folder / "output" / "main.aux")) "something"
  discard <| IO.ofExcept compile.get
  check "nothing is left of that" (!(← (folder / "again").pathExists))

/-- Checks what comes of text that moves from one page to the next. -/
private def checkMoving (bench : Bench) : Checks Unit := do
  let start := ["pace 100", "pdf whole"]
  let place : Tex.Place := { path := root, position := ("\n".intercalate start).length + 5 }
  let moved (word : String) : List String := start ++ [s!"say {word}", "say b", "say c", "say d"]
  let follow (revision : Nat) (word : String) := do
    let order? ← bench.follow place (text root revision ("\n".intercalate (moved word)))
    order?.getDM (throw (.userError "The engine is busy."))
  let (_, _) ← bench.compile (start ++ ["say b", "say c", "say d"])
  let (_, said) ← follow 2 "a"
  checkEq "pages come after the first one if text has moved on to them" said.get (some ["3+", "free", "4+", "5+", "6"])
  let (_, _) ← bench.compile (start ++ ["say b", "say c", "say d"])
  let (free, first) ← follow 3 "a"
  discard <| IO.wait free
  let (_, second) ← follow 4 "aa"
  let (first, second) := ((first.get).getD [], (second.get).getD [])
  check s!"the next order does not wait for them ({first} and {second})" (!first.contains "6" && second.getLast? == some "6")
  let (_, _) ← bench.compile (start ++ ["say b", "say c", "say d"])
  let (free, first) ← follow 5 "a"
  discard <| IO.wait free
  let seen ← IO.mkRef []
  let (result, _) ← bench.compile (moved "a") (see := fun page => seen.modify (· ++ [nameOf page]))
  let (first, seen) := ((first.get).getD [], ← seen.get)
  check s!"nor does a pass, which shows them itself ({first} and {seen})" <|
    result.pdf.isSome && first ++ seen == ["3+", "free", "4+", "5+", "6"] && seen.getLast? == some "6"
  let (_, _) ← bench.compile ("plain" :: start ++ ["say b", "say c", "say d"])
  let plain := "\n".intercalate ("plain" :: moved "a")
  let order ← bench.follow { place with position := place.position + 6 } (text root 6 plain)
  checkEq "an older engine only says when it has shown all of them" (order.bind (·.2.get)) (some ["4", "5", "6", "7"])

private def checkInterrupting (bench : Bench) : Checks Unit := do
  let (_, _) ← bench.compile ["say a", "pdf a"]
  let started ← IO.monoMsNow
  let compile ← IO.asTask (prio := .dedicated) (bench.compile ["rest 700", "show main.aux", "leave end", "pdf whole"])
  -- Once the pass is on its way, it sees the text that it began with, and pages the one that comes later.
  IO.sleep 200
  let seen ← bench.see [{ path := root, position := 0 }] [text root 2 "slow 100"]
  let took := (← IO.monoMsNow) - started
  checkEq s!"a page interrupts a pass (after {took} ms)" (seen, decide (took < 600)) (some #[(1, 0, "slow 100", [(root, 2)])], true)
  let (reply, _) ← bench.order [{ path := root, position := 0 }]
  check "the next one lets the pass go on for as long as this one took" <| match reply with
    | .later (some time) => time ≤ started + 700
    | _ => false
  let (result, _) ← IO.ofExcept compile.get
  checkEq "the pass is as if nothing had come in between" (result.log.splitOn "\n").head? (some "rest 700: rested")
  check "and its PDF is there" result.pdf.isSome
  let (result, _) ← bench.compile ["deaf 300", "pdf whole"] (stop := some 100)
  check "one that is done before it hears that nobody wants it has a PDF, too" result.pdf.isSome
  let (.taken, slow) ← bench.order [{ path := root, position := 0 }] [text root 3 "slow 300"] | check "a page is ordered" false
  let (_, took) ← bench.compile ["say b", "pdf b"]
  check s!"a pass waits for a page that is under way (for {took} ms)" (250 < took && slow.get.isSome)
  let (.taken, slow) ← bench.order [{ path := root, position := 0 }] [text root 4 "slow 300"] | check "a page is ordered" false
  let (reply, _) ← bench.order [{ path := root, position := 0 }]
  check "one page is made at a time" (reply matches .later none)
  discard <| IO.wait slow
  let (reply, _) ← bench.order [{ path := root, position := 0 }] (isBusy := true)
  check "if the server is busy, there is a pause after each" (reply matches .later (some _))

private def checkProcesses (bench : Bench) : Checks Unit := do
  let first ← bench.process
  checkEq "one process makes the passes of several compiles" (← bench.process) first
  let (_, took) ← bench.compile ["leave half", "loop"] (stop := some 300)
  checkEq s!"it stops when nobody wants a pass (after {took} ms), and stays" (← bench.process, decide (took < 1500)) (first, true)
  let (result, took) ← (bench.withLimits { seconds := 1 }).compile ["say hello", "loop"]
  checkEq s!"a pass that never ends is stopped (after {took} ms)" (result.log.splitOn "\n", decide (took < 4000))
    (["say hello: hello", "", "! Stopped after 1 seconds."], true)
  let first ← bench.process
  let (_, _) ← bench.compile ["say hello"] (startsOver := true)
  let second ← bench.process
  check "whoever starts over gets another one" (second != first)
  IO.sleep 1100
  IO.FS.writeFile bench.compiler.format "changed"
  let third ← bench.process
  check "so does a document whose format has changed" (third != second)
  let others := bench.compiler.texmf.push (bench.folder / "outside")
  let fourth ← { bench with compiler.texmf := others }.process
  check "or one that finds other packages" (fourth != third)
  let settled (settings : String) : IO String :=
    { bench with others := #[{ path := "latexmkrc", content := .text settings }] }.process
  let fifth ← settled "$pdflatex = 'pdflatex %O \"\\\\def\\\\draft{}\\\\input{%S}\"';"
  let sixth ← settled "$pdflatex = 'pdflatex %O \"\\\\def\\\\draft{}\\\\input{%S}\"';\n$bibtex_use = 2;"
  check "or one with other settings for the engine, but not if the rest of them changes" (fifth != fourth && sixth == fifth)

private def checkBreaking (bench : Bench) (engines : IO Engines) : Checks Unit := do
  let limits : Sandbox.Limits := { memory := 300 * 1024 * 1024, files := 20 * 1024 * 1024 }
  let cases := [
    ("breaks", ["break"], "break: whole"),
    ("takes too much memory", ["grow-memory"], "! Stopped because it used more than 300 MB of memory."),
    ("makes too many files", ["fill 30"], "! Stopped because it wrote more than 20 MB.")]
  for (what, lines, expected) in cases do
    let bench := { bench with compiler.engines := ← engines }.withLimits limits
    let first ← bench.process
    checkEq s!"if it {what}, the pass is made without it" ((← bench.logOf lines).filter (!·.isEmpty)).getLast? (some expected)
    check "and so are the next ones" (first != (← bench.process) && (← bench.process) != (← bench.process))
  let bench := { bench with compiler.engines := ← engines }
  let (_, _) ← bench.compile ["say a", "pdf a"]
  checkEq "one that breaks at a page is ready at once" (← bench.see [{ path := root, position := 0 }] [text root 2 "crash"]) (some #[])
  check "and makes no more" (← bench.engine?).isNone
  let bench := { bench with compiler.engines := ← engines }
  let (_, _) ← bench.compile ["put ../../outside/new; text", "put new.aux; text"]
  checkEq "what it makes stays inside of the output folder" ((← (bench.folder / "outside").readDir).map (·.fileName)) #["private"]
  check "where it is put" (← (bench.folder / "compile" / "output" / "new.aux").pathExists)
  let input := bench.folder / "compile" / "input" / "thesis" / "main.tex"
  let attempts := [s!"write {input}", s!"write {bench.folder / "compile" / "output" / "new.aux"}", "write /tmp/typeproof-escape"]
  checkEq "it cannot write anything itself" ((← bench.logOf attempts).filter (·.endsWith ": refused")).length attempts.length
  bench.compiler.engines.forM (·.dismissIn bench.folder)

private def checkRoom (bench : Bench) : Checks Unit := do
  let megabyte := 1024 * 1024
  let among (engines : Engines) (folder : String) : Bench := { bench with folder := bench.folder / folder, compiler.engines := engines }
  for folder in ["one", "two"] do
    IO.FS.createDir (bench.folder / folder)
    IO.FS.writeFile (bench.folder / folder / "upload") "upload"
  let engines ← Engines.new (budget := 500 * megabyte)
  let (one, two) := (among engines "one", among engines "two")
  let (_, _) ← one.compile ["say a"]
  let (_, _) ← two.compile ["say a"]
  checkEq "an engine that has just worked does not make way for another" ((← one.engine?).isSome, (← two.engine?).isSome) (true, false)
  engines.dismissIn bench.folder
  let engines ← Engines.new (budget := 700 * megabyte)
  let (one, two) := (among engines "one", among engines "two")
  let (_, _) ← one.compile ["hold 300"]
  let (_, _) ← two.compile ["hold 500"]
  checkSoon "if all of them have too much memory, the one goes that was idle for longest" do
    return (← one.engine?).isNone && (← two.engine?).isSome
  engines.dismissIn (bench.folder / "two")
  check "those of a project end with it" (← two.engine?).isNone
  let engines ← Engines.new (budget := 500 * megabyte) (patience := 1500)
  let one := among engines "one"
  let (_, _) ← one.compile ["say a"]
  check "an engine stays" (← one.engine?).isSome
  checkSoon "until it has had nothing to do for a while" (return (← one.engine?).isNone)
  checkSoon "no engine is left running" do
    let running ← IO.Process.output { cmd := "/bin/ps", args := #["-A", "-o", "args="] }
    return !running.stdout.contains bench.folder.toString

/-- Checks the input folder by itself, because an engine that stays holds on to it. -/
private def checkFolder (bench : Bench) : Checks Unit := do
  let path := bench.folder / "kept"
  let folder ← Compiler.InputFolder.make path
  let text (path text : String) : Compiler.Source := { path, content := .text text }
  let upload (path : String) : Compiler.Source := { path, content := .file (bench.folder / "upload") }
  let times : IO (List (String × IO.FS.SystemTime)) := do
    let files ← (← path.walkDir).filterM fun file => return !(← file.isDir)
    let files ← files.mapM fun file => return ((file.toString.drop (path.toString.length + 1)).copy, (← file.metadata).modified)
    return (files.qsort (·.1 < ·.1)).toList
  folder.fill #[text "main.tex" "one", text "part/a.tex" "a", text "part/b.tex" "b", upload "plot.png"]
  let before ← times
  IO.sleep 20
  folder.fill #[text "main.tex" "two", text "part/a.tex" "a", upload "plot.png", text "part/b.tex" "b"]
  checkEq "only what is different is written again"
    ((← times).filter fun file => !before.contains file).unzip.1 ["main.tex"]
  folder.fill #[text "part" "a file", text "main.tex/deep.tex" "a folder", upload "Plot.png"]
  checkEq "files and folders can take the places of each other" (← times).unzip.1 ["Plot.png", "main.tex/deep.tex", "part"]
  checkEq "and have what they should"
    (← ["Plot.png", "main.tex/deep.tex", "part"].mapM fun (name : String) => (IO.FS.readFile (path / name) : IO String))
    ["upload", "a folder", "a file"]

/-- Has the engine of this repository show a page. In the sandbox, it needs more than the one that takes its place in the other checks,
and that is not the same on each system. -/
private def checkLeantex (bench : Bench) : Checks Unit := do
  unless (← IO.Process.output { cmd := bench.leantex.toString }).stderr.contains "--stay" do
    return ← IO.println "       leantex cannot stay yet."
  let bench ← bench.withLeantex
  let rule (width : Nat) : String := s!"\\hrule height 5pt width {width}pt \\penalty-10000"
  let (result, _) ← bench.compile [rule 10, rule 20, "\\end"]
  check "leantex stays in the sandbox after it has made a PDF" (result.pdf.isSome && (← bench.engine?).isSome)
  let changed := text root 2 ("\n".intercalate [rule 10, rule 30, "\\end"])
  let seen ← bench.see [{ path := root, position := (rule 10).length + 5 }] [changed]
  checkEq "and shows a page whose text changes" (seen.map (·.map fun (number, errors, _) => (number, errors))) (some #[(2, 0)])
  bench.compiler.engines.forM (·.dismissIn bench.folder)

def staying : Checks Unit := Bench.using fun bench => do
  let engines : IO Engines := Engines.new (budget := 2048 * 1024 * 1024)
  let bench := { bench with compiler.engines := ← engines }
  checkPages bench
  checkHalfTyped bench
  checkInterrupting bench
  checkMoving bench
  checkProcesses bench
  bench.compiler.engines.forM (·.dismissIn bench.folder)
  checkBreaking bench engines
  checkLeantex { bench with compiler.engines := ← engines }
  checkRoom bench
  checkFolder bench

end Tests.Server
