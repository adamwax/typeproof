import Std.Async
import Tests.Server.Bench

namespace Tests.Server

open Net
open Std.Async
open System (FilePath)

/-- Checks that each line went as expected, given as what follows it in the log. -/
private def checkLines (bench : Bench) (lines : List (String × String)) : Checks Unit := do
  let (result, _) ← bench.compile (lines.map (·.1))
  for (line, expected) in lines do
    let expected := s!"{line}: {expected}"
    check s!"in the sandbox, {expected.replace bench.folder.toString "."}" <|
      (result.log.splitOn "\n").contains expected
  unless result.succeeded do
    check "the attempts ran to their end" false
    IO.println s!"       {result.log}"

private def checkStopped (name : String) (bench : Bench) (line reason : String) : Checks Unit := do
  let (result, took) ← bench.compile [line, "pdf late"]
  check s!"{name} (stopped after {took} ms)" <|
    !result.succeeded && result.pdf.isNone && result.log.endsWith s!"! {reason}" && took < 8000
  unless result.log.endsWith s!"! {reason}" do IO.println s!"       {result.log.takeEnd 300}"

private def checkCompiling (bench : Bench) : Checks Unit := do
  let (result, took) ← bench.compile ["say hello", "pdf first"]
  bench.check s!"a compile gives a PDF and a log (in {took} ms)" <|
    result.succeeded && result.log == "say hello: hello\npdf first: written\n"
  bench.checkEq "the PDF is the one that was written"
    (← result.pdf.mapM fun path => (IO.FS.readFile path : IO String)) (some "%PDF-1.7 first\n%%EOF\n")
  let isFull := match ← (bench.compile ["torn figures/drawn/plot.png"]).toBaseIO with
    | .ok _ => false
    | .error error => Store.Disk.isFull error
  bench.check "a PDF that lacks its end counts as a full disk" isFull
  let (_, _) ← bench.compile ["passes 3"]
  bench.checkEq "passes repeat until the auxiliary files settle" (← bench.passes) "3"
  let (result, _) ← bench.compile ["passes 9"]
  bench.check "a later compile starts from the auxiliary files of the last" (result.log == "passes 9: 8\n")
  let logs ← (List.range 2).mapM fun _ => return (← bench.compile ["count-runs"]).1.log
  bench.checkEq "a compile that changes only its output takes one pass" logs ["count-runs: 1\n", "count-runs: 2\n"]
  let (result, _) ← bench.compile ["count-runs", "commands \\norm{}"]
  bench.checkEq "and so does one that finds other commands" (result.log, result.commands.bind String.fromUTF8?)
    ("count-runs: 3\ncommands \\norm{}: listed\n", some "\\norm{}")
  let (result, _) ← bench.compile ["count-runs", "pdf placed", "sources a.tex b.tex"]
  bench.checkEq "or that reads other files, which it tells" (result.log, ← bench.sources)
    ("count-runs: 4\npdf placed: written\nsources a.tex b.tex: noted\n", some #["a.tex", "b.tex"])
  let (result, _) ← bench.compile ["pdf without places"]
  bench.check "a later PDF does not get the places of that one" (result.pdf.isSome && (← bench.sources).isNone)
  let (_, _) ← bench.compile ["leave broken"]
  let (result, _) ← bench.compile ["expect ", "pdf clean"]
  bench.check "an auxiliary file that breaks the next version is cleared away" <|
    result.succeeded && result.pdf.isSome
  let (result, _) ← bench.compile ["say before", "pdf partial", "fail"]
  bench.check "a run with errors fails, but still shows its PDF and log" <|
    !result.succeeded && result.pdf.isSome && result.log.startsWith "say before: before"
  let (result, _) ← bench.compile ["commands \\norm[]{}", "fail"]
  bench.checkEq "and tells which commands it found" (result.commands.bind String.fromUTF8?) (some "\\norm[]{}")
  let (result, _) ← bench.compile ["say hello"]
  bench.check "a run without a PDF does not show the last one" (result.succeeded && result.pdf.isNone)
  bench.check "nor its commands" result.commands.isNone
  let missing := bench.folder / "missing"
  for (what, compiler) in [
      ("a sandbox", { bench.compiler with sandbox := none }),
      ("an engine", { bench.compiler with leantex := missing }),
      ("a format", { bench.compiler with format := missing })] do
    let (result, _) ← { bench with compiler }.compile ["pdf late"]
    bench.check s!"without {what} nothing is compiled: {result.log}" <|
      !result.succeeded && result.pdf.isNone && result.log.startsWith "! This server has no"
  let (result, _) ← { bench with compiler.texmf := #[missing, bench.folder / "more"] }.compile ["trees"]
  bench.checkEq "a folder for TeX that is missing is left out" result.log "trees: #[more]\n"

private def checkEngines (bench : Bench) : Checks Unit := do
  let log (lines : List String) : IO (List String) := return ((← bench.compile lines).1.log.splitOn "\n").filter (!·.isEmpty)
  bench.checkEq "pdfLaTeX is the usual engine" (← log ["format"]) ["format: latex.fmt"]
  bench.checkEq "a main file can ask for XeLaTeX" ((← log ["% !TeX program = xelatex", "format"]).drop 1) ["format: xelatex.fmt"]
  bench.checkEq "or for LaTeX" ((← log ["% !TeX program = latex", "format"]).drop 1) ["format: latex.fmt for DVI"]
  bench.checkEq "which starts anew if the last engine was another one"
    ((← log ["% !TeX program = latex", "count-runs", "format"]).drop 1 ++ (← log ["% !TeX program = pdflatex", "count-runs", "format"]).drop 1)
    ["count-runs: 1", "format: latex.fmt for DVI", "count-runs: 1", "format: latex.fmt"]
  -- How the last run goes for a document with a package, after what the engines say about its pictures.
  let drawing (package : String) (pictures : List String) : IO (List String) :=
    return (← log ([r"\documentclass{article}\usepackage{" ++ package ++ "}"] ++ pictures ++ ["count-runs", "format"])).filter fun line =>
      ["count-runs: ", "format: "].any (line.startsWith ·)
  let (forDvi, forPdf) := ("format: latex.fmt for DVI", "format: latex.fmt")
  let (special, failing) := ("pdflatex-says <special> ps: gsave", "pdflatex-says _Not_Configured_For_This_Format")
  let photo := ["pdflatex-says <photo.png, id=1, 9pt x 9pt>",
    "latex-says ! LaTeX Error: Cannot determine size of graphic in photo.png (no BoundingBox)."]
  bench.startOver
  bench.checkEq "it also takes over if pdfLaTeX leaves out something in PostScript" (← drawing "color" [special]) ["count-runs: 1", forDvi]
  bench.checkEq "and from then on, it is chosen at once" (← drawing "color" [special]) ["count-runs: 2", forDvi]
  bench.checkEq "until there is a picture that only pdfLaTeX can read" (← drawing "color" (special :: photo)) ["count-runs: 1", forPdf]
  bench.startOver
  bench.checkEq "a document that loads PSTricks gets LaTeX first" (← drawing "pstricks" [special]) ["count-runs: 1", forDvi]
  bench.checkEq "and pdfLaTeX if it has such a picture" (← drawing "pstricks" (special :: photo)) ["count-runs: 1", forPdf]
  bench.checkEq "which then keeps it" (← drawing "pstricks" (special :: photo)) ["count-runs: 2", forPdf]
  bench.checkEq "unless it has errors in place of drawings" (← drawing "pstricks" (failing :: photo)) ["count-runs: 1", forDvi]
  bench.checkEq "and then LaTeX keeps it" (← drawing "pstricks" (failing :: photo)) ["count-runs: 2", forDvi]
  let warning := "leantex Warning: This document is for LuaLaTeX, which this server does not have. XeLaTeX has set it instead."
  let forLua (lines : List String) : IO (List String) :=
    return (← log ("% !TeX program = lualatex" :: lines)).filter (· != "% !TeX program = lualatex: refused")
  bench.checkEq "or for LuaLaTeX, whose place XeLaTeX takes" (← forLua ["format"]) [warning, "format: xelatex.fmt"]
  let insisting := [r"\RequireLuaTeX", "count-runs"]
  let found (runs : Nat) := [warning, r"\relax        : refused", s!"count-runs: {runs}"]
  bench.startOver
  bench.checkEq "a document that insists on LuaLaTeX gets its answers" (← forLua insisting) (found 1)
  bench.checkEq "and from then on, it gets them at once" (← forLua insisting) (found 2)
  bench.checkEq "but not if it runs programs in Lua" (← forLua (r"\directlua{}" :: insisting))
    [warning, r"\directlua{}: refused", r"\RequireLuaTeX: no", "! LuaTeX is required.", "count-runs: 3"]
  let needy := [r"\documentclass{cv}", "count-runs", "need xelatex.fmt", "pdf made"]
  let found (runs : Nat) := [r"\documentclass{cv}: refused", s!"count-runs: {runs}", "need xelatex.fmt: there", "pdf made: written"]
  bench.startOver
  bench.checkEq "XeLaTeX starts anew if the log asks for it" (← log needy) (found 1)
  bench.checkEq "and from then on, it is chosen at once" (← log needy) (found 2)
  bench.checkEq "even if the document loads more" ((← log (r"\usepackage{color}" :: needy)).drop 1) (found 3)
  bench.checkEq "until it loads something else" ((← log [r"\documentclass{article}", "count-runs", "format"]).drop 1)
    ["count-runs: 1", "format: latex.fmt"]
  bench.checkEq "a main file that asks for pdfLaTeX keeps it" ((← log ("% !TeX program = pdflatex" :: needy)).drop 3)
    ["need xelatex.fmt: missing", "! xelatex.fmt is required.", "pdf made: written"]
  let bench := { bench with compiler.xelatexFormat := bench.folder / "missing" }
  for lines in [["% !TeX program = xelatex", "pdf made"], needy] do
    let (result, _) ← bench.compile lines
    bench.checkEq s!"without XeLaTeX, there is only a message: {lines}" (result.pdf.isNone, result.log)
      (true, "! This document needs XeLaTeX, which this server could not build from its TeX Live.")

/-- Checks which file a document sees if programs have written one with the same name as another of the project. -/
private def checkHiding (bench : Bench) : Checks Unit := do
  bench.startOver
  let last (own : Option String) (lines : List String) : IO (Option String) := do
    let others := own.toArray.map fun text => { path := "notes.txt", content := .text text }
    let (result, _) ← { bench with others }.compile lines
    return (result.log.trimAscii.copy.splitOn "\n").getLast?
  let writes := ["put notes.txt; written", "show notes.txt"]
  bench.checkEq "a document sees what it has written" (← last none writes) (some "show notes.txt: written")
  bench.checkEq "until the project gets a file with this name" (← last "own" ["show notes.txt"]) (some "show notes.txt: own")
  bench.checkEq "if it writes that one, too, it sees what is newer" (← last "own" writes) (some "show notes.txt: written")
  bench.checkEq "also later" (← last "own" ["show notes.txt"]) (some "show notes.txt: written")
  bench.checkEq "that is the one of the project once it changes" (← last "new" ["show notes.txt"]) (some "show notes.txt: new")
  let enclosing (text : String) : List String :=
    ["\\begin{filecontents*}[noheader]{\\jobname.txt}", text, "\\end{filecontents*}", s!"once main.txt; {text}", "show main.txt"]
  let shown ← ["one", "two"].mapM fun text => last none (enclosing text)
  bench.checkEq "it sees what it has in `filecontents` now" shown [some "show main.txt: one", some "show main.txt: two"]
  let runs ← ["a", "b"].mapM fun text => last none (enclosing "two" ++ [s!"say {text}", "count-runs"])
  bench.checkEq "but nothing is written again if that is the same" runs [some "count-runs: 1", some "count-runs: 2"]
  bench.checkEq "and it is gone together with that" (← last none ["show main.txt"]) (some "show main.txt: ?")

/-- What a `latexmkrc` in the main folder of the project changes. -/
private def checkSettings (bench : Bench) : Checks Unit := do
  let log (settings : String) (lines : List String) (files : List (String × String) := []) : IO (List String) := do
    let others := (("latexmkrc", settings) :: files).toArray.map fun (path, text) => { path, content := .text text }
    let (result, _) ← { bench with others }.compile lines
    return (result.log.splitOn "\n").filter (!·.isEmpty)
  bench.checkEq "a latexmkrc can choose the engine" (← log "$pdf_mode = 5;" ["format"]) ["format: xelatex.fmt"]
  for mode in [2, 3] do
    bench.checkEq s!"it is LaTeX if the PDF comes from PostScript or a DVI file: {mode}" (← log s!"$pdf_mode = {mode};" ["format"])
      ["format: latex.fmt for DVI"]
  bench.checkEq "but the main file comes first" ((← log "$pdf_mode = 5;" ["% !TeX program = pdflatex", "format"]).drop 1)
    ["format: latex.fmt"]
  bench.checkEq "and if it chooses pdfLaTeX, the log can ask for XeLaTeX" (← log "$pdf_mode = 1;" ["need xelatex.fmt"])
    ["need xelatex.fmt: there"]
  bench.checkEq "if its engine is not here, the log says so first" (← log "\n$pdf_mode = 4;" ["format"])
    ["latexmkrc Warning: This server has no `lualatex`, so XeLaTeX sets the document on input line 2.", "format: xelatex.fmt"]
  bench.checkEq "also if it is one of those for Japanese" (← log "$latex = 'uplatex %O %S';\n$pdf_mode = 3;" ["format"])
    ["latexmkrc Warning: This server has no `uplatex`, so pdfLaTeX sets the document on input line 1.", "format: latex.fmt"]
  let setting := r#"$pdflatex = 'pdflatex %O "\def\final{}\input{%S}"';
ensure_path('TEXINPUTS', './styles//');
$ENV{TZ} = 'Asia/Tokyo';"#
  bench.checkEq "it says where LaTeX looks for files, what it reads first, and which time it is"
    (← log setting ["search", "opening", "clock"])
    ["search: #[thesis/styles//, styles//]", r"opening: \def\final{}", "clock: 540"]
  bench.checkEq "without it, all of that is as usual" (← log "" ["search", "opening"]) ["search: #[]", "opening: "]
  bench.checkEq "a time zone that nobody knows is one for the log" ((← log "$ENV{TZ} = 'Atlantis';" ["say hello"]).headD "")
    "latexmkrc Warning: This server does not know the time zone `Atlantis` on input line 1."
  let database := ("bib/deep/refs.bib", "@article{a, title = {A}, crossref = {p}}\n@article{p, title = {P}}")
  let citing (settings : String) : IO (List String) := return (← log settings ["cite a"] [database]).take 2
  bench.checkEq "it says where BibTeX looks for databases" (← citing "ensure_path('BIBINPUTS', './bib//');")
    ["cite a: a in A", "This is BibTeX, Version 0.99e (leanbib)"]
  bench.checkEq "and when others refer to an entry often enough"
    (← citing "ensure_path('BIBINPUTS', './bib//');\n$bibtex = 'bibtex -min-crossrefs=1 %O %B';") ["cite a: a in A", "p in P"]
  let style (mark : String) : String :=
    s!"keyword \"\\\\entry\" preamble \"\" postamble \"\\n\" group_skip \"\" item_0 \"\\n{mark} \""
  let sorted (settings : String) (lines : List String) : IO (List String) :=
    return (← log settings lines [("first.ist", style "*"), ("own.ist", style "+")]).filter fun line =>
      ["* ", "+ "].any (line.startsWith ·) && line.contains ','
  bench.checkEq "it says how the index is sorted" (← sorted "$makeindex = 'makeindex -s own.ist %O -o %D %S';"
    ["put main.idx; \\entry{b}{1}; \\entry{a}{2}", "show main.ind"]) ["+ a, 2", "+ b, 1"]
  bench.checkEq "and what else makeindex sorts" (← sorted
    "add_cus_dep('sym', 'syl', 0, 'sort_it');\nsub sort_it { system(\"makeindex -s own.ist -o $_[0].syl $_[0].sym\"); }"
    ["put main.sym; \\entry{b}{1}; \\entry{a}{2}", "show main.syl"]) ["+ a, 2", "+ b, 1"]
  bench.checkEq "if a file is missing that a program would make for it, the log says which one"
    ((← log "add_cus_dep('svg', 'pdf', 0, 'draw');\nsub draw { system(\"inkscape $_[0].svg\"); }"
      ["say File `plot.pdf' not found"] [("plot.svg", "")]).headD "")
    "latexmkrc Warning: This server has no `inkscape` to make plot.pdf from plot.svg on input line 1."
  bench.checkEq "but the labels of another document need no program"
    (← log "add_cus_dep('tex', 'aux', 0, 'label');\nsub label { system(\"latexmk -cd -pdf $_[0]\"); }"
      ["say No file supplement.aux."] [("supplement.tex", "")]) ["say No file supplement.aux.: No file supplement.aux."]
  bench.check "it matters to every document, and a file with its name in a folder to none" <|
    Compiler.isRead (some ∅) "latexmkrc" && Compiler.isRead (some ∅) ".latexmkrc" && !Compiler.isRead (some ∅) "thesis/latexmkrc"

private def checkBibliography (bench : Bench) : Checks Unit := do
  let source (path text : String) : Compiler.Source := { path, content := .text text }
  let database (title : String) : Compiler.Source := source "thesis/refs.bib" <|
    "\n".intercalate (["knuth", "lamport"].map (s!"@article\{{·}, title = \{{title}}}")) ++ "\n@endless{endless}"
  let logOf (bench : Bench) (key title : String) : IO (List String) := do
    let (result, _) ← { bench with others := #[database title] }.compile [s!"cite {key}"]
    return (result.log.splitOn "\n").filter fun line => ["cite ", "This is BibTeX", "Warning"].any (line.startsWith ·)
  let said (key title : String) : List String :=
    [s!"cite {key}: {key} in {title}", "This is BibTeX, Version 0.99e (leanbib)", s!"Warning--empty journal in {key}"]
  let made : IO IO.FS.SystemTime :=
    return (← (bench.folder / "compile" / "output" / "main.bbl").metadata).modified
  bench.checkEq "what an included file cites is looked up between passes, and the log says what BibTeX did"
    (← logOf bench "knuth" "books") (said "knuth" "books")
  let first ← made
  bench.checkEq "its warnings stay if nothing changes" (← logOf bench "knuth" "books") (said "knuth" "books")
  bench.check "though it is not looked up again" ((← made) == first)
  bench.checkEq "it is if a database changed" (← logOf bench "knuth" "papers") (said "knuth" "papers")
  bench.checkEq "or a citation" (← logOf bench "lamport" "papers") (said "lamport" "papers")
  let (result, _) ← { bench with others := #[database "books"] }.compile ["pdf flawed", "cite knuth", "fail"]
  bench.check "a document with errors gets its bibliography, too" <|
    !result.succeeded && (result.log.splitOn "\n").contains "cite knuth: knuth in books"
  let flawed := source "thesis/refs.bib" "@article{knuth, title = {books}, title}"
  let (result, _) ← { bench with others := #[flawed] }.compile ["pdf cited", "cite knuth"]
  bench.check "a mistake in a database is in the log, and the document is made" <|
    result.succeeded && result.pdf.isSome && result.log.contains "\"}\" immediately follows a field name---line 1 of file thesis/refs.bib"
  let bringing := #[source "main.bbl" "an older one", source "thesis/refs.bib" "@article{knuth,\n  title = {One},\n  journal = {A & B}}"]
  let (result, _) ← { bench with others := bringing }.compile [
    "put main.blg; Database file #1: refs.bib", "put main.bbl; \\bibitem{knuth}; \\newblock In A & B.; \\end{thebibliography}",
    "pdflatex-says (./main.bbl", "pdflatex-says ! Misplaced alignment tab character &.", "pdflatex-says l.2 \\newblock In A &",
    "pdflatex-says                      B."]
  bench.checkEq "what TeX finds wrong in a bibliography leads to the database, and not to one that the paper brings"
    (Web.TexLog.problems result.log) #[{
      severity := .error, file := some "thesis/refs.bib", line := some 3, message := "Misplaced alignment tab character &."
      excerpt := "journal = {A & B}}" }]
  bench.startOver
  let (result, _) ← bench.compile ["leave nothing"]
  bench.checkEq "a document without a bibliography needs no BibTeX" result.log "leave nothing: left\n"
  let alone := { bench with compiler.leanbib := bench.folder / "missing" }
  alone.startOver
  bench.checkEq "without BibTeX, LaTeX runs alone" (← logOf alone "knuth" "books") ["cite knuth: ?"]
  let finishedWith (others : Array Compiler.Source) : Bench :=
    { bench with others := #[source "thesis/main.bbl" "", source "main.bbl" "finished"] ++ others }
  let finished := finishedWith #[]
  let (result, _) ← finished.compile ["cite knuth"]
  bench.checkEq "a paper with its finished bibliography and no database keeps it" result.log "cite knuth: ?\n"
  -- What `revtex4-2` leaves, which asks for a database that it writes itself.
  let asking := ["put mainNotes.bib; @article{note, title = {itself}}",
    "put main.aux; \\citation{knuth}; \\citation{note}; \\bibstyle{short}; \\bibdata{mainNotes,refs}"]
  let shown (bench : Bench) (lines : List String) : IO String := do
    let (result, _) ← bench.compile (lines ++ ["show main.bbl"])
    return ((result.log.splitOn "\n").findSome? (·.dropPrefix? "show main.bbl: ")).elim "" (·.copy)
  bench.checkEq "it does if LaTeX writes a database, or the project has another one"
    (← shown (finishedWith #[source "old.bib" ""]) asking) "finished"
  bench.checkEq "with the right one, it gets a new bibliography" (← shown (finishedWith #[database "books"]) asking) "knuth in books"
  bench.checkEq "and without it, its own again" (← shown finished asking) "finished"
  let (result, _) ← (finishedWith #[database "books"]).compile
    ["put main.aux; \\citation{knuth}; \\bibstyle{short}; \\bibdata{missing,refs}", "show main.bbl"]
  bench.check "if only one of its databases is missing, too, and the log says which"
    (["show main.bbl: finished\n", "\nI couldn't open database file missing.bib\n"].all (result.log.contains ·))
  let (result, _) ← bench.compile ["put main.aux; \\citation{knuth}; \\bibstyle{short}; \\bibdata{missing}", "show main.bbl"]
  bench.check "without any database there is no bibliography, rather than an empty one" (result.log.contains "show main.bbl: ?\n")
  bench.checkEq "a database that the document writes counts, too"
    (← shown finished ["put refs.bib; @article{knuth, title = {itself}}", "cite knuth"]) "knuth in itself"
  bench.startOver
  -- What packages such as `chapterbib` and `multibib` leave.
  let ask (name key : String) : String := s!"put {name}.aux; \\citation\{{key}}; \\bibstyle\{short}; \\bibdata\{refs}"
  let parts := { bench with others := #[database "books", source "more.bbl" "finished"] }
  let (result, _) ← parts.compile [ask "figures/one" "knuth", ask "more" "lamport", ask "unread" "missing",
    "put main.sought; figures/one.bbl; more.bbl", "show figures/one.bbl", "show more.bbl", "show unread.bbl"]
  bench.checkEq "each file that asks for a bibliography of its own gets one if the document looks for it, in one log for all"
    ((result.log.splitOn "\n").filter fun line => ["show ", "This is BibTeX", "The top", "Warning"].any (line.startsWith ·))
    ["show figures/one.bbl: knuth in books", "show more.bbl: lamport in books", "show unread.bbl: ?",
      "This is BibTeX, Version 0.99e (leanbib)", "The top-level auxiliary file: figures/one.aux", "Warning--empty journal in knuth",
      "The top-level auxiliary file: more.aux", "Warning--empty journal in lamport"]
  let (result, _) ← { parts with others := #[source "more.bbl" "finished"] }.compile [ask "more" "lamport", "show more.bbl"]
  bench.checkEq "one that the project brings without its databases stays" result.log
    (s!"{ask "more" "lamport"}: done\nshow more.bbl: finished\n")
  bench.startOver
  let bench := { bench.withLimits { seconds := 2 } with others := #[database "books"] }
  let (result, _) ← bench.compile ["pdf cited", "cite endless"]
  bench.check "a BibTeX that does not end is stopped, and what LaTeX made is shown" <|
    !result.succeeded && result.pdf.isSome
  bench.check "together with what both said" <|
    result.log.startsWith "pdf cited: written\ncite endless: ?\n\nThis is BibTeX, Version 0.99e (leanbib)\n" &&
      result.log.endsWith "\nDatabase file #1: refs.bib\n\n! Stopped after 2 seconds."

/-- Leaves a control file that asks Biber for entries, as the package `biblatex` does. -/
private def ask (keys : List String) : String :=
  "; ".intercalate (["put main.bcf",
    "<bcf:controlfile version=\"3.11\" bltxversion=\"3.23\" xmlns:bcf=\"https://sourceforge.net/projects/biblatex\">",
    "<bcf:bibdata section=\"0\"><bcf:datasource type=\"file\" datatype=\"bibtex\">refs.bib</bcf:datasource></bcf:bibdata>",
    "<bcf:section number=\"0\">"] ++ keys.map (s!"<bcf:citekey order=\"1\">{·}</bcf:citekey>") ++
    ["</bcf:section>", "</bcf:controlfile>"])

private def checkBiber (bench : Bench) : Checks Unit := do
  let project (files : List (String × String)) : Bench :=
    { bench with others := (files.map fun (path, text) => { path, content := .text text }).toArray }
  let database (text : String) := project [("thesis/refs.bib", text)]
  let books := database "@book{knuth, title = {One}}\n@book{lamport,}"
  -- The entries that the last pass finds, and what Biber complains about.
  let compile (bench : Bench) (lines : List String) : IO (List String) := do
    let (result, _) ← bench.compile (lines ++ ["show main.bbl"])
    return (result.log.splitOn "\n").filterMap fun line =>
      match line.splitOn "leanbiber> " with
      | [_, said] => if said.startsWith "INFO" then none else some said
      | _ => if line.contains "\\entry" || line.startsWith "   -- " then some line.trimAscii.copy else none
  let made : IO IO.FS.SystemTime :=
    return (← (bench.folder / "compile" / "output" / "main.bbl").metadata).modified
  let entry (key type : String) : String := s!"\\entry\{{key}}\{{type}}\{}\{}"
  let unknown := "WARN - I didn't find a database entry for 'missing' (section 0)"
  bench.checkEq "a document with a control file gets its references from Biber, and the log says what is wrong with them"
    (← compile books [ask ["knuth", "missing"]]) [entry "knuth" "book", unknown]
  let first ← made
  bench.checkEq "both stay if nothing changes" (← compile books [ask ["knuth", "missing"]]) [entry "knuth" "book", unknown]
  bench.check "though Biber does not run again" ((← made) == first)
  bench.checkEq "it does if a citation changed" (← compile books [ask ["lamport"]]) [entry "lamport" "book"]
  bench.checkEq "or a database" (← compile (database "@article{lamport,}") [ask ["lamport"]]) [entry "lamport" "article"]
  let broken := database "@article{lamport,\n  title = {One}\n  author = {Two}\n}"
  bench.checkEq "while a database cannot be read, the last references stay, and the log says where the mistake is"
    (← compile broken [ask ["lamport"]]) [entry "lamport" "article",
      "ERROR - BibTeX subsystem: refs.bib, line 3, syntax error: found \"author\", expected end of entry (\"}\" or \")\") \
        (skipping to next \"@\")", "-- thesis/refs.bib, line 3: author = {Two}"]
  let (result, _) ← (database "@article{knuth, title = {One}}").compile ["cite knuth"]
  bench.check "a document that leaves no control file any more gets them from BibTeX" (result.log.contains "cite knuth: knuth in One")
  let list (format : String) : String :=
    s!"% $ biblatex auxiliary file $\n% $ biblatex bbl format version {format} $\n\\entry\{old}\{book}\{}\n"
  let (own, renewed) := (project [("main.bbl", list "3.2")], entry "old" "book")
  bench.checkEq "a paper that brings its references and no database keeps them, in the format that is read now"
    (← compile own [ask ["knuth"]]) [renewed]
  bench.checkEq "or as they are, if that one is not known" (← compile (project [("main.bbl", list "2.6")]) []) ["\\entry{old}{book}{}"]
  bench.checkEq "or if the paper brings its own biblatex, too"
    (← compile (project [("main.bbl", list "3.2"), ("biblatex.sty", "")]) []) ["\\entry{old}{book}{}"]
  let package := bench.folder / "texmf" / "tex" / "latex" / "biblatex" / "biblatex.sty"
  IO.FS.createDirAll (package.parent.getD "")
  for (format, expected) in [("3.2", "\\entry{old}{book}{}"), ("3.3", renewed)] do
    IO.FS.writeFile package s!"\\def\\blx@bblversion\{{format}}"
    bench.checkEq s!"where biblatex reads format {format}, they are in that one" (← compile own []) [expected]
  IO.FS.removeDirAll (bench.folder / "texmf" / "tex")
  let (result, _) ← bench.compile ["say File 'main.bbl' is wrong format version - expected 3.3"]
  bench.check "the log says what to do about references that biblatex does not read" <|
    (result.log.splitOn "\n").getLast?.any (·.startsWith "! This paper brings a .bbl file for another version of biblatex.")
  bench.startOver
  bench.checkEq "without Biber, LaTeX runs alone"
    (← compile { books with compiler.leanbiber := bench.folder / "missing" } [ask ["knuth"]]) []

/-- A style for `leanindex` that writes each entry on a line of its own, after a mark. -/
private def indexStyle (keyword mark : String) : String :=
  s!"keyword \"\\\\{keyword}\" preamble \"\" postamble \"\\n\" group_skip \"\" item_0 \"\\n{mark} \""

private def checkIndexes (bench : Bench) : Checks Unit := do
  let nomencl := bench.folder / "texmf" / "makeindex" / "nomencl.ist"
  IO.FS.createDirAll (nomencl.parent.getD "")
  IO.FS.writeFile nomencl (indexStyle "nomenclatureentry" "-")
  let own (mark : String) : Compiler.Source := { path := "own.ist", content := .text (indexStyle "indexentry" mark) }
  -- The entries that the last pass finds, and how makeindex begins and complains.
  let compile (bench : Bench) (lines : List String) : IO (List String) := do
    let (result, _) ← bench.compile lines
    return (result.log.splitOn "\n").filter fun line =>
      ["* ", "+ ", "- ", "Scanning input", "Index style", "   -- "].any (line.startsWith ·)
  let sorted (bench : Bench) (lines : List String) := compile bench (lines ++ ["show main.ind"])
  let entries := "put main.idx; \\indexentry{b}{1}; \\indexentry{a}{2}"
  let scanned := "Scanning input file main.idx....done (2 entries accepted, 0 rejected)."
  let made : IO IO.FS.SystemTime :=
    return (← (bench.folder / "compile" / "output" / "main.ind").metadata).modified
  let styled := { bench with others := #[own "*"] }
  bench.checkEq "an index is sorted between passes in the style that the project has"
    (← sorted styled [entries]) ["* a, 2", "* b, 1", scanned]
  let first ← made
  bench.checkEq "what makeindex said stays if nothing changes" (← sorted styled [entries]) ["* a, 2", "* b, 1", scanned]
  bench.check "though the index is not sorted again" ((← made) == first)
  bench.checkEq "it is if the style changed" (← sorted { bench with others := #[own "+"] } [entries]) ["+ a, 2", "+ b, 1", scanned]
  bench.checkEq "or an entry" (← sorted styled ["put main.idx; \\indexentry{c}{1}"])
    ["* c, 1", "Scanning input file main.idx....done (1 entries accepted, 0 rejected)."]
  bench.checkEq "so is a second index, as the package `index` names it"
    (← compile styled ["put main.adx; \\indexentry{b}{1}; \\indexentry{a}{2}", "show main.and"])
    ["* a, 2", "* b, 1", "Scanning input file main.adx....done (2 entries accepted, 0 rejected)."]
  bench.checkEq "a document that sorts its index itself keeps it, and its log is shown"
    (← sorted styled [entries, "put main.ind; ; - done", "put main.ilg; Scanning input myself"]) ["- done", "Scanning input myself"]
  bench.checkEq "an index that the document has no longer is not sorted" (← compile styled ["say nothing"]) []
  let glossaries := [
    "put main.aux; \\@newglossary{main}{glg}{gls}{glo}; \\@newglossary{signs}{nlg}{nls}{nlo}; \\@istfilename{main.ist}; \\@glsorder{letter}",
    s!"put main.ist; {indexStyle "glossaryentry" "+"}",
    "put main.glo; \\glossaryentry{a c}{1}; \\glossaryentry{ab}{2}", "put main.nlo; \\glossaryentry{sign}{3}"]
  bench.checkEq "glossaries are sorted as their package says, even with the file names of a nomenclature"
    (← compile styled (glossaries ++ ["show main.gls", "show main.nls"])) [
      "+ ab, 2", "+ a c, 1", "+ sign, 3", "Scanning input file main.glo....done (2 entries accepted, 0 rejected).",
      "Scanning input file main.nlo....done (1 entries accepted, 0 rejected)."]
  let spaced := ["put main.aux; \\@newglossary{main}{glg}{gls}{glo}; \\@istfilename{\"main\".ist}", "put main.glo; \\glossaryentry{b}{1}"]
  bench.checkEq "their style is found if its name has quotation marks, as when that of the document has a space"
    (← compile styled (spaced ++ ["show main.gls"])) ["+ b, 1", "Scanning input file main.glo....done (1 entries accepted, 0 rejected)."]
  let xindy := ["put main.aux; \\@newglossary{main}{glg}{gls}{glo}; \\@istfilename{main.xdy}", "put main.glo; (indexentry)"]
  let (result, _) ← bench.compile xindy
  bench.check "those for xindy are not, and the log says why" <|
    result.succeeded && (result.log.splitOn "\n").getLast?.any (·.startsWith "! This server has no xindy.")
  let nomenclature := ["leave nothing", "put main.nlo; \\nomenclatureentry{b}{1}; \\nomenclatureentry{a}{2}", "show main.nls"]
  bench.checkEq "a nomenclature has the style of its package" (← compile styled nomenclature)
    ["- a, 2", "- b, 1", "Scanning input file main.nlo....done (2 entries accepted, 0 rejected)."]
  IO.FS.removeFile nomencl
  bench.startOver
  bench.checkEq "without that style, the log says so" (← compile styled nomenclature) ["Index style file nomencl.ist not found."]
  let mistaken := "put main.idx; \\indexentry{a}{1}; \\indexentry{a@b@c}{2}"
  let origins := "put main.origins; main.idx\t0\t./main.tex\t1\t2; main.aux\t0\t./main.tex\t1\t5; main.idx\t18\t./main.tex\t1\t11"
  bench.checkEq "a mistake in an entry is explained with its place in the document" (← sorted styled [mistaken, origins]) [
    "* a, 1", "Scanning input file main.idx....", "   -- Extra `@' at position 4 of first argument.",
    "   -- main.tex, line 1: put main.idx"]
  bench.startOver
  bench.checkEq "without makeindex, LaTeX runs alone"
    (← sorted { styled with compiler.leanindex := bench.folder / "missing" } [entries]) []

/-- Makes mistakes that change nothing in what a program makes, and mends them. -/
private def checkMending (bench : Bench) : Checks Unit := do
  let books := "@article{knuth, title = {One}}\n@article{lamport, title = {Two}}"
  let index := ["put main.idx; \\indexentry{b}{1}; \\indexentry{a}{2}", "show main.ind"]
  let cases : List (String × String × List String × String × String × String) := [
    ("BibTeX", "I was expecting", ["cite knuth"], "thesis/refs.bib", books, books.replace "lamport" "lamport mistake"),
    ("Biber", "ERROR", [ask ["knuth"], "show main.bbl"], "thesis/refs.bib", books, books.replace "lamport" "lamport mistake"),
    ("makeindex", "Unknown specifier", index, "own.ist", indexStyle "indexentry" "*", s!"mistake 1 {indexStyle "indexentry" "*"}")]
  for (program, complaint, lines, path, text, mistaken) in cases do
    bench.startOver
    let complaints ← [text, mistaken, text].mapM fun text => do
      let (result, _) ← { bench with others := #[{ path, content := .text text }] }.compile lines
      return result.log.contains complaint
    bench.checkEq s!"what {program} complains about is gone from the log once it is mended" complaints [false, true, false]

/-- Pictures that LaTeX makes PDFs of by running itself. Beside each PDF, a file says of what it was made. -/
private def checkPictures (bench : Bench) : Checks Unit := do
  let made := ["put main-figure0.md5; made", "put main-figure0.pdf; drawn"]
  let isKept (what : String) : Checks Unit := do
    let (result, _) ← bench.compile ["show main-figure0.md5", "show main-figure0.pdf"]
    bench.checkEq s!"a picture stays {what}" result.log "show main-figure0.md5: made\n\nshow main-figure0.pdf: drawn\n\n"
  bench.startOver
  let logs := ["put main-figure0.log; fine", "put main-figure1.log; ! Wrong."]
  let (result, _) ← bench.compile (made ++ ["leave broken", "pdf x"] ++ logs)
  bench.check "the log of a picture that has no PDF comes after that of the document" (result.log.endsWith ": done\n\n! Wrong.\n")
  let (_, _) ← bench.compile ["fail"]
  isKept "if the document breaks"
  let (_, _) ← bench.compile (made ++ ["put drawing.pdf_tex; texts", "put drawing.pdf; lines", "leave broken"])
  let shown := ["show main-figure0.md5", "show main-figure0.pdf", "show drawing.pdf_tex", "show drawing.pdf"]
  let (result, _) ← bench.compile ("expect " :: shown)
  bench.checkEq "a second try without auxiliary files has all pictures" (result.log.splitOn "\n" |>.filter (!·.isEmpty))
    ("expect : found" :: (shown.zip ["made", "drawn", "texts", "lines"]).map fun (line, text) => s!"{line}: {text}")
  bench.startOver
  let (result, _) ← bench.compile (made ++ ["put drawing.pdf_tex; texts", "count-runs"])
  bench.check "pictures that were made need no other pass" (result.log.endsWith "\ncount-runs: 1\n")
  bench.startOver
  let (_, _) ← (bench.withLimits { seconds := 1 }).compile (made ++ ["loop"])
  isKept "if there is no time for the others"
  -- An engine that stays sends nothing from a pass that is stopped.
  if bench.compiler.engines.isNone then
    bench.startOver
    let (_, _) ← bench.compile (made ++ ["loop"]) (stop := some 300)
    isKept "if the compile is stopped"

/-- Packages convert a drawing again once it is newer than the PDF, and don't look at fractions of a second. -/
private def checkDates (folder : FilePath) : Checks Unit := do
  let path := folder / "dates"
  let fill (text : String) (made : Int) : IO IO.FS.SystemTime := do
    (← Compiler.InputFolder.make path).fill #[{ path := "plot.svg", content := .text text }] made
    return (← (path / "plot.svg").metadata).modified
  let first ← fill "one" 0
  checkEq "a drawing that is the same is as old as before, even in a new folder" (← fill "one" first.sec) first
  let second ← fill "two" first.sec
  check "one that has changed is newer than the PDF, even if both are from the same second" (first.sec < second.sec)

private def checkStopping (bench : Bench) : Checks Unit := do
  let (_, _) ← bench.compile ["leave nothing", "passes 2"]
  let before ← bench.passes
  let (result, took) ← bench.compile ["leave half", "pdf half", "loop"] (stop := some 300)
  bench.check s!"a compile that is stopped gives no PDF (after {took} ms)" <|
    !result.succeeded && result.pdf.isNone && took < 1500
  bench.checkEq "the auxiliary files are as they were before it" (← bench.passes) before
  let (_, _) ← bench.compile ["leave nothing"]
  let (_, _) ← bench.compile ["passes 3", "stall 3"] (stop := some 1500)
  bench.checkEq "or before the pass that did not end" (← bench.passes) "2"
  let database : Compiler.Source := { path := "thesis/refs.bib", content := .text "@article{knuth, title = {books}}\n@endless{endless}" }
  let citing := { bench with others := #[database] }
  let (_, _) ← citing.compile ["cite endless"] (stop := some 500)
  let (result, _) ← citing.compile ["cite knuth"]
  bench.check "a bibliography that was stopped is made again" (result.log.contains "cite knuth: knuth in books")

private def checkConfinement (bench : Bench) : Checks Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  listener.listen 8
  let port := (← listener.getSockName).port
  let folder := bench.folder
  let upload := folder / "compile" / "input" / "figures" / "drawn" / "plot.png"
  System.setEnvVar "TYPEPROOF_SECRET" "in the environment of the server"
  -- Bubblewrap names the starting folder, and shows the folders on the way to what it lets through.
  let isMac := System.Platform.isOSX
  checkLines bench [
    ("environment", if isMac then "#[]" else "#[PWD]"),
    (s!"read {upload}", "6 characters"),
    ("trees", "#[texmf, more]"),
    (s!"read {folder / "texmf" / "article.cls"}", "5 characters"),
    (s!"read {folder / "more" / "font.pfb"}", "4 characters"),
    (s!"read {folder / "latex.fmt"}", "6 characters"),
    (s!"read {folder / "secret"}", "refused"),
    ("read /etc/passwd", "refused"),
    (s!"list {folder}", if isMac then "refused" else "#[compile, latex.fmt, more, texmf]"),
    ("list /etc", "refused"),
    (s!"write {folder / "compile" / "input" / "thesis" / "main.tex"}", "refused"),
    (s!"write {upload}", "refused"),
    (s!"write-through {upload}", "refused"),
    (s!"write {folder / "texmf" / "article.cls"}", "refused"),
    (s!"write {folder / "more" / "font.pfb"}", "refused"),
    (s!"write {folder / "latex.fmt"}", "refused"),
    (s!"write {folder / "secret"}", "refused"),
    ("write /tmp/typeproof-escape", "refused"),
    (s!"replace-folder {folder / "outside"}", "refused"),
    ("run /bin/sh", "refused"),
    ("run /usr/bin/env", "refused"),
    (s!"connect {port}", "refused")]
  checkEq "the files that were tried are as they were"
    (← [folder / "upload", folder / "secret", folder / "latex.fmt", folder / "texmf" / "article.cls"].mapM
      fun path => (IO.FS.readFile path : IO String)) ["upload", "secret", "format", "class"]
  check "nothing was written outside" (!(← FilePath.pathExists "/tmp/typeproof-escape"))
  let (_, _) ← bench.compile [s!"lead-away {folder / "outside"}"]
  let (_, _) ← bench.compile ["say hello"]
  checkEq "the server does not follow a link that a program left behind"
    ((← (folder / "outside").readDir).map (·.fileName)) #["private"]
  let package := folder / "texmf" / "article.cls"
  let (result, _) ← bench.compile [s!"disguise {package}", "\\begin{filecontents}{a", s!"1 {package}}"]
  let (_, _) ← bench.compile ["say hello"]
  check "nor does it take a name with a line end for two" (result.log.contains "disguised" && (← package.pathExists))
  let (result, _) ← bench.compile [s!"link {folder / "secret"}"]
  check "a PDF that is a link to another file is not shown" <|
    result.pdf.isNone && result.log.endsWith "linked\n"

private def checkLimits (bench : Bench) : Checks Unit := do
  let megabyte := 1024 * 1024
  checkStopped "a program that never ends" (bench.withLimits { seconds := 2 }) "loop"
    "Stopped after 2 seconds."
  checkStopped "a program that prints without end"
    (bench.withLimits { output := 100 * 1024 }) "print" "Stopped because it printed more than 100 KB."
  checkStopped "a program that writes files without end"
    (bench.withLimits { files := 20 * megabyte }) "grow-files"
    "Stopped because it wrote more than 20 MB."
  checkStopped "a program that makes empty folders without end"
    (bench.withLimits { files := 20 * megabyte }) "grow-folders"
    "Stopped because it wrote more than 20 MB."
  checkStopped "a program that takes memory without end"
    (bench.withLimits { memory := 300 * megabyte }) "grow-memory"
    "Stopped because it used more than 300 MB of memory."
  checkStopped "a program that writes one endless file"
    (bench.withLimits { files := 20 * megabyte }) "grow-file" "Stopped because it wrote more than 20 MB."
  let hidden ← ((bench.withLimits { seconds := 2 }).compile ["hide shelf", "loop"]).toBaseIO
  check "a program that hides what it writes is stopped" <|
    !hidden matches .ok ({ succeeded := true, .. }, _)
  let running ← IO.Process.output { cmd := "/bin/ps", args := #["-A", "-o", "args="] }
  check "no program is left running" (!running.stdout.contains bench.folder.toString)
  let (result, _) ← bench.compile ["say hello", "pdf again"]
  check "the next compile works again" (result.succeeded && result.pdf.isSome)

private def checkLeantex (bench : Bench) : Checks Unit := do
  let (result, _) ← (← bench.withLeantex).compile ["\\hrule height 5pt width 20pt \\penalty-10000 \\end"]
  check "leantex makes a PDF in the sandbox" (result.succeeded && result.pdf.isSome)
  IO.println s!"       leantex said: {result.log.trimAscii.copy.takeEnd 200}"

/-- XeTeX finds a font by the name that the font itself has, so any font that somebody uploads could be the one that is missing. -/
private def checkFonts (bench : Bench) : Checks Unit := do
  let bench ← bench.withLeantex (format := "xetex")
  let matters (font path : String) : IO Bool := do
    let (result, _) ← bench.compile [font, "\\hrule height 5pt width 20pt \\penalty-10000 \\end"]
    return Compiler.isRead result.sought path
  let cases : List (String × String × Bool) := [
    ("\\font\\x=\"Copperplate\"", "fonts/New.OTF", true), ("\\font\\x=\"Copperplate\"", "fonts/New.png", false),
    ("\\font\\x=\"[copperplate.otf]\"", "thesis/Copperplate.otf", true), ("\\font\\x=\"[copperplate.otf]\"", "New.otf", false),
    ("", "New.otf", false)]
  for (font, path, expected) in cases do
    bench.checkEq s!"{path} {if expected then "matters" else "does not matter"} to a document with {repr font}" (← matters font path) expected

/-- Compiles with a stand-in for `leantex` that tries what the root file says. -/
def compiling : Checks Unit := Bench.using fun bench => do
  let engines ← Engines.new (budget := 1024 * 1024 * 1024)
  for (way, engines) in [("", none), ("with an engine that stays, ", some engines)] do
    let bench := { bench with way, compiler.engines := engines }
    bench.startOver
    checkCompiling bench
    checkEngines bench
    checkHiding bench
    checkSettings bench
    checkBibliography bench
    checkBiber bench
    checkIndexes bench
    checkMending bench
    checkPictures bench
    checkFonts bench
    checkStopping bench
  engines.dismissIn bench.folder
  checkDates bench.folder
  checkConfinement bench
  checkLimits bench
  checkLeantex bench

end Tests.Server
