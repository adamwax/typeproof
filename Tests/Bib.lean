import Tests.TexLive

/-!
`leanbib` against TeX Live's `bibtex`. Both get the same files, and have to say the same, end with the same code, and write
the same reference list and log. Without TeX Live, only the search for files is tested.
-/

open Tests
open System (FilePath)

/-- The files of a job by name. Its main auxiliary file is `job.aux`. -/
abbrev Files := List (String × String)

/-- An auxiliary file that asks for some keys, a style, and databases. -/
def auxiliary (keys : List String) (style databases : String) : String :=
  String.join (keys.map (s!"\\citation\{{·}}\n")) ++ s!"\\bibstyle\{{style}}\n\\bibdata\{{databases}}\n"

/-- What a program leaves. Its bytes are taken for characters, because styles can cut a character in two. -/
structure Result where
  exitCode : UInt32
  terminal : String
  /-- What goes to the standard error output. `leanbib` writes only there if something is wrong with it. -/
  complaints : String
  log : String
  referenceList : String

/-- The first difference between what `leanbib` and `bibtex` leave. The line with the version of a program does not count. -/
def difference? (ours theirs : Result) : Option String := Id.run do
  unless ours.complaints.isEmpty do return ours.complaints
  if ours.exitCode != theirs.exitCode then return s!"exit code {ours.exitCode}, not {theirs.exitCode}"
  for (what, part) in [("terminal", Result.terminal), ("log", Result.log), ("reference list", Result.referenceList)] do
    let lines (result : Result) : Array String := ((part result).splitOn "\n").toArray
    let (ours, theirs) := (lines ours, lines theirs)
    for number in [0:max ours.size theirs.size] do
      let (our, their) := (ours[number]?.getD "nothing", theirs[number]?.getD "nothing")
      unless our == their || [our, their].all (·.startsWith "This is BibTeX, Version") do
        return s!"{what}, line {number + 1}: {our} should be {their}"
  return none

def writeFiles (folder : FilePath) (files : Files) : IO Unit := do
  for (name, content) in files do
    let path := folder / name
    IO.FS.createDirAll (path.parent.getD folder)
    IO.FS.writeFile path content

/-- Runs a program that leaves a log and a reference list in a folder. -/
def runIn (folder : FilePath) (command : String) (arguments : Array String) : IO Result := do
  let characters (bytes : ByteArray) : String := .ofList (bytes.toList.map fun byte => .ofNat byte.toNat)
  let read (extension : String) : IO String := do
    let path := folder / s!"job.{extension}"
    if ← path.pathExists then return characters (← IO.FS.readBinFile path) else return ""
  let child ← IO.Process.spawn {
    cmd := command, args := arguments, cwd := folder, stdin := .null, stdout := .piped, stderr := .piped }
  let terminal ← IO.asTask child.stdout.readBinToEnd
  let complaints ← child.stderr.readBinToEnd
  return {
    exitCode := ← child.wait, terminal := characters (← IO.ofExcept terminal.get)
    complaints := characters complaints
    log := ← read "blg", referenceList := ← read "bbl" }

/-- Runs `leanbib` in a folder that has the folders `input` and `output`. -/
def runLeanbib (folder : FilePath) (trees : List FilePath) (job : String := "job") (options : List String := []) : IO Result := do
  let program := (← IO.appPath).withFileName "leanbib"
  runIn (folder / "output") program.toString <|
    #["--input", (folder / "input").toString, "--output", (folder / "output").toString]
      ++ (trees.flatMap fun tree => ["--texmf", tree.toString]) ++ options ++ #[job]

/-- Checks that both programs do the same with some files. -/
def checkSame (texLive : FilePath) (name : String) (files : Files) : TestM Unit := IO.FS.withTempDir fun folder => do
  let (written, given) := files.partition (·.1.endsWith ".aux")
  writeFiles (folder / "bibtex") files
  writeFiles (folder / "output") written
  writeFiles (folder / "input") given
  let theirs ← runIn (folder / "bibtex") "bibtex" #["job"]
  let ours ← runLeanbib folder [texLive]
  let difference? := difference? ours theirs
  check name difference?.isNone (difference?.getD "")

/-! ## Mistakes -/

/-- One mistake for each kind of message about a database, among entries that are fine. -/
def database : String := r#"
@string{s = "a" # nowhere # s}
@string(publisher = {Some } # "Press" # 1)
@string{= 1}
@string{s' = 1}
@string{s 1}
@string{s = 1)
@string s
@preamble{"\newcommand{\x}{" # publisher # "}"}
@preamble("unfinished" }
@
@'
@book'
@book k
@comment{anything, "goes}
@book{a, author = "Knuth, Donald E. and others", title = {The {TeX}book:   A Guide}, publisher = publisher, year = 1984,
  year = 1986, unused = "x" # nowhere}
@BOOK{A, title = 1}
@nonsense{b, title = "No such type"}
@book{c title = 1}
@book{d, = 1}
@book{e, title' = 1}
@book{f, title 1}
@book{g, title = }
@book{h, title = a'}
@book{i, title = "a" "b"}
@book{j, title = "a}"}
@book(k), title = "In parentheses", year = 2000)
@incollection{l, crossref = "m", title = "A child"}
@incollection{m, crossref = "a", title = "A parent"}
@incollection{n, crossref = "nowhere"}
@incollection{o, crossref = "K", title = "Another child"}
@incollection{p, crossref = "k", title = "A third"}
@book{q, title = "unfinished
"#

/-- The same for the auxiliary files, of which there are three. -/
def requests : Files := [
  ("refs.bib", database),
  ("other.aux", "\\citation{l}\n\\@input{chapters/third.aux}\n"),
  ("chapters/third.aux", "\\citation{o,p}\n\\@input{job.aux}\n"),
  ("job.aux", r"\relax
\citation{a,b}
\citation{A}
\citation{missing}
\citation{*}
\citation{*}
\citation{c d}
\citation{c}d
\citation{c
\@input{other.tex}
\@input{missing.aux}
\@input{other.aux}
\@input{other.aux}
\bibdata{refs,refs,missing}
\bibdata{refs}
\bibstyle{missing}
\bibstyle{plain}
")]

/-- The same for the commands of a style. After a mistake, BibTeX goes on after the next blank line. -/
def commands : String := "\n\n".intercalate [
  "ENTRY { title } { i } { s }", "ENTRY { title } { } { }", "INTEGERS { n i }", "STRINGS { t s }", "FUNCTION { n } { }",
  "FUNCTION { t } { }", "FUNCTION { title } { }", "FUNCTION { skip$ } { }", "FUNCTION { book } { }", "FUNCTION { book } { }",
  "FUNCTION a", "FUNCTION { a } b", "FUNCTION { a' } { }", "FUNCTION { ' } { }", "FUNCTION { b } { b }", "FUNCTION { c } { z }",
  "FUNCTION { d } { #x #-2 }", "FUNCTION { e } { #1x }", "FUNCTION { f } { \"x\n}", "FUNCTION { g } { \"x\"y }",
  "FUNCTION { h } { 'a 'n { { #1 } } \"\" }", "FUNCTION { left } { #1 title 'skip$ \"a\" }", "MACRO { m } { \"M\" }",
  "MACRO { m } { \"N\" }", "MACRO { o } { N }", "MACRO { p } { \"N }", "MACRO { q } { \"N\" \"N\" }", "MACRO { o' }", "READ",
  "READ", "MACRO { r } { \"N\" }", "EXECUTE { a }", "EXECUTE { title }", "EXECUTE { left }", "ITERATE { left }", "SORT",
  "REVERSE { left }", "FUNCTION { unfinished } {"]

/-- Commands that come too early. -/
def earlyCommands : String := "\n\n".intercalate [
  "nonsense", "{ nonsense }", "SORT", "REVERSE { a }", "ITERATE { a }", "EXECUTE { a }", "READ", "MACRO { a } { \"A\" }",
  "ENTRY a", "FUNCTION { a"]

/-- A style that puts each of the literals before each of the functions, once with an entry and once without. -/
def callsWithLiterals : String :=
  let literals := ["#1", "#-3", "\"a B\"", "\"\"", "'skip$", "'n", "'t", "'s", "'title", "author", "title", "i", "s"]
  let ofOne := literals.map ([·])
  let ofTwo := literals.flatMap fun first => literals.map ([first, ·])
  let ofThree := ["\"Ada B. and\"", "#1", "title"].flatMap fun first => ofTwo.map (first :: ·)
  let small := ["add.period$", "call.type$", "chr.to.int$", "cite$", "duplicate$", "empty$", "int.to.chr$", "int.to.str$",
    "missing$", "newline$", "num.names$", "pop$", "preamble$", "purify$", "quote$", "skip$", "stack$", "text.length$", "top$",
    "type$", "warning$", "width$", "write$", "entry.max$", "global.max$", "crossref", "sort.key$"]
  let large := ["=", ">", "<", "+", "-", "*", ":=", "change.case$", "swap$", "text.prefix$", "while$"]
  let calls := small.flatMap (fun function => ([] :: ofOne).map (· ++ [function]))
    ++ large.flatMap (fun function => (ofOne ++ ofTwo).map (· ++ [function]))
    ++ ["format.name$", "if$", "substring$"].flatMap fun function => (ofTwo ++ ofThree).map (· ++ [function])
  let body := "\n".intercalate (calls.map fun call => s!"{" ".intercalate call} stack$")
  s!"ENTRY \{ author title } \{ i } \{ s } INTEGERS \{ n } STRINGS \{ t }\nFUNCTION \{ book } \{ }\nREAD\n\
    FUNCTION \{ all } \{ {body} }\nITERATE \{ all }\nEXECUTE \{ all }\n"

/-- A style that writes what each of the functions makes of each of the texts. -/
def callsWithTexts : String :=
  let texts := ["", " ", "a", "A: b C: D", "a {B} C: {\\'E} {\\oe X} \\OE", "{\\AE ab} c-D~e", "{un", "clo}sed", "a.", "b?}}",
    "{\\relax Of} The", "and", "Ada and", "Ada, B., C, D", "von Ada,", "de la Fontaine, Jr., Jean and others", "Per Brinch Hansen",
    "{Barnes and Noble}", "Jean-Paul d'Or", "{\\'O}ye {von} {\\v c}", "Ada~B.-C. de D", "a and b and and c", "a} and b} c and {d"]
  let functions := ["\"t\" change.case$", "\"u\" change.case$", "\"L\" change.case$", "\"x\" change.case$", "purify$", "add.period$",
    "width$ int.to.str$", "text.length$ int.to.str$", "#3 text.prefix$", "#2 #3 substring$", "#-2 #3 substring$",
    "num.names$ int.to.str$"]
  let patterns := ["{ff~}{vv~}{ll}{, jj}", "{f.~}{v.}{l{-}}{ j}", "{f{x}.}", "{l}|{{ll}}", "{x}", "{ff", "ff}", "{ff ll}"]
  let functions := functions ++ patterns.flatMap fun pattern =>
    ["#0", "#1", "#2", "#3"].map fun number => s!"{number} \"{pattern}\" format.name$"
  let calls := texts.flatMap fun text => functions.map fun function => s!"\"{text}\" {function} write$ newline$"
  s!"ENTRY \{ } \{ } \{ }\nREAD\nFUNCTION \{ all } \{ {"\n".intercalate calls} }\nEXECUTE \{ all }\n"

/-- The smallest number is not compared, because what BibTeX writes for it depends on the compiler that it went through. -/
def testSmallestNumber : TestM Unit := IO.FS.withTempDir fun folder => do
  let style := "ENTRY { a } { } { }\nREAD\nFUNCTION { f } { #-2147483648 int.to.str$ write$ newline$ }\nEXECUTE { f }\n"
  writeFiles folder [("output/job.aux", auxiliary ["*"] "s" "d"), ("input/s.bst", style), ("input/d.bib", "")]
  let { referenceList, .. } ← runLeanbib folder []
  check "the smallest number is written with all of its digits" (referenceList == "-2147483648\n") referenceList

def testMistakes (texLive : FilePath) : TestM Unit := do
  let sound := "@book{a, author = {Ada B.}}\n@book{b, title = {One}, crossref = {a}}\n"
  let job (style : String) : Files := [("job.aux", auxiliary ["*"] "s" "d"), ("s.bst", style), ("d.bib", sound)]
  for style in ["plain", "alpha"] do
    for keys in [["*"], ["l", "o", "p", "n"], ["b", "*", "a"], ["P", "missing", "*", "l", "k"]] do
      checkSame texLive s!"mistakes in a database, {style} for {keys}" [("job.aux", auxiliary keys style "d"), ("d.bib", database)]
  checkSame texLive "a reference to an entry that is cited and missing"
    [("job.aux", auxiliary ["*", "a", "b"] "plain" "d"), ("d.bib", "@misc{c, crossref = {b}}")]
  checkSame texLive "mistakes in auxiliary files" requests
  for (name, content) in [("nothing", ""), ("no keys", "\\citation{}\n\\bibdata{}\n"), ("no style", "\\citation{a}\n\\bibdata{d}")] do
    checkSame texLive s!"an auxiliary file with {name}" [("job.aux", content), ("d.bib", sound)]
  checkSame texLive "mistakes in a style" (job commands)
  checkSame texLive "commands that come too early" (job earlyCommands)
  checkSame texLive "every function on every kind of literal" (job callsWithLiterals)
  checkSame texLive "functions for texts and names" (job callsWithTexts)

/-- Puts characters that mean something to BibTeX into random places of a database that comes with TeX. -/
def testDamage (texLive : FilePath) : TestM Unit := do
  let sound := (← IO.FS.readFile (texLive / "texmf-dist/bibtex/bib/base/xampl.bib")).toUTF8
  let special := "{}\"#(),=@'%\\ \n".toUTF8
  for seed in [0:60] do
    let picks := noise seed 24
    let mut damaged := sound
    for i in [0:1 + seed % 8] do
      let position := (65536 * picks[3 * i]!.toNat + 256 * picks[3 * i + 1]!.toNat + seed) % sound.size
      damaged := damaged.set! position special[picks[3 * i + 2]!.toNat % special.size]!
    checkSame texLive s!"a database with damage {seed}"
      [("job.aux", auxiliary ["*"] "plain" "d"), ("d.bib", String.fromUTF8! damaged)]

/-! ## Capacities -/

/-- More of something than there is room for at the start. BibTeX makes more room and says so in the log, or gives up. -/
def testCapacities (texLive : FilePath) : TestM Unit := do
  let words (count : Nat) (word : Nat → String) : String := " ".intercalate ((List.range count).map word)
  let entry (number : Nat) (text : String) : String :=
    s!"@book\{k{number}, author = \{Ada B{number}}, title = \{{text}}, publisher = \{P}, year = 1990}\n"
  let plain (database : String) : Files := [("job.aux", auxiliary ["*"] "plain" "d"), ("d.bib", database)]
  let styled (style : String) : Files := [("job.aux", auxiliary ["k1"] "s" "d"), ("d.bib", entry 1 "T"), ("s.bst", style)]
  let doubled (times : Nat) : String := "\"0123456789\" " ++ words times fun _ => "duplicate$ *"
  let jobs : List (String × Files) := [
    ("a long line", plain (entry 1 (words 15000 fun _ => "ab"))),
    ("a long value", plain (entry 1 ("\n".intercalate (.replicate 4000 "a few words")))),
    ("a long word", plain (entry 1 ("".pushn 'x' 30000))),
    ("many entries", plain (words 1600 (entry · "T"))),
    ("too many entries", plain (words 40000 fun number =>
      s!"@misc\{k{number}, author = \{A{number}}, title = \{T{number}}, note = \{N{number}}}\n")),
    ("many databases",
      ("job.aux", auxiliary ["*"] "plain" (",".intercalate ((List.range 45).map (s!"d{·}"))))
        :: (List.range 45).map fun number => (s!"d{number}.bib", s!"@preamble\{\"a\"}\n{entry number "T"}")),
    ("many fields", styled s!"ENTRY \{ {words 6000 (s!"f{·}")} } \{ } \{ }\nREAD\n"),
    ("many functions", styled s!"ENTRY \{ } \{ } \{ }\nFUNCTION \{ f } \{ {words 7000 fun _ => "skip$"} }\n"),
    ("many string variables", styled s!"ENTRY \{ a } \{ } \{ }\nSTRINGS \{ {words 25 (s!"s{·}")} }\nREAD\n"),
    ("many literals", styled s!"ENTRY \{ a } \{ } \{ }\nREAD\nFUNCTION \{ f } \{ {words 120 (s!"#{·}")} stack$ }\nEXECUTE \{ f }\n"),
    ("long strings", styled s!"ENTRY \{ a } \{ } \{ s }\nSTRINGS \{ t }\nREAD\nFUNCTION \{ f } \{ {doubled 11} \
      duplicate$ 't := duplicate$ 's := \"u\" change.case$ purify$ add.period$ write$ newline$ s write$ newline$ \
      {doubled 15} 't := t text.length$ int.to.str$ write$ newline$ }\nITERATE \{ f }\n"),
    ("too many strings", styled "ENTRY { a } { } { }\nREAD\nFUNCTION { f } { { #1 } { \"a\" quote$ * } while$ }\nEXECUTE { f }\n"),
    ("auxiliary files that are nested too deeply", ("job.aux", "\\@input{0.aux}\n")
      :: (List.range 20).map fun number => (s!"{number}.aux", s!"\\@input\{{number + 1}.aux}\n"))]
  for (name, files) in jobs do checkSame texLive name files

/-! ## All styles -/

def testStyles (texLive : FilePath) : TestM Unit := do
  let styles ← filesWith (texLive / "texmf-dist/bibtex/bst") ["bst"]
  for style in styles do
    let style := style.fileStem.getD ""
    /- It asks for functions that only the Japanese pBibTeX has. Without them, neither program ever ends. -/
    if style == "ua-jecon" then continue
    checkSame texLive s!"the style {style}" [("job.aux", auxiliary ["*"] style "xampl")]
  IO.println s!"{styles.size} styles in TeX Live"

/-! ## The search for files -/

/-- Each database says in its preamble where it is, and the style writes only that. -/
def testSearch : TestM Unit := IO.FS.withTempDir fun folder => do
  let style := "ENTRY { a } { } { }\nREAD\nFUNCTION { f } { preamble$ write$ newline$ }\nEXECUTE { f }\n"
  let places := ["output/a.bib", "input/thesis/a.bib", "input/thesis/b.bib", "input/b.bib", "input/c.bib", "input/Large.bib",
    "input/parts/d.bib", "tree/bibtex/bib/x/c.bib", "tree/bibtex/bib/x/large.bib", "tree/bibtex/bib/x/e.bib", "outside.bib"]
  writeFiles folder (("tree/bibtex/bst/x/s.bst", style) :: places.map fun place => (place, s!"@preamble\{\"{place}\"}"))
  for (database, expected) in [("a", "output/a.bib"), ("b", "input/thesis/b.bib"), ("c.bib", "input/c.bib"),
      ("large", "input/Large.bib"), ("parts/d", "input/parts/d.bib"), ("../b", "input/b.bib"), ("e", "tree/bibtex/bib/x/e.bib"),
      ("../outside", ""), ("../../outside", ""), (s!"{folder}/outside", ""), ("missing", "")] do
    writeFiles folder [("output/job.aux", auxiliary ["*"] "s" database)]
    let { exitCode, referenceList, .. } ← runLeanbib folder [folder / "tree"] "thesis/job"
    check s!"the database {database.replace folder.toString "/…"}"
      (referenceList.trimAscii == expected && exitCode == if expected.isEmpty then 2 else 0) s!"{referenceList} {exitCode}"
  writeFiles folder [("output/parts/one.aux", auxiliary ["*"] "s" "b,d")]
  let { exitCode, terminal, .. } ← runLeanbib folder [folder / "tree"] "thesis/job" ["--aux", "parts/one"]
  let list ← IO.FS.readFile (folder / "output" / "parts" / "one.bbl")
  check "an auxiliary file of its own for a chapter, whose databases are beside the root file"
    (exitCode == 2 && list == "input/thesis/b.bib\n" && terminal.contains "The top-level auxiliary file: parts/one.aux\n")
    s!"{list} {terminal}"
  let { exitCode, terminal, .. } ← runLeanbib folder [] "missing"
  check "a job without an auxiliary file" (exitCode == 1 && terminal == "I couldn't open file name `missing.aux'\n") terminal

def main : IO UInt32 := runTests do
  testSearch
  testSmallestNumber
  match ← (texLive : IO FilePath).toBaseIO with
  | .error _ => IO.println "TeX Live is not installed, so there is no program to compare with."
  | .ok tree =>
    let texLive := tree.parent.getD tree
    testStyles texLive
    testMistakes texLive
    testDamage texLive
    testCapacities texLive
