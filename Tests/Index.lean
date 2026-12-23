import Tests.TexLive

/-!
`leanindex` against TeX Live's `makeindex`. Both get the same files and arguments, and have to write the same index, say the
same, end with the same code, and leave the same files. Only how they sort is their own business: how often they compare, and
which of two entries they keep if both say the same. `leantex` and `pdflatex` have to agree, too, for a document that makes its
indexes itself. Without TeX Live, only the search for files and the order on a page are tested.
-/

open Tests
open System (FilePath)

/-- Files by name. -/
abbrev Files := List (String × String)

/-- What a program leaves. Its bytes are taken for characters, because a style can cut a character in two. -/
structure Result where
  exitCode : UInt32
  output : String
  terminal : String
  files : Files

/-- A line of a message without what depends on the way of sorting: how often two entries were compared, and which one a warning
is about if others say the same. -/
def comparable (line : String) : String :=
  if line.startsWith "Sorting entries" then .ofList (line.toList.filter fun c => !c.isDigit && c != '.')
  else match line.splitOn ", line = " with
    | [input, output, rest] => s!"{input}{output.dropWhile Char.isDigit}, line = {rest}"
    | _ => line

/-- The first difference between two results. The line with the version of a program does not count. -/
def difference? (ours theirs : Result) : Option String := Id.run do
  if ours.exitCode != theirs.exitCode then return s!"exit code {ours.exitCode}, not {theirs.exitCode}"
  let names (result : Result) := result.files.map (·.1)
  if names ours != names theirs then return s!"it leaves {names ours}, not {names theirs}"
  let parts (result : Result) := ("output", result.output) :: ("terminal", result.terminal) :: result.files
  let lines (text : String) := ((text.splitOn "\n").map comparable).toArray
  for ((name, ours), (_, theirs)) in (parts ours).zip (parts theirs) do
    let (ours, theirs) := (lines ours, lines theirs)
    for number in [0:max ours.size theirs.size] do
      let (our, their) := (ours[number]?.getD "nothing", theirs[number]?.getD "nothing")
      unless our == their || [our, their].all (·.startsWith "This is makeindex, version") do
        return s!"{name}, line {number + 1}: {our} should be {their}"
  return none

def writeFiles (folder : FilePath) (files : Files) : IO Unit := do
  IO.FS.createDirAll folder
  for (name, content) in files do
    let path := folder / name
    IO.FS.createDirAll (path.parent.getD folder)
    IO.FS.writeFile path content

/-- Runs a program in a folder. The locale has only the letters of ASCII. With another one, makeindex on a Mac takes each byte of an
accented letter for a letter of its own. -/
def runIn (folder : FilePath) (command : String) (arguments : List String) (input : String := "") : IO Result := do
  let characters (bytes : ByteArray) : String := .ofList (bytes.toList.map fun byte => .ofNat byte.toNat)
  let child ← IO.Process.spawn {
    cmd := command, args := arguments.toArray, cwd := folder, env := #[("LC_ALL", "C")]
    stdin := .piped, stdout := .piped, stderr := .piped }
  let child ← do
    let (stdin, child) ← child.takeStdin
    discard (do stdin.putStr input; stdin.flush : IO Unit).toBaseIO
    pure child
  let output ← child.stdout.readBinToEnd
  let terminal ← child.stderr.readBinToEnd
  let paths ← (← folder.walkDir).filterM fun path => return !(← path.isDir)
  let files ← (paths.qsort (·.toString < ·.toString)).mapM fun path =>
    return ((path.toString.drop (folder.toString.length + 1)).toString, characters (← IO.FS.readBinFile path))
  return { exitCode := ← child.wait, output := characters output, terminal := characters terminal, files := files.toList }

/-- Runs `leanindex` in a folder that has the folders `input` and `output`. -/
def runLeanindex (folder : FilePath) (trees : List FilePath) (arguments : List String) (input : String := "") : IO Result := do
  let program := (← IO.appPath).withFileName "leanindex"
  runIn (folder / "output") program.toString (input := input) <|
    ["--input", (folder / "input").toString, "--output", (folder / "output").toString]
      ++ (trees.flatMap fun tree => ["--texmf", tree.toString]) ++ arguments

/-! ## Raw indexes -/

/-- Something to do for both programs. -/
structure Job where
  name : String
  files : Files
  arguments : List String := ["job"]
  input : String := ""
  /-- Whether a style comes from TeX Live. -/
  needsTree : Bool := false

/-- What `leanindex` does differently. It finds styles in the input folder, and what LaTeX has written in the output folder. -/
def Job.difference? (texLive : FilePath) (job : Job) : IO (Option String) := IO.FS.withTempDir fun folder => do
  let (given, written) := job.files.partition fun (name, _) => name.endsWith ".ist" || name.endsWith ".mst"
  writeFiles (folder / "makeindex") job.files
  writeFiles (folder / "input") given
  writeFiles (folder / "output") written
  let theirs ← runIn (folder / "makeindex") "makeindex" job.arguments job.input
  let ours ← runLeanindex folder (if job.needsTree then [texLive] else []) job.arguments job.input
  let left := theirs.files.filter fun (name, _) => !given.any (·.1 == name)
  return _root_.difference? ours { theirs with files := left }

/-- Checks that both programs do the same for some jobs. -/
def checkJobs (texLive : FilePath) (jobs : List Job) : TestM Unit := do
  let tasks ← jobs.mapM fun job => IO.asTask (job.difference? texLive)
  for (job, task) in jobs.zip tasks do
    let difference? ← IO.ofExcept task.get
    check job.name difference?.isNone (difference?.getD "")

def entry (key page : String) : String := s!"\\indexentry\{{key}}\{{page}}\n"

/-- Keys of all kinds. The last ones ask for ranges of pages. `10` and `010` are so far apart that they have no page in common:
they count as the same number, and either of them could stay. -/
def keys : List String := [
  "alpha", "Alpha", "ALPHA", "alpha beta", "alpha  beta", " alpha", "alpha ", "alphabet", "alpha!one", "alpha!one!two",
  "alpha!two@\\textbf{two}", "alpha!two@\\textbf{two}!three", "alpha@\\emph{alpha}", "alpha@Alpha", "beta|textbf",
  "beta|see{alpha}", "gamma!delta", "zeta@$\\zeta$", "\"!", "\"@x", "a\"\"b", "a\"|b", "\\\"o", "\\\"\"o", "\"\\", "M\"uller",
  "Muller", "Mueller", "Stra\"se", "Strasse", "1", "2", "10", "1a", "010", "4294967295", "4294967294", "4294967293",
  "2147483648", "$x$", "_", "-", "~", "Émile", "été", "ไทย", "เกม", "กลาง", "{braces}", "\\LaTeX", "é!è!ê",
  "alpha|(", "alpha|)", "alpha!one|(textbf", "alpha!one|)textbf", "gamma!delta|)", "gamma!delta|(", "gamma!delta|emph"]

/-- Page numbers of all kinds. No two start with the same letter, because some styles have another compositor. Then only that letter
counts, and either of the two could stay. From 26 on, makeindex puts Arabic numbers among the small letters, so there are none. -/
def pages : List String := ["1", "2", "3", "5", "ii", "iv", "B", "b", "III", "1-2", "1-3", "A-1", "ii-4", "12", "20", "C", "c", "4"]

/-- Every key with several pages. The mistakes of ranges are among them. -/
def everything (keys : List String := keys) : String := Id.run do
  let mut lines := ""
  for key in keys, i in [0:keys.length] do
    for j in [0:4] do lines := lines ++ entry key (pages[(3 * i + 5 * j) % pages.length]!)
  let ranges := [("range|(", ["1", "2", "2-1"]), ("range|)", ["5"]), ("bold|(textbf", ["7"]), ("bold|)textbf", ["8", "9"]),
    ("kinds|(", ["i"]), ("kinds|)", ["3"]), ("chapters|(", ["1-2"]), ("chapters|)", ["2-3"]), ("inside|(", ["1"]),
    ("inside|textbf", ["2"]), ("inside|)emph", ["3"]), ("same", ["4"]), ("same|textbf", ["4"]), ("row", ["1", "2", "3", "5", "6"])]
  for (key, pages) in ranges do
    for page in pages do lines := lines ++ entry key page
  return lines

/-- Some of the choices, which look random but are the same for the same seed. -/
def picks (seed count : Nat) (choices : List String) : String :=
  String.join ((noise seed count).toList.map fun byte => choices[byte.toNat % choices.length]!)

/-- Entries that are made of pieces with a meaning. None is a single blank, because with `-l` makeindex then reads on in memory
after the key, and its order is not the same every time. -/
def scrambled (seed : Nat) : String :=
  let pieces := ["a", "b", "c", "a", "b", "!", "@", "|", "\"", "\\", "{", "}", "|(", "|)", " c", "1", "é", "\t", "|textbf", "!a", "@b"]
  let numbers := ["1", "2", "3", "7", "i", "v", "x", "A", "b", "-", "-", " ", ""]
  String.join <| (List.range 40).map fun i =>
    entry (picks (100 * seed + 2 * i) (1 + i % 6) pieces) (picks (100 * seed + 2 * i + 1) (1 + i % 3) numbers)

/-- Many pages for few keys, with commands and ranges. If a range starts or ends between two other entries for the same key and
page, then what makeindex writes depends on the rest of the index, so there are none after it. -/
def crowded (seed : Nat) : String := Id.run do
  let keys := ["a", "a", "a!b", "c"]
  let commands := ["", "", "", "", "|(", "|)", "|x", "|(x", "|)x", "|)y"]
  let pages := ["1", "2", "3", "4", "5", "6", "7", "8", "9", "i", "ii", "iii", "1-1", "1-2", "1-3", "2-1", "A", "B"]
  let isRange (command : String) := command.startsWith "|(" || command.startsWith "|)"
  let mut entries := #[]
  for i in [0:60] do
    let pick (part : Nat) (choices : List String) := picks (300 * seed + 3 * i + part) 1 choices
    let (key, command, page) := (pick 0 keys, pick 1 commands, pick 2 pages)
    let before := (entries.toList.filter fun (otherKey, _, otherPage) => otherKey == key && otherPage == page).map (·.2.1)
    if isRange command || !(before.dropWhile isRange).any isRange then entries := entries.push (key, command, page)
  return String.join (entries.toList.map fun (key, command, page) => entry (key ++ command) page)

/-! ## Options and styles -/

/-- Every combination of the options that make another index. The option for German needs another character to quote. With `-l`,
makeindex reads on after the end of a key that ends in a blank, so there is none. With `-g`, too, it has no order for keys that
are the same without their blanks. -/
def testOptions (texLive : FilePath) : TestM Unit := do
  let combinations := ["-c", "-g", "-l", "-r", "-L", "-T"].foldr (init := [[]]) fun option others =>
    others ++ others.map (option :: ·)
  checkJobs texLive <| combinations.flatMap fun options =>
    let isClear (key : String) := !(options.contains "-l" && (key.endsWith " " || options.contains "-g" && key.startsWith " "))
    let rawIndex := everything (keys.filter isClear)
    [{ name := s!"options {options}", files := [("job.idx", rawIndex), ("s.ist", "quote '+'")]
       arguments := options ++ ["-s", "s", "job"] },
     { name := s!"options {options} without a style", files := [("job.idx", rawIndex)], arguments := options ++ ["job.idx"] }]

/-- A style that sets everything, so that every part of the index can be told apart. -/
def fullStyle : String := r#"
preamble "PREAMBLE\n" postamble "POSTAMBLE\n" group_skip "\n\nSKIP\n" setpage_prefix "\nPAGE " setpage_suffix "\n\n"
headings_flag 1 heading_prefix "HEADING " heading_suffix "\n" symhead_positive "SYMBOLS" numhead_positive "NUMBERS"
item_0 "\n0 " item_1 "\n1 " item_2 "\n2 " item_01 "\n01 " item_x1 "\nx1 " item_12 "\n12 " item_x2 "\nx2 "
delim_0 " D0 " delim_1 " D1 " delim_2 " D2 " delim_n " N " delim_r " R " delim_t " T"
encap_prefix "<" encap_infix ":" encap_suffix ">" suffix_2p "ff" suffix_3p "fff" suffix_mp "ff." line_max 60 indent_space "\t\t\t"
indent_length 24 page_precedence "Anr" page_compositor "-"
"#

/-- Values of all forms for one specifier of each kind, among others that are right. -/
def testValues (texLive : FilePath) : TestM Unit := do
  let specifiers := ["preamble", "setpage_suffix", "level", "headings_flag", "line_max", "indent_length", "page_precedence", "Item_0",
    "unknown", "keyword"]
  let numbers := ["0", "-1", "+20", "20x", "99999999999", "-99999999999999999999"]
  let others := [r#""a\nb\tc\\d\"e\'f\x""#, "\"two\nlines\"", "\"\"", "'+'", "'\\\\'", "''", "'ab'", "'\\''", "x", "\"rnaRA\"", "\"A\"",
    "\"nn\"", "\"rnaRAn\"", "\"rx\"", "% a comment\n5", "", "'", "'\n"]
  let pairs := specifiers.flatMap fun specifier =>
    -- Without a number for these two, makeindex goes on with memory that it has never set.
    let values := if ["line_max", "indent_length"].contains specifier then numbers else numbers ++ others
    values.map fun value => s!"{specifier} {value}"
  -- The first is the end of makeindex. With the second, `ii` and `iv` are the same page, and either could stay.
  let pairs := pairs.filter fun pair => !["page_precedence \"\"", r#"page_precedence "a\nb\tc\\d\"e\'f\x""#].contains pair
  checkJobs texLive <| pairs.map fun pair =>
    { name := s!"the style {pair}"
      files := [("job.idx", everything), ("s.ist", s!"delim_n \";\"\n{pair}\nitem_1 \"\\n--\" % a comment\ndelim_r \"-\"\n")]
      arguments := ["-s", "s.ist", "-p", "7", "job"] }

/-- Characters that a style gives two meanings, and other combinations. -/
def testCharacters (texLive : FilePath) : TestM Unit := do
  let names := ["level", "actual", "encap", "quote", "escape", "range_open", "range_close"]
  let entries := String.join <| ["a*b", "*a", "a*", "a**b", "a*b*c*d", "a*b!c@d|e", "a@b*c", "a|b*c", "a*!b", "a*@b", "a\"*b", "a\\*b",
    "a*\"b", "**a", "a|*b", "a!*b", "a*\"!b", "a|*", "a*(b"].map (entry · "1")
  checkJobs texLive <| names.flatMap fun first => names.map fun second =>
    { name := s!"one character for {first} and {second}"
      files := [("job.idx", entries), ("s.ist", s!"{first} '*' {second} '*'")], arguments := ["-s", "s.ist", "job"] }

/-- All styles in TeX Live, for raw indexes in the syntax of LaTeX and in that of `doc.sty`. -/
def testStyles (texLive : FilePath) : TestM Unit := do
  let styles ← filesWith (texLive / "texmf-dist/makeindex") ["ist"]
  let forDoc := everything.map fun c => match c with | '!' => '>' | '@' => '=' | '"' => '!' | c => c
  checkJobs texLive <| styles.toList.flatMap fun style =>
    let style := style.fileStem.getD ""
    [("LaTeX", everything), ("doc.sty", forDoc)].map fun (syntaxName, rawIndex) =>
      { name := s!"the style {style} for the syntax of {syntaxName}", files := [("job.idx", rawIndex)]
        arguments := ["-s", style, "job"], needsTree := true }
  IO.println s!"{styles.size} styles in TeX Live"

/-! ## Entries -/

/-- One mistake for each kind of message, among entries that are fine. The longest keyword has 1023 characters, because with one more
makeindex writes beyond its memory, which ends it on a Mac. -/
def mistakes : String :=
  let long (count : Nat) : String := "".pushn 'x' count
  let keys := ["", "!a", "@a", "|a", "a!!b", "a!", "a@", "a|", "a!@b", "a!b!c!d", "a@b@c", "a|b|c", "a|b!c", "a\"", "a}{1", long 10239, long 10240]
  let pages := ["", "1a", "iq", "?", "1-", "-1", "1 2", " 1 ", "1.2", "i-j-k", "1-2-3-4-5-6-7-8-9-10", "MCMXC", "iix", "aa", long 99, long 100]
  entry "sound" "1" ++ String.join (keys.map (entry · "2")) ++ String.join (pages.map (entry "page" ·)) ++ s!"
foo\{a}\{1}
\\indexentry
\\indexentry\{a}
\\indexentry\{a}x\{1}
\\indexentry\{a}\{1}x
\\indexentry\{a
\\indexentry\{a}\{1
\\indexentry\{a} \t\{1} \t
  \\index entry\{b}\{1}
\\indexentry\{c}\{1}\\indexentry\{d}\{1}
{long 1023}\{a}\{1}
\\indexentry\{end}\{3}
\\indexentry\{no line end}\{4}"

def testEntries (texLive : FilePath) : TestM Unit := do
  let job (name rawIndex : String) (options : List String := []) (style : String := "") : Job :=
    { name, files := [("job.idx", rawIndex), ("s.ist", style)], arguments := options ++ ["-s", "s.ist", "job"] }
  checkJobs texLive [
    job "mistakes in entries" mistakes, job "mistakes in entries with -c" mistakes ["-c"], job "nothing" "",
    job "only mistakes" "\\indexentry", job "ends of lines from Windows" ("\r\n".intercalate (everything.splitOn "\n")),
    job "everything with a full style" everything ["-p", "iv"] fullStyle,
    job "many entries" (String.join ((List.range 9000).map fun i => entry s!"k{i * 7919 % 4001}" (toString (i % 90)))),
    job "keywords and delimiters of a glossary" "\\glossaryentry<a?b=c>(1)\n\\glossaryentry<a?b=d>(2)\n\\indexentry{a}{1}\n" []
      "keyword \"\\\\glossaryentry\" arg_open '<' arg_close '>' level '?' actual '='"]
  checkJobs texLive <| (List.range 40).flatMap fun seed => [
    job s!"scrambled entries {seed}" (scrambled seed) (if seed % 2 == 0 then [] else ["-l"]),
    job s!"many pages {seed}" (crowded seed) (if seed % 5 == 0 then ["-r"] else [])
      (if seed % 2 == 0 then "" else s!"line_max {seed} suffix_2p \"f\" suffix_{if seed % 3 == 0 then "mp" else "3p"} \"ff\"")]

/-! ## The command line -/

/-- Arguments that are right, and others that are not. -/
def testArguments (texLive : FilePath) : TestM Unit := do
  let files : Files := [("job.idx", entry "a" "1" ++ entry "b" "2"), ("other.idx", entry "a" "3" ++ entry "?" "?"), ("plain", entry "p" "1"),
    ("a.b.idx", entry "p" "1"), ("own.idx", entry "o" "1"), ("own.mst", "item_0 \"\\nOWN \""), ("s.ist", "item_0 \"\\nSTYLE \""),
    ("t.sty", "item_0 \"\\nSTY \""), ("job.log", "This is [1] and [12]\n(end) [ 13]"), ("own.log", "nothing"), (".hidden.idx", entry "h" "1")]
  let lines : List (List String) := [
    ["job"], ["job.idx"], ["plain"], ["a.b"], ["a.b.idx"], ["own"], ["own.idx"], ["job", "other"], ["other", "job", "plain"],
    ["own", "job"], ["job", "missing"], ["missing"], ["missing.idx"], [".hidden"], ["-q", "job"], ["-q", "other"], ["-i"], [], ["-i", "job"],
    ["job", "-"], ["-q"], ["-i", "-o", "x.ind"], ["-i", "-t", "x.ilg"], ["-o", "x.ind", "job"], ["-t", "x.ilg", "job"],
    ["-o", "x.ind", "-t", "x.ilg", "job", "other"], ["-s", "s", "job"], ["-s", "s.ist", "own"], ["-s", "missing", "job"], ["-s"], ["job", "-s"],
    ["-o"], ["-t"], ["-p"], ["-qs", "s", "job"], ["-so", "s", "x.ind", "job"], ["-x", "job"], ["--", "job"], ["-g", "job"], ["-g", "-i"],
    ["-p", "5", "job"], ["-p", "x", "job"], ["-p", "any", "job"], ["-p", "odd", "job"], ["-p", "even", "job"], ["-p", "any", "own"],
    ["-p", "odd", "other"], ["-p", "even", "-i"], ["-p", "any", "-p", "5", "job"], ["-o", "/tmp/x.ind", "job"], ["-o", "../x.ind", "job"],
    ["-t", "../x.ilg", "job"], ["-o", ".x", "job"], ["-o", "./x", "job"], ["-t", ".x/y", "job"]]
  checkJobs texLive <| lines.map fun arguments =>
    { name := s!"arguments {arguments}", files, arguments, input := entry "standard" "1" ++ "input\n" }

/-! ## Packages -/

/-- A document with an index, a second one that has its own style, glossaries, and a list of symbols. -/
def document : String := r#"\documentclass{book}
\usepackage[noautomatic]{imakeidx}\makeindex\makeindex[name=persons]
\usepackage[refpage]{nomencl}\makenomenclature
\usepackage[acronym,nopostdot]{glossaries}\makeglossaries
\newglossaryentry{maths}{name=mathematics,description={What mathematicians do}}
\newglossaryentry{formula}{name=formula,description={An expression},plural=formulae}
\newglossaryentry{part}{name=part,parent=formula,description={A child}}
\newglossaryentry{quote}{name={"quoted" @ ! | name},description={Special characters "!|@}}
\newacronym{gcd}{GCD}{greatest common divisor}
\begin{document}
\frontmatter\index{alpha}\gls{maths}\newpage\index{alpha}\index{beta}\gls{maths}\newpage
\mainmatter\chapter{One}\index{alpha}\index{alpha!beta|textbf}\index[persons]{Knuth, Donald}\index{\TeX}\index{verb@\verb+x+}
\nomenclature{$a$}{The number of angels}\nomenclature[Aa]{$\alpha$}{Greek ! and @ and |}\glspl{formula}\gls{quote}\gls{gcd}\newpage
\index{alpha|(}\gls{part}\glsadd[format=(]{formula}\newpage\index{alpha|)}\glsadd[format=)]{formula}\gls{gcd}\newpage
\index{a"!b}\index[persons]{Lamport, Leslie}\nomenclature{$N$}{Another one}\glsadd[format=hyperbf]{maths}\gls{gcd}
\end{document}
"#

/-- What these packages write, with the arguments that they ask for. -/
def testPackages (texLive : FilePath) : TestM Unit := do
  let files ← IO.FS.withTempDir fun folder => do
    IO.FS.writeFile (folder / "job.tex") document
    discard <| run "pdflatex" #["-interaction=batchmode", "job.tex"] folder
    ["job.idx", "persons.idx", "job.nlo", "job.glo", "job.acn", "job.ist"].mapM fun (name : String) =>
      return (name, ← IO.FS.readFile (folder / name))
  let lines : List (List String) := [
    ["job.idx"], ["persons.idx"], ["job.nlo", "-s", "nomencl.ist", "-o", "job.nls", "-t", "job.nlg"],
    ["-s", "job.ist", "-t", "job.glg", "-o", "job.gls", "job.glo"], ["-s", "job.ist", "-t", "job.alg", "-o", "job.acr", "job.acn"],
    ["-l", "-s", "job.ist", "-t", "job.glg", "-o", "job.gls", "job.glo"]]
  checkJobs texLive <| lines.map fun arguments => { name := s!"packages {arguments}", files, arguments, needsTree := true }

/-! ## LaTeX -/

/-- The format with LaTeX in it. It is made again if the engine has changed since. -/
def latexFormat (texLive engine : FilePath) : IO FilePath := do
  let format : FilePath := ".lake" / "build" / "latex.fmt"
  let isCurrent : IO Bool := do return (← engine.metadata).modified < (← format.metadata).modified
  unless ← isCurrent <|> return false do
    discard <| run (engine.withFileName "latex-format").toString #["--texmf", texLive.toString]
  IO.FS.realPath format

/-- The package `imakeidx` makes indexes with `\write18` while LaTeX runs. The second run reads what the first one left. -/
def testLatex (texLive : FilePath) : TestM Unit := do
  let engine := (← IO.appPath).withFileName "leantex"
  let format ← latexFormat texLive engine
  let name := "imakeidx.tex"
  let document ← IO.FS.readFile ("Tests" / "Latex" / name)
  let problem? ← IO.FS.withTempDir fun folder => do
    let leaves (program command : String) (arguments : List String) : IO Result := do
      writeFiles (folder / program) [(name, document)]
      discard <| runIn (folder / program) command (arguments ++ [name])
      let { exitCode, files, .. } ← runIn (folder / program) command (arguments ++ [name])
      let files := files.filter fun (file, _) => ![".log", ".pdf", ".commands", ".sought"].any (file.endsWith ·)
      return { exitCode, files, output := "", terminal := "" }
    let ours ← leaves "leantex" engine.toString
      ["--input", ".", "--output", ".", "--texmf", texLive.toString, "--format", format.toString]
    let theirs ← leaves "pdflatex" "pdflatex" ["-interaction=batchmode", "-shell-restricted"]
    return difference? ours theirs
  check s!"LaTeX with {name}" problem?.isNone (problem?.getD "")

/-! ## The order on a page -/

/-- Pages where a range starts or ends between other entries for the same key. makeindex writes them like this in most indexes. -/
def testOrder : TestM Unit := IO.FS.withTempDir fun folder => do
  let rows := [
    ("bold before the start", ["|textbf", "|(", ""], "\\textbf{5}, 5--7"),
    ("bold before the end", ["|textbf", "|)", ""], "\\textbf{5}, 3--5"),
    ("bold around the start", ["|textbf", "|(", "|textbf"], "\\textbf{5}, 5--7"),
    ("bold after the start", ["", "|(", "|textbf"], "\\textbf{5}, 5--7")]
  for (name, commands, pages) in rows do
    let entries := String.join (commands.map fun command => entry s!"a{command}" "5")
    let rawIndex := if commands.contains "|(" then entries ++ entry "a|)" "7" else entry "a|(" "3" ++ entries
    writeFiles folder [("input/job.idx", ""), ("output/job.idx", rawIndex)]
    let { files, .. } ← runLeanindex folder [] ["job"]
    let written := (files.lookup "job.ind").getD ""
    check name ((written.splitOn "\n").contains s!"  \\item a, {pages}") written

/-! ## The search for files -/

/-- Each style writes only where it is, and each raw index has only that in it. -/
def testSearch : TestM Unit := IO.FS.withTempDir fun folder => do
  let style (place : String) := (place, s!"preamble \"{place}\" postamble \"\" item_0 \" \" delim_0 \"\"")
  let rawIndex (place : String) := (place, entry place "1")
  writeFiles folder <| ["output/a.ist", "input/a.ist", "input/b.ist", "input/parts/c.ist", "tree/makeindex/x/b.ist",
    "tree/makeindex/x/d.ist", "tree/tex/e.ist", "outside.ist"].map style ++ ["output/job.idx", "input/job.idx", "input/given.idx"].map rawIndex
  for (arguments, expected) in [
      (["-s", "a", "job"], "output/a.ist output/job.idx1"), (["-s", "b.ist", "job"], "input/b.ist output/job.idx1"),
      (["-s", "parts/c", "given"], "input/parts/c.ist input/given.idx1"), (["-s", "d", "job"], "tree/makeindex/x/d.ist output/job.idx1"),
      (["-s", "e", "job"], ""), (["-s", "../outside", "job"], ""), (["-s", s!"{folder}/outside.ist", "job"], "")] do
    let { exitCode, files, terminal, .. } ← runLeanindex folder [folder / "tree"] (["-o", "x.ind"] ++ arguments)
    let written := (files.lookup "x.ind").getD ""
    check s!"the arguments {arguments}" (written == expected && exitCode == if expected.isEmpty then 1 else 0) s!"{written} {terminal}"
    if ← (folder / "output/x.ind").pathExists then IO.FS.removeFile (folder / "output/x.ind")
  let outside ← runLeanindex folder [] ["-o", "../x.ind", "job"]
  check "a file outside of the output folder" (outside.exitCode == 1 && !(← (folder / "x.ind").pathExists)) outside.terminal

def main : IO UInt32 := runTests do
  testSearch
  testOrder
  match ← (texLive : IO FilePath).toBaseIO with
  | .error _ => IO.println "TeX Live is not installed, so there is no program to compare with."
  | .ok tree =>
    let texLive := tree.parent.getD tree
    testOptions texLive
    testValues texLive
    testCharacters texLive
    testStyles texLive
    testEntries texLive
    testArguments texLive
    ifInstalled ["imakeidx.sty", "nomencl.sty", "glossaries.sty"] "the indexes of packages" (testPackages texLive)
    ifInstalled ["imakeidx.sty", "iso.ist"] "the indexes that LaTeX makes itself" (testLatex texLive)
