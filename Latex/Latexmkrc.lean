import Latex.Perl.Program
import Tex.Project

/-!
# The settings of `latexmk`

Overleaf makes PDFs with `latexmk`, which reads its settings from a program in Perl: the file `latexmkrc` in the main folder of a
project. This finds out what they come to for a document, without running anything.
-/

namespace Latex

open Perl Std.Internal.Parsec Std.Internal.Parsec.String

/-- A program that a `latexmkrc` calls. -/
structure Call where
  /-- What it is called, without the folder that it is in. This is empty if nobody can tell here. -/
  program : String
  /-- If it sorts indexes as makeindex does, its options that makeindex has, too. In them, `%B` is the name of its source without
  the extension. -/
  options? : Option (List String) := none
  /-- The line that says so. -/
  line : Nat
deriving Repr, BEq

/-- A rule for making a file out of another one with the same name. -/
structure Conversion where
  /-- The extensions of the two files. -/
  source : String
  product : String
  call : Call
deriving Repr, BEq

/-- What a `latexmkrc` asks for. -/
structure Latexmkrc where
  /-- What goes through the document, such as `xelatex`. -/
  engine? : Option Call := none
  /-- What TeX reads before the document. -/
  opening : String := ""
  /-- Where the document looks for files after the main folder, where it looks for databases, and where for styles of
  bibliographies. These are folders of the project. With `//` at its end, one stands for all folders in it, too. -/
  inputs : List String := []
  databases : List String := []
  styles : List String := []
  /-- The name of the time zone for the date, such as `Europe/Prague`, and the line that says so. -/
  timeZone? : Option (String × Nat) := none
  /-- What sorts the index. -/
  makeindex? : Option Call := none
  /-- How many entries have to refer to another one before BibTeX puts that into the bibliography. -/
  minCrossrefs? : Option Nat := none
  /-- The locale whose order Biber follows. -/
  sortLocale? : Option String := none
  conversions : List Conversion := []
  /-- The files that a document starts in. -/
  mainFiles : List String := []
  /-- The lines that are left out here although they could change the PDF, with what to tell people about each, without a full
  stop. -/
  left : List (Nat × String) := []
deriving Repr, BEq

namespace Latexmkrc

/-- What the file can be called. If a project has both, the first one counts. -/
def names : List String := [".latexmkrc", "latexmkrc"]

/-! ## Commands -/

/-- A part of a word in a command. In quotation marks, a backslash only does something before some characters. -/
private def part : Parser String :=
  (skipChar '\'' *> manyChars (satisfy (· != '\'')) <* skipChar '\'')
    <|> (skipChar '"' *> manyChars (attempt (skipChar '\\' *> satisfy ("\"\\$`".contains ·)) <|> satisfy (· != '"')) <* skipChar '"')
    <|> many1Chars (skipChar '\\' *> any <|> satisfy fun (c : Char) => !" \t\n'\"&|;".contains c)

/-- The programs that a line for the shell runs, each with its arguments. What it says about the environment is not one of them. -/
private def programs (command : String) : List (List String) :=
  let word := (String.join ·.toList) <$> many1 part <* ws
  let between := many (satisfy ("&|;".contains ·) <* ws)
  match (ws *> between *> many (many1 word <* between) <* eof).run command with
  | .ok steps => (steps.map fun words => words.toList.dropWhile (·.contains '=')).toList.filter (!·.isEmpty)
  | .error _ => []

/-- What a program is called, without its folder. -/
private def nameOf (program : String) : String :=
  (((program.replace "\\" "/").splitOn "/").getLastD "").dropSuffix ".exe" |>.copy

private def engines : List String :=
  ["latex", "pdflatex", "xelatex", "lualatex", "platex", "uplatex", "tex", "pdftex", "xetex", "luatex", "luahbtex"]

/-- The engine that some programs run. It is one of them, or a shell or another program calls it. -/
private def engineIn? (programs : List (List String)) : Option String :=
  let names := programs.flatten.flatMap fun word => (word.split fun c => !(c.isAlphanum || c == '.')).toList
  (names.map fun name => (name.dropSuffix ".exe").copy).find? engines.contains

/-- Whether a program sorts indexes as makeindex does, and has most of its options. -/
private def isLikeMakeindex (program : String) : Bool :=
  ["makeindex", "mendex", "upmendex", "zhmakeindex"].contains program

/-- The call of the program in some steps that makes the file they are for. The names of the files that it writes are not among its
options. -/
private def callIn (steps : List (List String)) (line : Nat) : Call :=
  let programOf (words : List String) : String := nameOf (words.headD "")
  let words := ((steps.find? (isLikeMakeindex <| programOf ·)) <|> steps.head?).getD []
  let program := programOf words
  { program, line, options? := if isLikeMakeindex program then some (options program words.tail) else none }
where
  options (program : String) : List String → List String
    | "-s" :: style :: rest => "-s" :: (style.replace "%R" "%B").replace "%A" "%B" :: options program rest
    | "-p" :: page :: rest => "-p" :: page :: options program rest
    | "-o" :: _ :: rest | "-t" :: _ :: rest => options program rest
    | option :: rest =>
      let isShared := ["-c", "-l", "-r"].contains option || program == "makeindex" && ["-g", "-L", "-T"].contains option
      if isShared then option :: options program rest else options program rest
    | [] => []

/-- What an option of a program is set to, if one of some names for it is there. -/
private def valueOf? (names : List String) : List String → Option String
  | [] => none
  | word :: rest =>
    if names.contains word then rest.head?
    else (names.findSome? fun name => (word.dropPrefix? s!"{name}=").map (·.copy)) <|> valueOf? names rest

/-- Whether it makes no difference to a PDF that a command does not run. That is so if it only looks for something or makes room, and
nothing that it prints goes to a file. -/
private def isHarmless (command : String) : Bool :=
  let others := ["command", "echo", "export", "git", "grep", "mkdir", "rm", "rmdir", "test", "touch", "which"]
  let command := (command.replace "2>&1" "").replace ">/dev/null" ""
  !command.contains '>' &&
    (programs command).all fun words => others.contains (nameOf (words.headD "")) || words.contains "--version"

/-! ## What `latexmk` brings -/

/-- What the settings are for a document before the file changes them, as far as they matter here. -/
private def usual (root : String) : Std.HashMap String Variable :=
  let name := names.headD ""
  .ofList <| [("$^O", "linux"), ("$search_path_separator", ":"), ("$Config{path_sep}", ":"), ("$pdf_mode", "0"), ("$silent", "0"),
    ("$pre_tex_code", ""), ("$latex", "latex %O %S"), ("$pdflatex", "pdflatex %O %S"), ("$lualatex", "lualatex %O %S"),
    ("$xelatex", "xelatex %O %S"), ("$bibtex", "bibtex %O %S"), ("$biber", "biber %O %S"),
    ("$makeindex", "makeindex %O -o %D %S"), ("$rc_file", name), ("$abs_rc", name), ("@rc_files_read", name), ("@ARGV", root),
    ("@default_files", "*.tex")].map fun (name, text) => (name, { value := [some text], line := 0 })

/-- Gives all engines the same options. -/
private def setEngines (options : Option String) : StateM Program Unit :=
  for engine in ["latex", "pdflatex", "lualatex", "xelatex"] do
    Program.set s!"${engine}" [options.map fun options =>
      if options.contains "%C" then options.replace "%C" engine else s!"{engine} {options}"]

/-- The variable for the function that makes files with one extension out of those with another. -/
private def conversion (source product : String) : String := s!"%cus_dep\{{source} {product}}"

/-- The functions that `latexmk` has for such files. -/
private def library : Library
  | "ensure_path" => some fun values => do
    let some (some name) := values.head? | return []
    let name := s!"$ENV\{{name}}"
    for folder in values.tail do
      let path? := ((← get).valueOf name).text?
      Program.set name [do
        let (folder, path) := (← folder, ← path?)
        return if (path.splitOn ":").contains folder then path else s!"{folder}:{path}"]
    return []
  | "set_tex_cmds" => some fun values => do setEngines values.text?; return []
  | "std_tex_cmds" => some fun _ => do setEngines "%O %S"; return []
  | "alt_tex_cmds" => some fun _ => do setEngines "%O %P"; return []
  | "add_cus_dep" => some fun values => do
    if let [some source, some product, _, function?] := values then Program.set (conversion source product) [function?]
    return []
  | "remove_cus_dep" => some fun values => do
    if let [some source, some product] := values then Program.set (conversion source product) []
    return []
  | "Run_subst" => some Program.command
  | _ => none

/-! ## Reading -/

/-- The programs that a function runs. -/
private def runByFunction (program : Program) (function : String) (arguments : List String) : List (List String) :=
  ((program.commandsOf library function (arguments.map some)).getD #[]).toList.flatMap fun
    | (_, [text?]) => text?.elim [] programs
    | (_, words) => [words.map (·.getD "")]

/-- The programs that a command runs, also through a function. -/
private def runBy (program : Program) (command : String) : List (List String) :=
  (programs command).flatMap fun
    | "internal" :: function :: arguments => runByFunction program function arguments
    | words => [words]

/-- The folders of the project that a search path leads to, for a document in one of them. An empty part of the path stands for what
comes with TeX, and other folders are on someone's own computer. -/
private def folders (folder path : String) : List String :=
  let parts := (path.split fun c => c == ':' || c == ';').toList.filter fun part =>
    !part.isEmpty && !["/", "~", "$"].any (part.startsWith ·)
  let found := parts.flatMap fun part => [folder, "."].filterMap fun base => do
    let names ← Tex.Project.normalize s!"{base}/{part}"
    if part.endsWith "//" then return "/".intercalate names ++ "//"
    guard !names.isEmpty
    return "/".intercalate names
  (found.take 100).eraseDups

private def unknown (name : String) : String :=
  s!"Nobody can tell what `{name}` is here without running Perl, so this line is left out"

private def notRun (command? : Option String) : String :=
  s!"This server runs no programs for a latexmkrc, so {command?.elim "this line" (s!"`{·}`")} is left out"

/-- What the file with this text asks for when `root` is compiled, one of the `files` of a project. The server does this itself, so
nothing in the text can make it take long. -/
def read (text root : String) (files : List String) : Latexmkrc := Id.run do
  let some statements := Perl.read text | return { left := [(1, "This file is too long or too deep to read, so it is left out")] }
  let program := ({ files, variables := usual root } : Program).follow library statements
  -- The line that changes a setting, and what that is then.
  let change? (name : String) : Option (Nat × Option String) := do
    let { value, line } ← program.variables[name]?
    guard (line != 0)
    return (line, value.text?)
  let valueOf (name : String) : String := (program.valueOf name).text?.getD ""
  let runs (name : String) : List (List String) := runBy program (valueOf name)
  let mut left := #[]
  if program.steps = 0 then
    left := left.push (program.line, "It takes too long to work out what this does, so the rest of the file is left out")
  for name in ["$pdf_mode", "$makeindex", "$bibtex", "$biber"] ++
      ["TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TZ"].map (s!"$ENV\{{·}}") do
    if let some (line, none) := change? name then left := left.push (line, unknown name)

  -- `latexmk` has a command for each way to make a PDF. If the file does not choose one, the usual one is the first here.
  let (commands, isChosen) := match valueOf "$pdf_mode" with
    | "1" => (["pdflatex"], true)
    | "2" | "3" => (["latex"], true)
    | "4" => (["lualatex"], true)
    | "5" => (["xelatex"], true)
    | _ => (["pdflatex", "latex"], false)
  let isOther (name : String) : Bool := (engineIn? (runs s!"${name}")).any (· != name)
  let name := (commands.find? isOther).getD (commands.headD "")
  let found? := engineIn? (runs s!"${name}")
  let changed? := change? s!"${name}"
  if let some (line, command?) := changed? then
    if found?.isNone then left := left.push (line, if command?.isNone then unknown s!"${name}" else notRun command?)
  let line := ((changed? <|> change? "$pdf_mode").map (·.1)).getD 0
  let engine? : Option Call := if isChosen || isOther name then some { program := found?.getD name, line } else none
  let opening := (runs s!"${name}").flatten.findSome? fun word =>
    if ["%P", "%U"].any (word.contains ·) then some (valueOf "$pre_tex_code")
    else if word.contains "\\input" then some ("\\input".intercalate (word.splitOn "\\input").dropLast) else none

  for (line, words) in program.commands do
    let command? := (words.mapM id).map (" ".intercalate ·)
    if !command?.any isHarmless then left := left.push (line, notRun command?)
  -- Some add to the list of `latexmk` themselves.
  let listed : List (String × Variable) := program.variables["@cus_dep_list"]?.elim [] fun { value, line } =>
    value.filterMap fun text? => do
      let [source, product, _, function] := (← text?).splitOn " " | none
      return (conversion source product, { value := [some function], line })
  let conversions := ((program.variables.toList.filter (·.1.startsWith "%cus_dep{") ++ listed).take 50).filterMap fun
      (name, { value, line }) => do
    let [source, product] := ((← name.dropPrefix? "%cus_dep{").dropEnd 1).copy.splitOn " " | none
    let [function?] := value | none
    let call := callIn (runByFunction program (function?.getD "") ["%B"]) line
    -- What the package `glossaries` needs is made in any case.
    guard !call.program.startsWith "makeglossaries"
    return { source, product, call }

  let folder := ((System.FilePath.mk root).parent.map (·.toString)).getD "."
  let paths (name : String) : List String := folders folder (valueOf s!"$ENV\{{name}}")
  let biber := (runs "$biber").flatten
  return {
    engine?, opening := opening.getD ""
    inputs := paths "TEXINPUTS", databases := paths "BIBINPUTS", styles := paths "BSTINPUTS"
    timeZone? := (change? "$ENV{TZ}").bind fun (line, zone?) => zone?.map (·, line)
    makeindex? := (change? "$makeindex").bind fun (line, command?) => command?.map fun _ => callIn (runs "$makeindex") line
    minCrossrefs? := (valueOf? ["-min-crossrefs", "--min-crossrefs"] (runs "$bibtex").flatten).bind (·.toNat?)
    sortLocale? := valueOf? ["-l", "--sortlocale"] biber
    conversions := conversions.mergeSort (·.call.line ≤ ·.call.line)
    -- Unless the file says something else, `latexmk` takes everything in the folder for a document.
    mainFiles := (((program.valueOf "@default_files").filterMap id).take 10).flatMap fun pattern =>
      let names := if pattern == "*.tex" then [] else pattern :: Biber.Glob.expand pattern files.toArray
      List.eraseDups <| names.filterMap fun name => do
        let name := "/".intercalate (← Tex.Project.normalize name)
        [name, s!"{name}.tex"].find? files.contains
    left := left.toList.mergeSort (·.1 ≤ ·.1) }

end Latexmkrc

end Latex
