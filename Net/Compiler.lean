import Biber.Renewal
import Collab.FileTree
import Latex.Engine
import Net.Citations
import Net.Databases
import Net.Engines
import Net.Origins
import Net.Settings
import Packages.Installer
import Std.Time
import Store.Hex
import Store.Sha256
import Tex.Project
import Web.MissingFile
import Web.TexLog

/-!
Turning a project into a PDF: its files are laid out in a folder of their own, and `leantex` goes through
them in a sandbox until the files that LaTeX leaves for its next pass stop changing. In between, other
programs make the bibliography and the indexes. If there is room for it, `leantex` stays after that.
-/

namespace Net

open System (FilePath)

/--
What projects are compiled with. Files that are missing when the server starts can be added while it
runs.
-/
structure Compiler where
  /-- Without one, nothing is compiled. -/
  sandbox : Option Sandbox.Tool
  /-- The TeX engine. -/
  leantex : FilePath
  /-- BibTeX. LaTeX runs without it if it is missing. -/
  leanbib : FilePath
  /-- What makes bibliographies for the package `biblatex`. LaTeX runs without it, too. -/
  leanbiber : FilePath
  /-- What sorts indexes. The same goes for it. -/
  leanindex : FilePath
  /-- Where all of them find what comes with TeX, such as packages and fonts. They look in the first one first. -/
  texmf : Array FilePath
  /-- What LaTeX was built into. The engine starts from it. -/
  format : FilePath
  /-- The same for documents that need XeLaTeX. -/
  xelatexFormat : FilePath
  /-- Ends when `xelatexFormat` is there, or cannot be built. -/
  xelatexIsBuilt : Task Unit := .pure ()
  /-- Gets packages that `texmf` lacks. Its tree has to be in there. -/
  packages : Option Packages.Installer := none
  /-- The engines that stay after a compile. Without them, each pass has a process of its own. -/
  engines : Option Engines := none
  limits : Sandbox.Limits := {}
  /-- Whether the server writes down what becomes of each page that people wait for while they type. -/
  logsPages : Bool := false

namespace Compiler

structure Result where
  /-- Whether the engine reported no errors. There may be a PDF even if it did. -/
  succeeded : Bool
  log : String
  pdf : Option FilePath
  /-- The commands that the document has, as the engine lists them. -/
  commands : Option ByteArray := none
  /-- Where LaTeX has looked for files of the project, as paths in lower case, whether there was one or not. -/
  sought : Option (Std.HashSet String) := none
  /-- The same for other documents that this one has labels from. -/
  soughtByOthers : Option (Std.HashSet String) := some ∅
  /-- Whether a package could not be had, so that the same may come out better another time. -/
  lacks : Bool := false
  /-- What this document and those others have asked for in vain since someone last asked for a compile. -/
  missed : Packages.Missed := #[]
  /-- Whether another pass would change nothing. -/
  isSettled : Bool := true
  /-- Whether the server had no room for it. Then a part of what it has left behind may be missing. -/
  isFull : Bool := false
  /-- How many errors the log lists, and how many references lead nowhere. -/
  flaws : Nat := 0
  /-- How long the last pass took, and how long everything did, in milliseconds. Time for packages does not count. -/
  passTime : Nat := 0
  time : Nat := 0
  /-- The engine that the log asks for instead of this one. -/
  private wanted : Option Latex.Engine := none

/-- How much of a compile is still wanted. -/
inductive Need where
  | everything
  /-- What the pass that is running makes. The text has changed since, so another one would be in vain. -/
  | thisPass
  | nothing
deriving BEq, Inhabited

/-- What a compile says about itself before it is done. -/
inductive News where
  /-- The package that it waits for while it is installed, or `none` once it goes on. -/
  | installing (package : Option String)
  /-- Comes now and then if it takes more than a moment. -/
  | progress (progress : Collab.Progress)
  /-- The PDF of a pass, how many pages it has, and how many flaws its log lists. A draft can have question marks for all
  numbers and references, because LaTeX has not found out about them in an earlier compile. If an engine has made it that stays,
  `pass` is the number of the pass. The compile waits until people have been told, so the pages with newer text come before the
  next pass. -/
  | pages (pdf : FilePath) (length : Nat) (isDraft : Bool) (flaws : Nat) (pass : Option Nat)
deriving Inhabited

/-- A reason of this server's own, written like an error of TeX's. So the browser client lists it, too. -/
private def errorLine (reason : String) : String :=
  s!"! {reason}"

/-- A log with the lines in one piece that TeX has broken after 79 characters. -/
def unbroken (log : String) : String :=
  String.join <| (log.splitOn "\n").map fun line => if line.length == 79 then line else line ++ "\n"

private def flawsIn (log : String) : Nat :=
  let isFlaw (line : String.Slice) : Bool :=
    line.startsWith "! " || [" Warning: Reference ", " Warning: Citation "].any (line.contains ·)
  (log.split '\n').fold (fun count line => if isFlaw line then count + 1 else count) 0

/-- The result of a compile that did not get as far as running a program. -/
def Result.failed (reason : String) : Result :=
  { succeeded := false, log := errorLine reason, pdf := none, flaws := 1 }

/-- The result of a compile that the server had no room for. -/
def Result.full : Result := { Result.failed Collab.noRoom with isFull := true }

/-- Brings the finished bibliographies of a paper into the format that the package `biblatex` reads here, because it finds
nothing in one for another version. A project that has its own copy of the package has a bibliography for that. -/
private def renewBibliographies (compiler : Compiler) (sources : Array Source) : IO (Array Source) := do
  if sources.any fun { path, .. } => (FilePath.mk path).fileName == some "biblatex.sty" then return sources
  sources.mapM fun source => do
    let { path, content := .text text, .. } := source | return source
    unless path.endsWith ".bbl" do return source
    let some renewed := Biber.Renewal.renew? text | return source
    -- If the package is missing, the present version of it is installed.
    if let some package ← (compiler.texmf.map (· / "tex/latex/biblatex/biblatex.sty")).findM? (·.pathExists) then
      let version := s!"\\blx@bblversion\{{Biber.Renewal.format}}"
      unless (String.fromUTF8Lossy (← IO.FS.readBinFile package)).contains version do return source
    return { source with content := .text renewed }

/-- A file that a program wrote, unless it is missing, a link, or not a regular file. -/
private def written? (path : FilePath) : IO (Option FilePath) := do
  match ← path.symlinkMetadata.toBaseIO with
  | .ok metadata => return if metadata.type == .file then some path else none
  | .error _ => return none

/-- Whether a file is a whole PDF. Programs that show one look for its end within the last 1024 bytes. -/
private def isPdf (path : FilePath) : IO Bool := do
  let data ← IO.FS.readBinFile path
  let last := String.fromUTF8Lossy (data.extract (data.size - 1024) data.size)
  return data.extract 0 5 == "%PDF-".toUTF8 && last.contains "%%EOF"

/-- A project that is being compiled. -/
private structure Job where
  compiler : Compiler
  tool : Sandbox.Tool
  /-- When the compile began, in milliseconds. -/
  began : Nat
  /-- When the last program has to be done. Time that a program waits for a package is added to it. -/
  deadline : IO.Ref Nat
  /-- Whether the engine that stays waits for one. -/
  isWaiting : IO.Ref Bool
  tell : News → BaseIO Unit
  see : Engine.Page → BaseIO Unit
  need : BaseIO Need
  progress : IO.Ref Collab.Progress
  /-- When to tell the next time how far the compile is, and what was told the last time. -/
  told : IO.Ref (Nat × Option Collab.Progress)
  /-- The files that a program missed and did not get. -/
  missed : IO.Ref Packages.Missed
  /-- The folder that belongs to the document. -/
  folder : FilePath
  /-- The files of the project. -/
  input : InputFolder
  /-- The folder that the programs write to. -/
  output : FilePath
  /-- Takes a PDF, and where everything in it was read, and returns where that PDF is from then on. -/
  keep : FilePath → Option ByteArray → IO FilePath
  /-- Where the last PDF is. -/
  pdf : IO.Ref (Option FilePath)
  /-- Has a line for each product of a `Rule` that was made, with what `stateOf` said then and its name. -/
  made : FilePath
  /-- What the project itself has under each name, as a hash. -/
  originals : Std.HashMap String UInt64
  /-- Has a line for each file in the output folder that the project has as well: its hash at the last compile, and its name. -/
  hidden : FilePath
  root : String
  settings : Settings
  /-- What `leantex` has to be told about the document. -/
  options : Array String
  /-- The engines that take over if the log asks for them. -/
  others : List Latex.Engine
  /-- How many minutes the clock that LaTeX reads is ahead of UTC. -/
  utcOffset : Int

/-- The name of a file that LaTeX writes. -/
private def Job.file (job : Job) (extension : String) : String :=
  s!"{(FilePath.mk job.root).fileStem.getD job.root}.{extension}"

/-- The file in the output folder that a document calls by this name, if it is there. -/
private def Job.written? (job : Job) (name : String) : IO (Option FilePath) := do
  if (name.splitOn "/").all Collab.nameAllowed then Compiler.written? (job.output / name) else return none

/-- How a run of a program ended, and its log. -/
private structure Run where
  ending : Sandbox.Ending
  log : String
  /-- Whether the program has done all of its work. TeX gives up in the middle of a document after some errors. -/
  isWhole : Bool
  /-- How long it took, in milliseconds. -/
  time : Nat := 0
  /-- The number that the engine has for this pass, if it stays. -/
  pass : Option Nat := none
  /-- What the engine has written into the output folder, in the order of the names. -/
  written : Array String := #[]

private def Job.readLog (job : Job) (name : String) : IO String := do
  let some path ← job.written? name | return ""
  return .fromUTF8Lossy (← (← IO.FS.Handle.mk path .read).read job.compiler.limits.output.toUSize)

/-- Answers a program that misses a file. A package that is being installed when the compile is stopped is still finished,
but nobody hears of it. -/
private def Job.answer (job : Job) (name : String) : BaseIO Packages.Answer := do
  let some packages := job.compiler.packages | return .unknown
  let answer ← packages.provide name job.began fun package => do
    unless (← job.need) == .nothing do job.tell (.installing package)
  job.missed.modify (·.note name answer)
  return answer

/-- How long the compile has worked so far, in milliseconds. -/
private def Job.time (job : Job) : BaseIO Nat := do
  let { compiler, began, deadline, .. } := job
  let waited := (← deadline.get) - (began + compiler.limits.seconds * 1000)
  return (← IO.monoMsNow) - began - waited

/-- How long a compile takes before it says how far it is, and how long it then waits each time, in milliseconds. -/
private def Job.quietTimes : Nat × Nat := (1000, 250)

/-- Tells how far the compile is if that is due, and whether it is to go on. -/
private def Job.goesOn (job : Job) : BaseIO Bool := do
  if (← job.need) == .nothing then return false
  let now ← IO.monoMsNow
  let (due, last) ← job.told.get
  let progress ← job.progress.get
  if due ≤ now && last != some progress then
    job.told.set (now + Job.quietTimes.2, some progress)
    job.tell (.progress progress)
  return true

/-- What a program can get at, and the arguments that say where that is. One that `stays` does not write to the output folder. -/
private def Job.access (job : Job) (program : FilePath) (stays : Bool := false) : IO (Sandbox.Access × Array String) := do
  let { compiler, input, output, .. } := job
  let format ← IO.FS.realPath compiler.format
  let texmf ← (← compiler.texmf.filterM (·.isDir)).mapM IO.FS.realPath
  let access : Sandbox.Access := {
    program := ← IO.FS.realPath program
    readable := #[input.path, format] ++ texmf ++ if stays then #[output] else #[]
    writable := if stays then none else some output }
  return (access, #["--input", input.path.toString, "--output", output.toString] ++
    texmf.flatMap (#["--texmf", ·.toString]) ++ if compiler.packages.isSome then #["--ask"] else #[])

/--
Runs a program that leaves its log in a file of the output folder. If there is nothing in the log, what the
program printed takes its place, because a log is only written at the end.
-/
private def Job.run (job : Job) (program : FilePath) (logName : String) (args : Array String) : IO Run := do
  let left := ((← job.deadline.get) - (← IO.monoMsNow) + 999) / 1000
  if left == 0 then return { ending := .tooSlow, log := "", isWhole := false }
  let began ← job.time
  let compiler := job.compiler
  let (access, inputs) ← job.access program
  Store.Disk.remove (job.output / logName)
  let listener : Sandbox.Listener := {
    question := Tex.Project.question
    answer := fun name => return if (← job.answer name) == .installed then Tex.Project.installed else ""
    news := Tex.Project.progress
    hear := fun pages => job.progress.modify fun progress => { progress with pages := pages.toNat?.getD progress.pages } }
  let outcome ← Sandbox.run job.tool access { compiler.limits with seconds := left } (inputs ++ args) listener job.goesOn
  job.deadline.modify (· + outcome.waited)
  -- Without any, it may have cut off its files without a word.
  Store.Disk.checkRoom job.folder
  let log ← job.readLog logName
  return {
    ending := outcome.ending, isWhole := outcome.ending.isExit, time := (← job.time) - began
    log := if log.isEmpty then .fromUTF8Lossy outcome.output else log }

/-- The files that a pass leaves for the next one to read. Fonts that it has made only save the next one some time. -/
private def Job.auxiliaryPaths (job : Job) : IO (Array String) := do
  let paths ← (← job.output.walkDir).filterM fun path =>
    return !(← path.isDir) &&
      !["pdf", "dvi", "log", "blg", "ilg", "origins", "sources", "commands", "sought", "tfm", "gf"].any (path.extension == some ·)
  return (paths.map (·.toString)).qsort (· < ·)

private abbrev AuxiliaryFiles := Array (String × ByteArray)

private def Job.auxiliaryFiles (job : Job) : IO AuxiliaryFiles := do
  (← job.auxiliaryPaths).mapM fun (path : String) => return (path, ← IO.FS.readBinFile path)

/-- Whether a file belongs to a PDF of a picture, as with `\tikzexternalize` and the package `svg`. It says of what the PDF was
made, or has its texts, and that stays true whatever becomes of the pass. To make all of them again can take minutes. -/
private def isOfPicture (path : FilePath) : Bool := ["md5", "dpth", "pdf_tex"].any (path.extension == some ·)

/-- Goes back to the auxiliary files from before a pass. If it was cut short, it has left them unfinished. -/
private def Job.restore (job : Job) (files : AuxiliaryFiles) : IO Unit := do
  let current ← job.auxiliaryFiles
  for (path, _) in current do
    unless files.any (·.1 == path) || isOfPicture path do IO.FS.removeFile path
  for (path, content) in files do
    unless current.contains (path, content) || isOfPicture path do
      if let some folder := (path : FilePath).parent then IO.FS.createDirAll folder
      Store.Disk.write path content

/-- Puts the finished pictures into another folder, too. They keep their dates, because the package `svg` goes by them. -/
private def Job.linkPictures (job : Job) (folder : FilePath) : IO Unit := do
  for path in (← job.output.walkDir).filter isOfPicture do
    for file in [path, path.withExtension "pdf"] do
      let link := folder / (file.toString.drop (job.output.toString.length + 1)).copy
      if (← file.pathExists) && !(← link.pathExists) then
        link.parent.forM IO.FS.createDirAll
        IO.FS.hardLink file link

/-- Removes everything that passes have left behind. An engine that stays holds on to the folder, so it has to end before that. -/
private def Job.clear (job : Job) : IO Unit := do
  if ← job.output.pathExists then
    Sandbox.cleanUp job.output
    IO.FS.removeDirAll job.output
  Store.Disk.remove job.made

/-! ## Files that the project has as well -/

/-- What a text has in environments `filecontents`, each with the name of its file. -/
private def enclosedIn (text jobname : String) : List (String × String) :=
  ((text.splitOn "\\begin{filecontents").drop 1).filterMap fun piece => do
    let rest := (← (piece.dropPrefix "*").copy.dropPrefix? "}").trimAsciiStart
    let rest := if rest.startsWith "[" then ((rest.dropWhile (· != ']')).drop 1).trimAsciiStart else rest
    let name := (((← rest.dropPrefix? "{").takeWhile (· != '}')).copy.replace "\\jobname" jobname).replace "\"" ""
    let name := (name.dropPrefix "./").copy
    let name := if (FilePath.mk name).extension.isNone then s!"{name}.tex" else name
    return (name, (piece.splitOn "\\end{filecontents").headD "")

/-- What a project has under each name, as a hash: the file with this path, and what a document has for it in `filecontents`. -/
private def originalsIn (sources : Array Source) (jobname : String) : Std.HashMap String UInt64 :=
  sources.foldl (init := ∅) fun originals { path, content, .. } =>
    let own : List (String × UInt64) := match content with
      | .text text => (path, hash text) :: (enclosedIn text jobname).map fun (name, enclosed) => (name, hash enclosed)
      | .file place => [(path, hash place.toString)]
    own.foldl (init := originals) fun originals (name, state) =>
      originals.alter name fun state? => some (state?.elim state (mixHash · state))

/-- The lines for `hidden` as they are now. -/
private def Job.hiddenNow (job : Job) : IO (Array String) := do
  let paths ← (← job.output.walkDir).filterM fun path => return !(← path.isDir)
  return paths.filterMap fun path =>
    let name := (path.toString.drop (job.output.toString.length + 1)).copy
    job.originals[name]?.map fun state => s!"{state} {name}"

/-- Removes what programs have written once in place of a file that the project has changed since the last compile. In a usual
folder, the two would be one file, and it would be as whoever wrote it last has left it. LaTeX does not write a file again that
it has from `filecontents`, so that goes, too, if the document has another text for it now. -/
private def Job.makeWay (job : Job) : IO Unit := do
  let before ← if ← job.hidden.pathExists then IO.FS.lines job.hidden else pure #[]
  let now ← job.hiddenNow
  for line in before.filter (!now.contains ·) ++ now.filter (!before.contains ·) do
    if let some path ← job.written? ((line.dropWhile (· != ' ')).drop 1).copy then IO.FS.removeFile path

/-! ## What other programs make for the next pass -/

/-- Something that a program makes for the next pass, out of a file that LaTeX has written for it. All names are those of files
in the output folder. -/
private structure Rule where
  making : Collab.Product
  program : FilePath
  arguments : Array String
  source : String
  /-- What the source asks for. -/
  request : ByteArray
  /-- What is in the other files of the project that the program may read, as a hash. -/
  others : ByteArray
  product : String
  log : String

/-- A hash of what is in some files, and of where they are. -/
private def hashOf (files : Array FilePath) : IO ByteArray := do
  let mut state := .empty
  for file in files do
    if let some path ← Compiler.written? file then
      state := state ++ path.toString.toUTF8 ++ Store.sha256 (← IO.FS.readBinFile path)
  return Store.sha256 state

/-- The lines of an auxiliary file with one of these commands, each as the command and its arguments. -/
private def Job.commandsIn (job : Job) (name : String) (commands : List String) : IO (Array (String × List String)) := do
  let some path ← job.written? name | return #[]
  let lines := (String.fromUTF8Lossy (← IO.FS.readBinFile path)).split '\n'
  return lines.fold (init := #[]) fun found line =>
    let command? := do
      let command ← commands.find? fun command => line.startsWith s!"\\{command}\{"
      let arguments ← (line.drop (command.length + 2)).copy.dropSuffix? "}"
      return (command, arguments.copy.splitOn "}{")
    command?.elim found found.push

/-- All files of the project, and those that programs wrote for it. -/
private def Job.files (job : Job) : IO (Array FilePath) :=
  return ((← job.input.path.walkDir) ++ (← job.output.walkDir)).qsort (·.toString < ·.toString)

private def databases (files : Array FilePath) : Array FilePath :=
  files.filter (·.extension == some "bib")

/-- What an auxiliary file asks BibTeX for. Each file that the document has through `\include` has one of its own. -/
private def Job.requests (job : Job) (auxiliary : String) : IO (Array (String × List String)) := do
  let within (name : String) := job.commandsIn name ["citation", "bibstyle", "bibdata", "@input"]
  let own ← within auxiliary
  let included ← own.flatMapM fun (command, arguments) =>
    if command == "@input" then within (arguments.headD "") else return #[]
  return own ++ included

/-- Whether the project itself has a file that LaTeX or another program writes as well, such as a finished bibliography. -/
private def Job.brings (job : Job) (name : String) : IO Bool :=
  let places := ((FilePath.mk job.root).parent.map (· / name)).toList ++ [FilePath.mk name]
  places.anyM fun place => (job.input.path / place).pathExists

/-- Whether a paper brings a bibliography finished and none of the databases for it, as many do. It keeps that. Some packages, such
as `revtex4-2`, have LaTeX write another database, but it has no references. -/
private def Job.isFinished (job : Job) (files : Array FilePath) (name : String) : IO Bool := do
  unless ← job.brings s!"{name}.bbl" do return false
  let (own, written) := (databases files).partition (·.toString.startsWith s!"{job.input.path}/")
  let isIn (files : Array FilePath) (database : String) : Bool :=
    let name := (FilePath.mk (database.dropSuffix ".bib").copy).fileName.getD ""
    files.any fun path => (path.fileStem.getD "").toLower == name.toLower
  let asked := (← job.requests s!"{name}.aux").flatMap fun (command, arguments) =>
    if command == "bibdata" then ((arguments.headD "").splitOn ",").toArray else #[]
  return own.isEmpty && written.isEmpty || !asked.any (isIn own) && asked.any (!isIn written ·)

/-- Where the last pass has looked for files of the project, if it says that. -/
private def Job.sought? (job : Job) : IO (Option (Std.HashSet String)) :=
  return (← (← job.written? (job.file "sought")).mapM IO.FS.lines).map (.ofArray ·)

/-- The bibliographies that the document looks for, if they are to be made. With packages such as `chapterbib`, `bibunits` and
`multibib` it has several, and what each of them is made from is in an auxiliary file with the same name. -/
private def Job.bibliographies (job : Job) (files : Array FilePath) (written : Array String) : IO (Array Rule) := do
  let { compiler, root, settings, .. } := job
  let rule (name extension : String) (program : FilePath) (options : Array String) (request others : ByteArray) : Rule := {
    making := .bibliography, program, source := s!"{name}.{extension}", request, others
    product := s!"{name}.bbl", log := s!"{name}.blg"
    -- Databases can be beside the root file, too, so the program needs to know where that is.
    arguments := options.push ((FilePath.mk root).withExtension "").toString }
  -- The package `biblatex` writes this, unless it is set to use BibTeX.
  let control := job.file "bcf"
  if written.contains control then
    if let some path ← job.written? control then
      let name := (control.dropSuffix ".bcf").copy
      if ← job.isFinished files name then return #[]
      return #[rule name "bcf" compiler.leanbiber settings.forBiber (← IO.FS.readBinFile path) (← hashOf (databases files))]
  let sought ← job.sought?
  let requests ← written.filterMapM fun auxiliary => do
    let some name := auxiliary.dropSuffix? ".aux" | return none
    unless sought.all (Tex.Project.isSought · s!"{name}.bbl") do return none
    let requests ← job.requests auxiliary
    unless requests.any (·.1 == "bibdata") && !(← job.isFinished files name.copy) do return none
    return some (name.copy, requests)
  if requests.isEmpty then return #[]
  let others ← hashOf (databases files ++ files.filter (·.extension == some "bst"))
  return requests.map fun (name, requests) =>
    rule name "aux" compiler.leanbib (settings.forBibtex ++ #["--aux", name]) (toString requests).toUTF8 others

/-- The glossaries, the nomenclature and the indexes, if a pass has written what they are made from. -/
private def Job.indexes (job : Job) (files : Array FilePath) (written : Array String) : IO (Array Rule) := do
  let styles := files.filter fun path => path.extension == some "ist" || path.extension == some "mst"
  let others ← hashOf styles
  let rule? (making : Collab.Product) (source product log : String) (options : List String) : IO (Option Rule) := do
    unless written.contains source do return none
    let some path ← job.written? source | return none
    let request ← IO.FS.readBinFile path
    -- If there are no entries any more, those from before have to go.
    if request.isEmpty && (← job.written? product).isNone then return none
    let arguments := (options ++ ["-t", log, "-o", product, source]).toArray
    return some {
      making, program := job.compiler.leanindex, arguments, source, request, others, product, log }
  -- The package `glossaries` says in the auxiliary file what it needs. If the job's name has a space, there are quotation marks
  -- around it in the name of the style.
  let commands ← job.commandsIn (job.file "aux") ["@newglossary", "@istfilename", "@glsorder"]
  let glossaryStyle := (((commands.toList.lookup "@istfilename").bind (·.head?)).getD "").replace "\"" ""
  let options := ["-s", glossaryStyle] ++ if commands.contains ("@glsorder", ["letter"]) then ["-l"] else []
  let glossaries ← commands.filterMapM fun
    | ("@newglossary", [_, log, product, source]) =>
      if glossaryStyle.endsWith ".ist" then
        rule? .glossary (job.file source) (job.file product) (job.file log) options
      else return none
    | _ => return none
  let nomenclature ← rule? .nomenclature (job.file "nlo") (job.file "nls") (job.file "nlg") ["-s", "nomencl.ist"]
  let { conversions, makeindex?, .. } := job.settings
  let conversions ← conversions.toArray.flatMapM fun { source := extension, product, call } => do
    let some options := call.options? | return #[]
    written.filterMapM fun source => do
      let some name := source.dropSuffix? s!".{extension}" | return none
      rule? (if product == "nls" then .nomenclature else .glossary) source s!"{name}.{product}" s!"{name}.{product}.ilg"
        (options.map (·.replace "%B" name.copy))
  -- LaTeX does not say which style is for the index. As in Overleaf, it is the first one that the project has.
  let indexStyle? := styles.find? fun path => path.parent == some job.input.path && path.extension == some "ist" &&
    ![glossaryStyle, "nomencl.ist"].any (path.fileName == some ·)
  let indexOptions := (makeindex?.bind (·.options?)).getD ((indexStyle?.bind (·.fileName)).elim [] (["-s", ·]))
  let indexes ← written.filterMapM fun source => do
    -- The package `index` calls a second one `.adx`, for example, and expects it as `.and`.
    let some stem := source.dropSuffix? "dx" | return none
    let name := ((FilePath.mk source).withExtension "").toString
    rule? .index source s!"{stem}nd" s!"{stem}lg" (indexOptions.map (·.replace "%B" name))
  -- What the project says comes first. A glossary can have the file names of a nomenclature.
  return (conversions ++ glossaries ++ nomenclature.toArray ++ indexes).foldl (init := #[]) fun rules rule =>
    if rules.any (·.product == rule.product) then rules else rules.push rule

/-- Everything that other programs have to make after a pass that has written some files. -/
private def Job.rules (job : Job) (written : Array String) : IO (Array Rule) := do
  let files ← job.files
  -- The browser client takes everything after the heading of BibTeX for its log.
  let rules := (← job.indexes files written) ++ (← job.bibliographies files written)
  rules.filterM (·.program.pathExists)

/-- A hash of everything that the program reads for a rule, and of what it has made. That goes for its log, too: after a mistake
that is mended by now, there can be another one beside the same product. -/
private def Job.stateOf (job : Job) (rule : Rule) : IO String := do
  let made ← hashOf #[job.output / rule.product, job.output / rule.log]
  return Store.toHex (Store.sha256 ((toString rule.arguments).toUTF8 ++ Store.sha256 rule.request ++ rule.others ++ made))

/-- The files of the project, as LaTeX and the other programs find them. -/
private def Job.fileAccess (job : Job) : IO Tex.FileAccess :=
  { input := job.input.path.toString, output := job.output.toString, root := job.root, trees := {} : Tex.Project }.access

/-- Where in the project a file is that a program calls by this name. -/
private def pathIn (files : Tex.FileAccess) (name : String) : IO String := do
  let path ← files.path name
  return if path.startsWith "/" then name else path

private def readDatabases (files : Tex.FileAccess) (names : List String) : IO (List Databases.Database) :=
  names.mapM fun name => return .ofText name (← pathIn files name) (.fromUTF8Lossy ((← files.read name).getD .empty))

/-- Adds to the log of a program where in the project the entries are that it complains about. -/
private def Job.explainEntries (job : Job) (rule : Rule) (log : String) : IO String := do
  let files ← job.fileAccess
  let read (name : String) : IO ByteArray := return (← files.read name).getD .empty
  let notes : IO String := return .fromUTF8Lossy (← read (job.file "origins"))
  if rule.making == .bibliography then
    let missing := Databases.missingIn log
    let cited ← if missing.isEmpty then pure ∅ else Citations.find missing (← notes) read
    return Databases.explain (← Databases.withPaths log (pathIn files)) (← readDatabases files (Databases.readFor log)) (cited[·]?)
  unless Origins.hasComplaints log do return log
  let origins := Origins.find (← notes) rule.source
  let mut sources := ∅
  for { source, .. } in origins do
    unless sources.contains source do sources := sources.insert source (Origins.linesOf (← read source))
  return Origins.explain log rule.request origins sources

/-- Runs the program of a rule, unless its product is up to date, or LaTeX has made that itself, as the package `imakeidx` lets
it do. The log is there in any case. -/
private def Job.apply (job : Job) (rule : Rule) (written : Array String) : IO Run := do
  let known ← if ← job.made.pathExists then IO.FS.lines job.made else pure #[]
  let isMade := written.contains rule.product || known.contains s!"{← job.stateOf rule} {rule.product}"
  job.progress.modify ({ · with making := if isMade then none else some rule.making })
  let product : IO (Option ByteArray) := do (← job.written? rule.product).mapM IO.FS.readBinFile
  let last ← product
  let run ← if isMade then pure { ending := .exited 0, log := ← job.readLog rule.log, isWhole := true }
    else job.run rule.program rule.log rule.arguments
  if !isMade && run.ending == .exited 0 then
    let others := known.filter fun line => !line.endsWith s!" {rule.product}"
    Store.Disk.write job.made ("\n".intercalate (others.push s!"{← job.stateOf rule} {rule.product}").toList).toUTF8
  -- BibTeX passes over all databases after one that is missing. The bibliography that a paper brings is better than that, and if it
  -- brings none, that is better than an empty one.
  if run.log.contains "\nI found no database files" ||
      run.log.contains "\nI couldn't open database file " && (← job.brings rule.product) then
    Store.Disk.remove (job.output / rule.product)
  else if run.ending != .exited 0 && (← product).all (·.isEmpty) then
    -- Someone may be typing in a database. Until it can be read again, the last bibliography stays, or the one of the project.
    Store.Disk.remove (job.output / rule.product)
    if let some last := last then Store.Disk.write (job.output / rule.product) last
  return { run with log := ← job.explainEntries rule run.log }

/-- When each file in the output folder was last written. -/
private def Job.times (job : Job) : IO (Std.HashMap String IO.FS.SystemTime) := do
  let mut times := ∅
  for path in ← job.output.walkDir do
    times := times.insert (path.toString.drop (job.output.toString.length + 1)).copy (← path.metadata).modified
  return times

/-! ## Compiling -/

private def maxPasses : Nat := 5

/-- How many megabytes an engine may have for what is different in the states that it can go back to. -/
private def statesMemory : Nat := 100

/-- The engine that stays for this document, if there is room for one. -/
private def Job.engine? (job : Job) : IO (Option Engine) := do
  let { engines := some engines, leantex, format, packages, limits, .. } := job.compiler | return none
  -- What the two tell each other has no way to write any other name.
  unless Tex.Line.fits job.root do return none
  let (access, inputs) ← job.access leantex (stays := true)
  let format ← IO.FS.realPath format
  let modified (path : FilePath) : IO String := return toString (repr (← path.metadata).modified)
  let inputs := inputs ++ job.options
  let today := ((← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt + job.utcOffset * 60) / (24 * 60 * 60)
  let args := #["--stay", "--same", "--seconds", toString limits.seconds, "--states", toString statesMemory] ++ inputs ++
    #["--format", format.toString, "--utc-offset", toString job.utcOffset, "--sources", job.root]
  let version := "\n".intercalate <| (inputs ++ #[
    job.root, toString limits.seconds, format.toString, ← modified format, ← modified leantex, toString today]).toList
  let packages ← packages.elim (pure 0) (·.count.get)
  engines.provide job.folder {
    tool := job.tool, access, limits, args, version, input := job.input, packages, product := job.file "pdf" }

/-- Has the engine that stays make a pass. If it breaks, there is no result. -/
private def Job.order (job : Job) (engine : Engine) : IO (Option Run) := do
  let some engines := job.compiler.engines | return none
  let began ← job.time
  for (name, answer) in ← engine.missed.get do job.missed.modify (·.note name answer)
  let answer (name : String) : BaseIO Bool := do
    let asked ← IO.monoMsNow
    job.isWaiting.set true
    let answer ← job.answer name
    engine.missed.modify (·.note name answer)
    let isInstalled := answer == .installed
    if let some packages := job.compiler.packages then
      if isInstalled then engine.packages.set (← packages.count.get)
    let answered ← IO.monoMsNow
    job.deadline.modify (· + (answered - asked))
    job.isWaiting.set false
    return isInstalled
  let hear (pages : Nat) : BaseIO Unit := job.progress.modify ({ · with pages })
  let goesOn : BaseIO Bool := do
    -- The engine keeps to the same limit, and then it still says how far it has come.
    let isLate := !(← job.isWaiting.get) && (← job.deadline.get) + 2000 < (← IO.monoMsNow)
    return !isLate && (← job.goesOn)
  Store.Disk.remove (job.output / job.file "log")
  let number ← engines.next
  let run (ending : Sandbox.Ending) (log : String) (written : Array String := #[]) : IO (Option Run) :=
    return some { ending, log, isWhole := ending.isExit, time := (← job.time) - began, pass := number, written }
  match ← engine.finish number job.output { answer, hear, see := job.see } goesOn with
  | .broken => return none
  | .stopped => run (if (← job.need) == .nothing then .stopped else .tooSlow) ""
  | .done code printed written =>
    let log ← job.readLog (job.file "log")
    run (if code == 124 then .tooSlow else .exited code) (if log.isEmpty then .fromUTF8Lossy printed else log) written

/-- Goes through the document once. -/
private def Job.runPass (job : Job) : IO Run := do
  job.progress.modify fun { pass, pages, .. } =>
    { pass := pass + 1, pages := 0, whole := if pass = 0 then none else some pages, making := none }
  for extension in ["pdf", "sources", "sought"] do Store.Disk.remove (job.output / job.file extension)
  let run ← match ← (← job.engine?).bindM job.order with
    | some run => pure run
    | none =>
      let times ← job.times
      let run ← job.run job.compiler.leantex (job.file "log") <| job.options ++ #["--progress", "--format",
        (← IO.FS.realPath job.compiler.format).toString, "--utc-offset", toString job.utcOffset, "--sources", job.root]
      let written := (← job.times).toArray.filterMap fun (name, time) =>
        if times[name]? == some time then none else some name
      pure { run with written }
  -- After an error that TeX cannot get past, there is no PDF.
  let made? ← job.written? (job.file "pdf")
  if let some made := made? then
    if ← isPdf made then
      job.pdf.set (← job.keep made (← (← job.written? (job.file "sources")).mapM IO.FS.readBinFile))
    else if run.ending.isExit then throw (Store.Disk.cutOff made)
  return { run with
    isWhole := run.ending == .exited 0 || run.ending.isExit && made?.isSome
    written := run.written.qsort (· < ·) }

/-- Adds the logs of the pictures that a pass could not make a PDF of. Its own log only says that it could not. -/
private def Job.explainPictures (job : Job) (last : Run) : IO Run := do
  let logs ← (last.written.filter fun name => name.endsWith ".log" && name != job.file "log").mapM job.readLog
  let failed := logs.filter fun log => (log.split '\n').any (·.startsWith "! ")
  return { last with log := "\n".intercalate (last.log :: failed.toList) }

/-- If a pass complains about a bibliography that the server has made, this adds to its log where in the databases those lines come
from. -/
private def Job.explainBibliographies (job : Job) (last : Run) : IO Run := do
  let places := (Web.TexLog.problems last.log).toList.filterMap fun { file, line, excerpt, .. } => do
    return (← file.filter (·.endsWith ".bbl"), line.getD 0, excerpt)
  let mut origins := #[]
  for name in (places.map (·.1)).eraseDups do
    if let some path ← job.written? name then
      let items := Databases.itemsIn (.fromUTF8Lossy (← IO.FS.readBinFile path))
      let databases ← readDatabases (← job.fileAccess) (Databases.readIn (← job.readLog s!"{name.dropSuffix ".bbl"}.blg"))
      for (_, line, passage) in (places.filter (·.1 == name)).eraseDupsBy (·.2.1 == ·.2.1) do
        origins := origins.push (Web.TexLog.originLine name line (Databases.origin? databases items line passage))
  if origins.isEmpty then return last
  return { last with log := "\n".intercalate (last.log :: Web.TexLog.originsStart :: origins.toList ++ [""]) }

/-- Makes what the document needs for its next pass, and adds to the log of the last one what the programs for that said. -/
private def Job.prepareNext (job : Job) (last : Run) : IO Run := do
  let mut last := last
  let mut heading := ""
  for rule in ← job.rules last.written do
    let made ← job.apply rule last.written
    let log := if heading.isEmpty then made.log else (made.log.dropPrefix heading).copy
    last := { last with log := s!"{last.log}\n{log}" }
    unless made.isWhole do return { last with ending := made.ending, isWhole := false }
    -- The browser client takes everything after the last heading of BibTeX for its log. So all of its runs share one.
    if rule.program == job.compiler.leanbib then heading := (made.log.takeWhile (· != '\n')).copy ++ "\n"
  return last

/-- The engine that the log of a pass asks for, if it is one of the others. -/
private def Job.wanted? (job : Job) (last : Run) : Option Latex.Engine :=
  if job.others.isEmpty then none else Latex.Engine.wantedIn? (unbroken last.log) job.others job.originals.keysArray

/-- Typesets the project until nothing changes from one pass to the next, or until no other pass is wanted. If an auxiliary
file of an earlier version causes errors, they are gone by then. Returns the last pass, and whether nothing changes. -/
private def Job.runPasses (job : Job) : IO (Run × Bool) := do
  let mut before ← job.auxiliaryFiles
  let isDraft := before.isEmpty
  let mut last : Run := { ending := .tooSlow, log := "", isWhole := false }
  let mut isSettled := true
  for _ in [0:maxPasses] do
    last ← job.explainBibliographies (← job.explainPictures (← job.runPass))
    -- The next pass would not get further either.
    unless last.isWhole && (job.wanted? last).isNone do break
    if let some pdf ← job.pdf.get then job.tell (.pages pdf (← job.progress.get).pages isDraft (flawsIn last.log) last.pass)
    last ← job.prepareNext last
    unless last.isWhole do break
    let after ← job.auxiliaryFiles
    -- A pass that makes a picture also reads what belongs to it.
    let read (files : AuxiliaryFiles) : AuxiliaryFiles := files.filter (!isOfPicture ·.1)
    if read after == read before then break
    before := after
    if (← job.need) == .thisPass then
      isSettled := false
      break
  if last.ending == .stopped then job.restore before
  return (last, isSettled)

private def describe (limits : Sandbox.Limits) : Sandbox.Ending → Option String
  | .exited _ | .stopped => none
  | .tooSlow => some s!"Stopped after {limits.seconds} seconds."
  | .tooMuchMemory => some s!"Stopped because it used more than {limits.memory / 1048576} MB of memory."
  | .tooMuchOutput => some s!"Stopped because it printed more than {limits.output / 1024} KB."
  | .tooManyFiles => some s!"Stopped because it wrote more than {limits.files / 1048576} MB."

/-- What to tell people about files that the log says are missing, after a pass that has `sought` its files in some places. For a figure or
a chapter, the log says enough. -/
private def explain (log : String) (sought : Option (Std.HashSet String)) (missed : Packages.Missed) : Array String :=
  let log := unbroken log
  missed.filterMap fun (name, answer) => do
    -- Without these, some text looks wrong. The log only names the fonts then.
    let isOutlines := ["pfb", "enc"].any ((name : FilePath).extension == some ·)
    guard (if isOutlines then sought.all (Tex.Project.isSought · name) else Web.MissingFile.isMissedIn log name)
    match answer with
    | .installed => none
    | .unknown =>
      guard (Packages.isEssential name)
      return Web.MissingFile.unknown name
    | .failed reason => return Web.MissingFile.failed name reason

/-- What to tell people whose paper brings a bibliography that the package `biblatex` finds nothing in. -/
private def explainVersion (log : String) : Option String := do
  guard ((unbroken log).contains "' is wrong format version")
  return "This paper brings a .bbl file for another version of biblatex. Upload the .bib files that it was made from, and a new \
    one is made."

/-- What to tell people whose document wants its glossaries from a program that is not here. -/
private def Job.explainXindy (job : Job) : IO (Option String) := do
  let styles ← job.commandsIn (job.file "aux") ["@istfilename"]
  unless styles.any fun (_, names) => names.any (·.endsWith ".xdy") do return none
  return "This server has no xindy. Without the option `xindy`, the package `glossaries` uses makeindex."

/-- How many minutes the clock of this computer is ahead of UTC. -/
private def localOffset : BaseIO Int := do
  let .ok now ← Std.Time.DateTime.now.toBaseIO | return 0
  return now.offset.second.val / 60

/-- The extensions of what the other programs read. LaTeX does not look for these files itself. -/
private def otherKinds : List String := [".bib", ".bst", ".ist", ".mst"]

/-- Whether the file at a path of the project can matter to a document that has `sought` its files in some places. -/
def isRead (sought : Option (Std.HashSet String)) (path : String) : Bool :=
  sought.all (Tex.Project.isSought · path) || otherKinds.any (path.toLower.endsWith ·) || Settings.isAt path

/-- Worded like a warning of LaTeX's, so that the browser client lists it. -/
private def noLuaLaTeX : String :=
  "leantex Warning: This document is for LuaLaTeX, which this server does not have. XeLaTeX has set it instead."

/-- As `compileAlone`, but with LaTeX as it is in `format` for an `engine`. The log can ask for one of the `others`, and then nothing comes
of this. -/
private def typeset (compiler : Compiler) (folder : FilePath) (sources : Array Source) (root : String)
    (settings : Settings) (engine : Latex.Engine)
    (keep : FilePath → Option ByteArray → IO FilePath) (tell : News → BaseIO Unit) (see : Engine.Page → BaseIO Unit)
    (utcOffset : Option Int) (need : BaseIO Need) (startsOver : Bool) (others : List Latex.Engine) : IO Result := do
  let some tool := compiler.sandbox | return .failed "This server has no sandbox to compile in."
  let sources ← renewBibliographies compiler sources
  unless ← compiler.leantex.pathExists do return .failed "This server has no TeX engine."
  unless ← compiler.format.pathExists do return .failed "This server has no LaTeX yet. It downloads it when it is started again and has a network."
  let began ← IO.monoMsNow
  -- The one that is there may turn out to be of no use, but it holds on to its folder until then.
  let input ← match ← compiler.engines.bindM (·.find? folder) with
    | some engine => pure engine.input
    | none => InputFolder.make (folder / "input")
  let job : Job := {
    compiler, tool, root, settings, tell, see, need, began, keep, folder, input, others
    options := settings.forTex ++ if engine == .latex then #["--dvi"] else #[]
    originals := originalsIn sources ((FilePath.mk root).fileStem.getD root), hidden := folder / "hidden"
    pdf := ← IO.mkRef none
    progress := ← IO.mkRef { pass := 0, pages := 0, whole := none, making := none }
    told := ← IO.mkRef (began + Job.quietTimes.1, none)
    deadline := ← IO.mkRef (began + compiler.limits.seconds * 1000)
    isWaiting := ← IO.mkRef false
    missed := ← IO.mkRef #[]
    output := folder / "output", made := folder / "made"
    utcOffset := ← match (← settings.utcOffset?) <|> utcOffset with
      | some minutes => pure minutes
      | none => localOffset }
  let makeFolders (output : FilePath) : IO Unit := do
    IO.FS.createDirAll output
    -- `\include` writes an auxiliary file beside each file it reads, in the output folder.
    for { path, .. } in sources do (FilePath.parent path).forM fun folder => IO.FS.createDirAll (output / folder)
  makeFolders job.output
  -- The last compile may have ended together with the server.
  Sandbox.cleanUp job.output
  if startsOver then
    compiler.engines.forM (·.dismissIn folder)
    job.clear
    makeFolders job.output
  let made := (← job.times).fold (init := 0) fun last _ time => max last time.sec
  match ← job.engine? with
  | some engine => engine.refill sources made
  | none => job.input.fill sources made
  job.makeWay
  -- What was made while the project had databases would hide the finished bibliographies that it brings now.
  let files ← job.files
  for file in files do
    let some name := (file.toString.dropPrefix? s!"{job.output}/").bind (·.dropSuffix? ".bbl") | continue
    if ← job.isFinished files name.copy then Store.Disk.remove file
  let left ← job.auxiliaryFiles
  let mut (last, isSettled) ← job.runPasses
  let wanted := job.wanted? last
  if wanted.isSome then return { succeeded := false, log := last.log, pdf := none, wanted }
  let isBroken := !last.isWhole && last.ending != .tooSlow && last.ending != .stopped
  if isBroken && left.any (!isOfPicture ·.1) && (← need) == .everything then
    -- The cause may be an auxiliary file from an earlier version of the project. More often, someone is in the middle of a
    -- command. So this has a folder of its own, and the engine that stays can go on with its pages. It ends once the text
    -- changes.
    job.restore left
    let apart : Job := { job with
      compiler.engines := none, output := folder / "again", made := folder / "made-again"
      need := return if (← need) == .everything then .everything else .nothing }
    apart.clear
    makeFolders apart.output
    job.linkPictures apart.output
    let again ← apart.runPasses
    -- If that was not it, the first log is the better one. The second complains about every reference as well.
    if again.1.isWhole then
      (last, isSettled) := again
      compiler.engines.forM (·.dismissIn folder)
      job.clear
      IO.FS.rename apart.output job.output
      if ← apart.made.pathExists then IO.FS.rename apart.made job.made
    else apart.clear
  Store.Disk.write job.hidden ("\n".intercalate (← job.hiddenNow).toList).toUTF8
  if last.ending == .stopped then return { succeeded := false, log := last.log, pdf := none }
  let commands ← (← job.written? (job.file "commands")).mapM IO.FS.readBinFile
  -- What a pass has not finished is of no use for the next one. If it was too much for the server, nothing is certain to be.
  unless last.isWhole do
    job.restore (if last.ending.isExit then left else #[])
    Store.Disk.remove (job.output / job.file "commands")
  let sought ← job.sought?
  let missed ← job.missed.get
  let reasons := (describe compiler.limits last.ending).toArray ++ explain last.log sought missed ++
    (explainVersion last.log).toArray ++ (← job.explainXindy).toArray
  let log := "\n".intercalate <| (last.log :: reasons.toList.map errorLine).filter (!·.isEmpty)
  let warnings := (← settings.warnings engine (unbroken last.log) (← job.files)) ++
    if engine == .lualatex && settings.latexEngine? != some engine then #[noLuaLaTeX] else #[]
  -- After the log of BibTeX, the browser client would take these lines for a part of that.
  let log := String.join (warnings.toList.map (· ++ "\n\n")) ++ log
  return {
    succeeded := last.ending == .exited 0, log, pdf := ← job.pdf.get, commands, isSettled, flaws := flawsIn log
    sought, lacks := missed.any fun (_, answer) => answer matches .failed _
    passTime := last.time, time := ← job.time }

/-! ## Choosing the engine -/

/-- The engine of the last compile. This is kept beside the files that it made. -/
private structure LastEngine where
  engine : Latex.Engine := .pdflatex
  /-- What the document loaded when the log of another engine asked for this one, if it did. -/
  loaded : Option (Array String) := none

private def LastEngine.write (last : LastEngine) (file : FilePath) : IO Unit :=
  let loaded := last.loaded.map fun loaded => ",".intercalate loaded.toList
  Store.Disk.write file (String.join ((last.engine.name :: loaded.toList).map (s!"{·}\n"))).toUTF8

private def LastEngine.read (file : FilePath) : IO LastEngine := do
  unless ← file.pathExists do return {}
  let lines ← IO.FS.lines file
  let names (line : String) : Array String := (line.splitOn ",").toArray.filter (!·.isEmpty)
  return { engine := (lines[0]?.bind Latex.Engine.named?).getD .pdflatex, loaded := lines[1]?.map names }

private def choose (sources : Array Source) (root : String) (settings : Settings) : Latex.Engine.Choice :=
  let texts := sources.foldl (init := (∅ : Std.HashMap String String)) fun texts { path, content, .. } =>
    if let .text text := content then texts.insert path text else texts
  Latex.Engine.choose (texts[·]?) root settings.latexEngine?

/-- The files of a project with the answers that LuaLaTeX would give when they ask for it. There are none if they do not ask, or if
XeLaTeX cannot take its place because they run programs in Lua. -/
private def answered? (sources : Array Source) : Option (Array Source) := do
  let answers := sources.map fun source => match source.content with
    | .text text => { source with content := .text (Latex.Engine.answered text) }
    | .file _ => source
  let texts (sources : Array Source) : Array String := sources.filterMap fun { content, .. } =>
    if let .text text := content then some text else none
  guard (texts answers != texts sources && !(texts sources).any Latex.Engine.usesLua)
  return answers

/-- The format for an engine. XeLaTeX takes the place of LuaLaTeX, which is not here. -/
private def formatFor (compiler : Compiler) : Latex.Engine → FilePath
  | .pdflatex | .latex => compiler.format
  | .xelatex | .lualatex => compiler.xelatexFormat

private def noXeLaTeX : String :=
  "This document needs XeLaTeX, which this server could not build from its TeX Live."

/-- As `compile`, but without a look at other documents of the project that this one may refer to. -/
def compileAlone (compiler : Compiler) (folder : FilePath) (sources : Array Source) (root : String)
    (keep : FilePath → Option ByteArray → IO FilePath) (tell : News → BaseIO Unit) (see : Engine.Page → BaseIO Unit)
    (utcOffset : Option Int) (need : BaseIO Need) (startsOver : Bool := false) : IO Result := do
  let note := folder / "engine"
  let last ← LastEngine.read note
  let settings ← Settings.read sources root
  let choice := choose sources root settings
  let answered := Thunk.mk fun _ => answered? sources
  let run (next : LastEngine) (startsOver : Bool) : IO Result := do
    let format := compiler.formatFor next.engine
    unless format == compiler.format do
      IO.wait compiler.xelatexIsBuilt
      unless ← format.pathExists do return .failed noXeLaTeX
    let compiler := { compiler with format }
    IO.FS.createDirAll folder
    next.write note
    let (sources, others) : Array Source × List Latex.Engine := match next with
      -- XeLaTeX has already heard that the document insists on LuaLaTeX.
      | { engine := .lualatex, loaded := some _ } => (answered.get.getD sources, [])
      | { engine := .lualatex, .. } | { engine := .xelatex, .. } => (sources, if answered.get.isSome then [.lualatex] else [])
      | { engine, loaded } =>
        -- pdfLaTeX and LaTeX each show what the other one leaves out. The first choice keeps the document once it comes back to that.
        let rivals := if loaded.isSome && engine == choice.engine then [] else [.latex, .pdflatex].filter (· != engine)
        (sources, if choice.isAsked then [] else [.xelatex, .lualatex] ++ rivals)
    compiler.typeset folder sources root settings next.engine keep tell see utcOffset need startsOver others
  -- What a log has asked for holds as long as the document loads all that it loaded then.
  let isKnown := !startsOver && last.loaded.any (·.all choice.loaded.contains) &&
    if [.pdflatex, .latex].contains choice.engine then !choice.isAsked else last.engine == .lualatex
  let next := if isKnown then last else { engine := choice.engine }
  -- XeLaTeX can go on with what it has left in the place of LuaLaTeX.
  let isOther := next.engine != last.engine && ![next.engine, last.engine].all [.xelatex, .lualatex].contains
  let mut result ← run next (startsOver || isOther)
  -- The log of pdfLaTeX can ask for XeLaTeX or LaTeX, that of LaTeX for pdfLaTeX, and that of XeLaTeX for LuaLaTeX.
  for _ in [0:2] do
    let some engine := result.wanted | break
    result ← run { engine, loaded := choice.loaded } (startsOver := true)
  return result

end Compiler

end Net
