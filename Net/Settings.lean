import Latex.Engine
import Latex.Latexmkrc
import Net.InputFolder
import Std.Time

/-!
What the `latexmkrc` of a project means for a compile, and what to tell people about the parts of it that this server cannot do.
-/

namespace Net

open Latex (Latexmkrc)
open System (FilePath)

/-- The settings that a project brings for one of its documents. -/
structure Settings extends Latexmkrc where
  /-- What the file is called that says so. -/
  file : String := ""

namespace Settings

/-- Whether a file at a path of the project can have settings. -/
def isAt (path : String) : Bool := Latexmkrc.names.contains path

/-- Reads the settings of a project for the document that starts in one of its files. -/
def read (sources : Array Compiler.Source) (root : String) : IO Settings := do
  let some { path, content, .. } := Latexmkrc.names.findSome? fun name => sources.find? (·.path == name) | return {}
  let text ← match content with
    | .text text => pure text
    | .file path => String.fromUTF8Lossy <$> IO.FS.readBinFile path
  return { Latexmkrc.read text root (sources.toList.map (·.path)) with file := path }

/-- The engine that the settings name, if LaTeX runs with it here or another one takes its place. -/
def latexEngine? (settings : Settings) : Option Latex.Engine := settings.engine?.bind (Latex.Engine.named? ·.program)

private def search (folders : List String) : Array String := folders.toArray.flatMap (#["--search", ·])

/-- What `leantex` has to be told. -/
def forTex (settings : Settings) : Array String :=
  search settings.inputs ++ if settings.opening.isEmpty then #[] else #["--before", settings.opening]

/-- What `leanbib` has to be told. -/
def forBibtex (settings : Settings) : Array String :=
  search (settings.databases ++ settings.styles) ++ settings.minCrossrefs?.elim #[] (#["--min-crossrefs", toString ·])

/-- What `leanbiber` has to be told. -/
def forBiber (settings : Settings) : Array String :=
  search settings.databases ++ settings.sortLocale?.elim #[] (#["--sortlocale", ·])

/-! ## The clock -/

/-- The zone that has another name now. Some systems only have the old names in a list. -/
private def renamed? (zone : String) : IO (Option String) := do
  let .ok list ← (IO.FS.readFile "/usr/share/zoneinfo/tzdata.zi").toBaseIO | return none
  return (list.splitOn "\n").findSome? fun line =>
    match line.splitOn " " with
    | ["L", present, old] => if old == zone then some present else none
    | _ => none

/-- How many minutes the clock is ahead of UTC now in the time zone of the settings, if this computer knows that. -/
def utcOffset? (settings : Settings) : IO (Option Int) := do
  let some (zone, _) := settings.timeZone? | return none
  -- The name is one of a file.
  unless zone.all fun (c : Char) => c.isAlphanum || "/_+-".contains c do return none
  let rules ← match ← (Std.Time.Database.defaultGetZoneRules zone).toBaseIO with
    | .ok rules => pure rules
    | .error _ =>
      let some zone ← renamed? zone | return none
      let .ok rules ← (Std.Time.Database.defaultGetZoneRules zone).toBaseIO | return none
      pure rules
  return some ((rules.timezoneAt (← Std.Time.Timestamp.now)).toSeconds.val / 60)

/-! ## What is left out -/

/-- Lines for the log about what the settings ask for and this server does not do, worded like the warnings of LaTeX. The document
is set for an `engine`. `files` are those of the project and those that programs wrote for it. -/
def warnings (settings : Settings) (engine : Latex.Engine) (log : String) (files : Array FilePath) : IO (Array String) := do
  let mut found := settings.left.toArray
  if let some { program, line, .. } := settings.engine? then
    let isMissing := settings.latexEngine?.all fun named => named == .lualatex && named == engine
    if isMissing then
      let present := if engine == .lualatex then Latex.Engine.xelatex else engine
      found := found.push (line, s!"This server has no `{program}`, so {present.title} sets the document")
  if let some (zone, line) := settings.timeZone? then
    if (← settings.utcOffset?).isNone then found := found.push (line, s!"This server does not know the time zone `{zone}`")
  if let some { program, line, .. } := settings.makeindex? then
    if program != "makeindex" && log.contains "Writing index file " then
      found := found.push (line, s!"This server has no `{program}`, so makeindex sorts the index, maybe in another order")
  for { source, product, call } in settings.conversions do
    -- The server compiles the documents itself that another one asks for labels.
    if source == "tex" && product == "aux" then continue
    let lacking? := files.find? fun path => call.options?.isNone && path.extension == some source &&
      isMissing (path.fileStem.getD "") product
    if let some path := lacking? then
      let what := s!"{path.fileStem.getD ""}.{product} from {path.fileName.getD ""}"
      let how := if call.program.isEmpty then "Nothing on this server makes" else s!"This server has no `{call.program}` to make"
      found := found.push (call.line, s!"{how} {what}")
  return (found.qsort (·.1 < ·.1)).map fun (line, message) => s!"{settings.file} Warning: {message} on input line {line}."
where
  /-- Whether the log says that a file is missing. -/
  isMissing (stem product : String) : Bool :=
    [stem, s!"{stem}.{product}"].any fun name =>
      [s!"`{name}' not found", s!"/{name}' not found", s!"File {name} not found", s!"No file {name}."].any (log.contains ·)

end Settings

end Net
