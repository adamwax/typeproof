import Biber.Encoding
import Biber.Glob
import Biber.Inheritance
import Biber.Lists
import Biber.Locale
import Biber.Output
import Biber.Related
import Tex.Files

/-!
# A run of the program

The control file says which files to read, which entries the document cites, and which lists it prints.
-/

namespace Biber

/-- What a run needs from its caller. -/
structure Env where
  /-- The name of the document, without an extension. -/
  job : String
  /-- The folder of the document in the project, with a slash at its end, or nothing if it is at the top. -/
  folder : String := ""
  files : Tex.FileAccess
  /-- Shows a line to the user. -/
  display : String → BaseIO Unit
  /-- The locale whose order everything follows, whatever the document says. -/
  sortLocale? : Option String := none

/-- What a run leaves. -/
structure Outcome where
  /-- What goes into the `.blg` file. -/
  log : String
  /-- What goes into the `.bbl` file. -/
  referenceList : ByteArray
  hasFailed : Bool

private structure RunState where
  text : String := ""
  start : Nat
  state : State := {}

private abbrev RunM := ReaderT Env (StateT RunState IO)

/-! ## The log -/

/-- Writes what was said since the last time. -/
private def flush : RunM Unit := do
  let { start, state, .. } ← get
  let lines := state.log.lines
  modify fun run => { run with state.log.lines := #[] }
  let now ← IO.monoMsNow
  for line in lines do
    (← read).display line
    modify fun run => { run with text := run.text ++ s!"[{now - start}] leanbiber> {line}\n" }

private def note (text : String) : RunM Unit := do
  modify fun run => { run with state.log := run.state.log.note text }
  flush

private def warn (text : String) : RunM Unit :=
  modify fun run => { run with state.log := run.state.log.warn text }

/-- Writes an error that ends the run. -/
private def fail {α : Type} (text : String) : RunM (Option α) := do
  modify fun run => { run with state.log := run.state.log.fail text }
  flush
  return none

/-- Does a part of the work on a section. Returns nothing if the run cannot go on. -/
private def perform {α : Type} (context : Context) (stage : Stage α) : RunM (Option α) := do
  let (result, state) := (stage.run context).run.run (← get).state
  modify ({ · with state })
  flush
  return result.toOption

/-! ## Files -/

/-- Finds the files of data sources. For a name without `.bib` that no file has, Biber asks `kpsewhich`, which takes it for the
name of a document. -/
private def findFiles (sources : Array DataSource) : RunM (Array DataSource) := do
  let { folder, files, .. } ← read
  /- Names count from the folder of the document. -/
  let ownFiles (ending : String) : IO (Array String) :=
    return (← files.ownFiles [ending]).filterMap fun path => (path.dropPrefix? folder).map (·.copy)
  let sources ← sources.flatMapM fun source => do
    let { name, isGlob, .. } := source
    unless isGlob do return #[source]
    note s!"Globbing data source '{name}'"
    let names := Glob.expand name (← ownFiles "")
    note s!"Globbed data source '{name}' to '{",".intercalate names}'"
    return names.toArray.map fun name => { source with name, file := name }
  sources.mapM fun source => do
    let { name, .. } := source
    if name.endsWith ".bib" || (← files.modified name).isSome then return source
    let document := s!"{name.dropPrefix "./"}.tex"
    return if (← ownFiles ".tex").contains document then { source with file := s!"./{document}" } else source

/-- Reads the text of a `.bib` file. A document in ASCII can have one in UTF-8. -/
private def readText (control : Control) (source : DataSource) (bytes : ByteArray) : RunM (Option String) := do
  let { file := name, encoding?, .. } := source
  let given := encoding?.getD (control.program.getD "input_encoding" "UTF-8")
  let isAscii := given == "ascii"
  let called := if isAscii then "UTF-8" else given
  let problem (text : String) : String := s!"Data file '{name}' cannot be read in encoding '{called}': {text}"
  let some encoding := Encoding.ofName? called | fail (problem s!"Unknown encoding '{called}'")
  match encoding.decode bytes with
  | .ok text =>
    if isAscii then note "Reading ascii input as UTF-8"
    return some text
  | .error text =>
    let start := (bytes.extract 0 2).toList
    let hint :=
      if start == [0xFF, 0xFE] || start == [0xFE, 0xFF] then "It is in UTF-16. Save it in UTF-8."
      else s!"If it is in Latin-1, say \\addbibresource[bibencoding=latin1]\{{name}}, or save it in UTF-8."
    fail (if encoding.isUnicode then s!"{problem text}. {hint}" else problem text)

/-- Reads a `.bib` file, unless another section has done so. Returns whether the run can go on. -/
private def readSource (context : Context) (source : DataSource) (seen : Library.Seen) : RunM (Option Library.Seen) := do
  let { file := name, .. } := source
  if (← get).state.sources.contains name then return some seen
  let some bytes ← (← read).files.read name | fail s!"Cannot find '{name}'!"
  if bytes.isEmpty then
    warn s!"Data source '{name}' is empty, ignoring"
    return some seen
  let some text ← readText context.control source bytes | return none
  let file := Bibtex.parse text
  if file.isBlank then
    warn s!"Data source '{name}' contains no BibTeX entries/macros, ignoring"
    return some seen
  note "LaTeX decoding ..."
  let path ← (← read).files.path name
  note s!"Found BibTeX data source '{if path.startsWith "/" then path else name}'"
  perform context (Library.addSource name file seen)

/-! ## Sections -/

/-- Reads the entries that a section cites. Returns the keys that no file has, or nothing if the run cannot go on. -/
private def readEntries (context : Context) : RunM (Option (Array String)) := do
  let { section_, .. } := context
  let mut missing := section_.citedKeys
  let mut seen : Library.Seen := {}
  for source in section_.sources do
    let { name, file, .. } := source
    note s!"Looking for bibtex file '{name}' for section {section_.number}"
    let isNew := !(← get).state.sources.contains file
    let some next ← readSource context source seen | return none
    seen := next
    if (← get).state.sources.contains file then
      let some rest ← perform context (Library.loadCited file missing isNew) | return none
      missing := rest
  return some missing

/-- Finds out everything about the entries of a section that does not depend on lists. -/
private def prepare (missing : Array String) : Stage Unit := do
  let { section_, .. } ← read
  Library.addSets
  let { keys, .. } ← get
  let made ← Library.madeKeys
  let listed := if section_.hasAll then keys else section_.citedKeys ++ made
  Library.loadNeeded (listed ++ section_.sets.map (·.key))
  Library.checkCited missing
  Related.copyAll
  Inheritance.resolveContainers
  Related.addMembers
  Related.markMembers
  Inheritance.addParents
  Inheritance.followCrossrefs
  Related.checkSets

private def makeList (context : Context) (dataList : DataList) : RunM (Option (Array Item)) := do
  let { control, section_ } := context
  let { state, .. } ← get
  let entries := state.keys.filterMap fun key => (state.entries[key]?).map fun entry => (entry, entry.isNocited || section_.isNocited key)
  if let some problem := Labels.missingTemplate? control dataList (entries.map (·.1)) then return ← fail problem
  let locale := Sorting.locale control (control.sortingTemplates.getD dataList.sortingTemplate default)
  note s!"Sorting list '{dataList.name}' of type '{dataList.type}' with template '{dataList.sortingTemplate}' and locale '{locale}'"
  if (Locale.tailoring? locale).isNone then note s!"No sort tailoring available for locale '{locale}'"
  let sorting : Sorting.Context := { control, dataList, widths := Sorting.widths state.entries, orders := Sorting.orders section_ state.keys, counts := section_.counts }
  let (items, unsortable) := Lists.items control dataList entries sorting
  for field in unsortable do warn s!"Field '{field}' in sorting template is not a sortable field"
  return some items

private def makeSection (context : Context) : RunM (Option Output.Section) := do
  let { control, section_ } := context
  modify fun run => { run with state := { run.state with
    entries := {}, keys := #[], hasKey := {}, usedAliases := {}, missing := #[], copied := {} } }
  note s!"Processing section {section_.number}"
  let context := { context with section_.sources := ← findFiles section_.sources }
  let some missing ← readEntries context | return none
  let some () ← perform context (prepare missing) | return none
  let mut lists := #[]
  for dataList in control.listsOf section_.number do
    let some items ← makeList context dataList | return none
    lists := lists.push (dataList, items)
  let { state, .. } ← get
  return some {
    number := section_.number
    keys := state.hasKey
    lists
    aliases := state.usedAliases.toArray.qsort (·.1 < ·.1)
    missing := state.missing.qsort (· < ·) }

/-! ## The run -/

/-- The encoding that an option of the control file names. -/
private def encodingFor (control : Control) (option : String) : RunM (Option Encoding) := do
  let name := control.program.getD option "UTF-8"
  let some encoding := Encoding.ofName? name | fail s!"Unknown encoding '{name}' for option '{option}'"
  return some encoding

/-- Makes the `.bbl` file. -/
private def writeSections (control : Control) (encoding : Encoding) (sections : Array Output.Section) : RunM ByteArray := do
  let { job, .. } ← read
  let name := control.program.getD "output_encoding" "UTF-8"
  let usesMacros := encoding.name == "ascii" && control.program["input_encoding"]? != some "ascii"
  note s!"Writing '{job}.bbl' with encoding '{if ["utf8", "utf-8"].contains name.toLower then "UTF-8" else name}'"
  if usesMacros then note "Converting UTF-8 to TeX macros on output to .bbl"
  let (bytes, lacking) := Output.file control { encoding, usesMacros } (← get).state.preambles sections
  for key in lacking do
    warn s!"The entry '{key}' has characters which cannot be encoded in '{name}'. Recoding problematic characters into macros."
  note s!"Output to {job}.bbl"
  return bytes

private def program (control? : Option ByteArray) : RunM (Option ByteArray) := do
  let { job, .. } ← read
  note "This is Biber 2.24 (leanbiber)"
  note s!"Logfile is '{job}.blg'"
  let some bytes := control?
    | fail s!"Cannot find control file '{job}.bcf'! - Did latex run successfully on your .tex file before you ran biber?"
  let some root := Xml.parse? bytes
    | fail s!"{job}.bcf is malformed, last biblatex run probably failed. Deleted {job}.bbl"
  note s!"Reading '{job}.bcf'"
  let some version := Control.version? root
    | fail s!"Error: Found biblatex control file version {root.value "version"}, expected version 3.11.\n\
        This means that your biber (2.24) and biblatex ({root.value "bltxversion"}) versions are incompatible.\n\
        See compat matrix in biblatex or biber PDF documentation."
  let control := Control.ofElement root version
  let control := (← read).sortLocale?.elim control control.inOrderOf
  if control.sections.all (·.sources.isEmpty) then
    warn "No data sources defined!"
    return some .empty
  for (number, count?) in control.citationGroups do
    note (match count? with
      | some count => s!"Found {count} citekeys in bib section {number}"
      | none => s!"Using all citekeys in bib section {number}")
  let some _ ← encodingFor control "input_encoding" | return none
  let some encoding ← encodingFor control "output_encoding" | return none
  if control.sections.all fun section_ => section_.citations.isEmpty && section_.sets.isEmpty then
    warn s!"The file '{job}.bcf' does not contain any citations!"
  let mut sections := #[]
  for section_ in control.sections do
    if section_.citations.isEmpty && section_.sets.isEmpty then continue
    let some result ← makeSection { control, section_ } | return none
    sections := sections.push result
  return some (← writeSections control encoding sections)

/-- Makes the reference list that a control file asks for. Without one, there is only a log. -/
def run (env : Env) (control? : Option ByteArray) : IO Outcome := do
  let (referenceList?, run) ← ((program control?).run env).run { start := ← IO.monoMsNow }
  let hasFailed := run.state.log.errorCount > 0
  let ((), run) ← (flush.run env).run { run with state.log := run.state.log.finish }
  return { log := run.text, referenceList := referenceList?.getD .empty, hasFailed }

end Biber
