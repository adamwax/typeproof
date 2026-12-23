import Bib.Scan
import Bib.Table

/-!
# Reading the auxiliary files (§109–§145)

LaTeX writes a file that says which keys the document cites, and which databases and style it names. Other files of the
same kind can be nested in it.
-/

namespace Bib

/-- §111. Reports an error in an auxiliary file, and skips the rest of the line. -/
private def auxError {α : Type} (file : Source) (message : List ByteArray) : BibM α := do
  print message
  print ["---line ", s!"{file.lineNumber} of file ", file.name, "\n"]
  printBadLine
  print ["I'm skipping whatever remains of this command\n"]
  throw .skip

/-- Scans the next argument of a command. An argument ends with a brace, or also with a comma if there can be more. -/
private def scanArgument (file : Source) (hasMore : Bool) : BibM ByteArray := do
  advance
  let isEnd (c : UInt8) := c == '}' || (hasMore && c == ',')
  unless ← scanTo fun c => isEnd c || isWhite c do auxError file ["No \"}\""]
  let c ← nextChar
  if isWhite c then auxError file ["White space in argument"]
  let { last, next, .. } := (← get).line
  if last > next + 1 && c == '}' then auxError file ["Stuff after \"}\""]
  token

/-- Calls a function for each argument of a command that takes several. -/
private partial def forArguments (file : Source) (use : ByteArray → BibM Unit) : BibM Unit := do
  if (← nextChar) == '}' then return
  use (← scanArgument file (hasMore := true))
  forArguments file use

/-- Reads a database or a style, if there is one with this name. -/
private def readSource? (name : ByteArray) : BibM (Option ByteArray) := do
  let some path := String.fromUTF8? name | return none
  return (← ((← read).files.read path).toBaseIO).toOption.join

/-- Reads a file that LaTeX wrote, if there is one with this name. -/
private def readWritten? (name : ByteArray) : BibM (Option ByteArray) := do
  let some path := String.fromUTF8? name | return none
  return (← ((← read).readWritten path).toBaseIO).toOption.join

/-- Makes room for more databases, and for as many preambles. -/
def growDatabases : BibM Unit := do
  let oldSize := (← get).room.databases
  let size := oldSize + 20
  logGrowth "bib_list" 4 size oldSize
  logGrowth "bib_file" 8 size oldSize
  logGrowth "s_preamble" 4 size oldSize
  modify fun state => { state with room.databases := size }

/-- §123 -/
private def openDatabase (file : Source) (name : ByteArray) : BibM Unit := do
  if (← get).databases.size == (← get).room.databases then growDatabases
  let (_, isNew) ← insert name .databaseFile
  let fullName := withExtension name ".bib"
  unless isNew do auxError file ["This database file appears more than once: ", fullName, "\n"]
  let some bytes ← readSource? fullName
    | auxError file ["I couldn't open database file ", fullName, "\n"]
  modify fun state => { state with databases := state.databases.push { name := fullName, bytes } }

/-- §127, §128. As in TeX Live 2026, the file of a style can lack the extension, and messages add it even if the document
has given it. -/
private def openStyle (file : Source) (name : ByteArray) : BibM Unit := do
  discard <| insert name .styleFile
  let fullName := name ++ ".bst"
  let bytes? ← readSource? (withExtension name ".bst")
  let some bytes ← if bytes?.isSome then pure bytes? else readSource? name
    | auxError file ["I couldn't open style file ", fullName, "\n"]
  modify fun state => { state with style? := some { name := fullName, bytes } }
  print ["The style file: ", fullName, "\n"]

/-- §138. Makes room for one more entry than there are. -/
def reserveEntry (count : Nat) : BibM Unit := do
  let oldSize := (← get).room.cites
  if count == oldSize then
    let size := oldSize + 750
    for array in ["cite_list", "type_list", "entry_exists", "cite_info"] do logGrowth array 4 size oldSize
    modify fun state => { state with room.cites := size }

/-- §133–§136. Adds a key to those that are cited. The key `*` stands for all entries of the databases. -/
private def cite (file : Source) (key : ByteArray) : BibM Unit := do
  if key == "*" then
    if (← get).allEntries then auxError file ["Multiple inclusions of entire database\n"]
    modify fun state => { state with allEntries := true, citedBefore := state.entries.size }
    return
  let (lower, isNew) ← insert (lowerCase key) .lowerCite
  if isNew then
    let (location, isNew) ← insert key .cite
    unless isNew do confusion "Cite hash error"
    let number := (← get).entries.size
    reserveEntry number
    setMeaning location (.cite number)
    setMeaning lower (.lowerCite location)
    modify fun state => { state with entries := state.entries.push { key, fields := #[] } }
  else if (← find? key .cite).isNone then
    let .lowerCite other := (← get).table[lower]!.meaning | confusion "Cite hash error"
    auxError file ["Case mismatch error between cite keys ", key, " and ", ← textAt other, "\n"]

/-- §116. Carries out the command in the line, if it is one for BibTeX. For `\@input`, it returns the file to read. -/
private def auxCommand (file : Source) (level : Nat) : BibM (Option Source) := do
  moveTo 0
  unless ← scanTo (· == '{') do return none
  let command ← token
  if command == "\\citation" then
    modify fun state => { state with hasCitations := true }
    forArguments file (cite file)
  else if command == "\\bibdata" then
    if (← get).hasDatabases then auxError file ["Illegal, another \\bibdata command"]
    modify fun state => { state with hasDatabases := true }
    forArguments file (openDatabase file)
  else if command == "\\bibstyle" then
    if (← get).hasStyle then auxError file ["Illegal, another \\bibstyle command"]
    modify fun state => { state with hasStyle := true }
    openStyle file (← scanArgument file (hasMore := false))
  else if command == "\\@input" then
    -- §140
    let name ← scanArgument file (hasMore := false)
    if level + 1 == maxOpenAuxFiles then
      print [name, ": "]
      overflow "auxiliary file depth" maxOpenAuxFiles
    unless name.extract (name.size - 4) name.size == ".aux" do auxError file [name, " has a wrong extension"]
    let (_, isNew) ← insert name .auxFile
    unless isNew do auxError file ["Already encountered file ", name, "\n"]
    -- §141
    let some bytes ← readWritten? name | auxError file ["I couldn't open auxiliary file ", name, "\n"]
    log [s!"A level-{level + 1} auxiliary file: ", name, "\n"]
    return some { name, bytes }
  return none

/-- §110. Reads an auxiliary file and those that are nested in it. -/
partial def readAuxFile (file : Source) (level : Nat := 0) : BibM Unit := do
  let some file ← readLine file | return
  let nested? ← try auxCommand file level catch
    | .skip => pure none
    | stop => throw stop
  if let some nested := nested? then readAuxFile nested (level + 1)
  readAuxFile file level

/-- §145. Reports what the auxiliary files lack. -/
def checkAuxFiles (topName : ByteArray) : BibM Unit := do
  modify fun state => { state with citeCount := state.entries.size }
  let state ← get
  let report (missing : String) : BibM Unit := do
    print ["I found no ", missing, "---while reading file ", topName, "\n"]
    markError
  if !state.hasCitations then report "\\citation commands"
  else if state.entries.isEmpty && !state.allEntries then report "cite keys"
  if !state.hasDatabases then report "\\bibdata command"
  else if state.databases.isEmpty then report "database files"
  if !state.hasStyle then report "\\bibstyle command"
  else if state.style?.isNone then report "style file"

end Bib
