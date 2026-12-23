import Biber.Fields
import Biber.SourceMap

/-!
# The entries of a section

Which entries a section of the document needs follows from its citations, and from what the cited entries refer to. They are
read from the files that the section names, and changed by source maps first.
-/

namespace Biber

/-! ## The state of a run -/

/-- The entries of a file. It is read once, although several sections may use it. -/
structure Source where
  entries : Std.HashMap String Bibtex.Entry := {}
  /-- The keys in the order of the file, without those of entries that could not be read. -/
  keys : Array String := #[]
  /-- The keys by what they are in small letters. -/
  byLowerCase : Std.HashMap String String := {}
  /-- What the parser has said about the file. -/
  messages : Array Bibtex.Message := #[]

/-- What is known in one section and does not change. -/
structure Context where
  control : Control
  section_ : Section

structure State where
  log : Log := {}
  sources : Std.HashMap String Source := {}
  preambles : Array String := #[]
  /-- Other keys that entries have because of their field `ids`. -/
  aliases : Std.HashMap String String := {}
  mapping : SourceMap.State := {}
  /-- The entries of the section, also those that are only there because others refer to them. -/
  entries : Std.HashMap String Entry := {}
  /-- The keys of the entries that go into the reference lists. -/
  keys : Array String := #[]
  hasKey : Std.HashSet String := {}
  /-- The aliases that the section uses. -/
  usedAliases : Std.HashMap String String := {}
  /-- The keys that are cited although there is no such entry. -/
  missing : Array String := #[]
  /-- The entries that copies were made of. -/
  copied : Std.HashSet String := {}

/-- A part of the work on a section. It stops when there is an error that leaves nothing to go on with. -/
abbrev Stage := ReaderT Context (ExceptT Unit (StateM State))

namespace Stage

def note (text : String) : Stage Unit :=
  modify fun state => { state with log := state.log.note text }

def warn (text : String) : Stage Unit :=
  modify fun state => { state with log := state.log.warn text }

/-- Ends the run. -/
def fail {α : Type} (text : String) : Stage α := do
  modify fun state => { state with log := state.log.fail text }
  throw ()

def entry? (key : String) : Stage (Option Entry) :=
  return (← get).entries[key]?

def setEntry (entry : Entry) : Stage Unit :=
  modify fun state => { state with entries := state.entries.insert entry.key entry }

def modifyEntry (key : String) (change : Entry → Entry) : Stage Unit :=
  modify fun state => { state with entries := state.entries.modify key change }

/-- Adds a warning about an entry, which the reference list repeats. -/
def warnIn (key text : String) : Stage Unit := do
  warn text
  modifyEntry key fun entry => { entry with warnings := entry.warnings.push text }

def removeEntry (key : String) : Stage Unit :=
  modify fun state => { state with
    entries := state.entries.erase key, keys := state.keys.filter (· != key), hasKey := state.hasKey.erase key }

/-- Adds an entry to those that go into the reference lists. -/
def addKey (key : String) : Stage Unit :=
  modify fun state => if state.hasKey.contains key then state else
    { state with keys := state.keys.push key, hasKey := state.hasKey.insert key }

end Stage

/-- The keys that the section cites, each once, in the order of their first citations. -/
def Section.citedKeys (section_ : Section) : Array String :=
  let (keys, _) := section_.citations.foldl (init := (#[], ({} : Std.HashSet String))) fun (keys, seen) citation =>
    if citation.key == "*" || seen.contains citation.key then (keys, seen) else (keys.push citation.key, seen.insert citation.key)
  keys

/-- Whether `\nocite{*}` asks for all entries. -/
def Section.hasAll (section_ : Section) : Bool :=
  section_.citations.any (·.key == "*")

/-- Whether the section has an entry only because of `\nocite`. -/
def Section.isNocited (section_ : Section) (key : String) : Bool :=
  section_.nocited.contains key || section_.hasAll && !section_.citations.any fun citation => citation.key == key && !citation.isNocited

/-- How the section cites an entry. -/
def Section.citation (section_ : Section) (key : String) : Citation :=
  let citations := section_.citations.filter (·.key == key)
  { isCited := citations.any (!·.isNocited), isNocited := citations.any (·.isNocited), isStarred := section_.hasAll }

namespace Library

open Stage

/-! ## Files -/

/-- The keys that a section has seen, and the last one of those that only differ in the case of letters. -/
structure Seen where
  keys : Std.HashSet String := {}
  byLowerCase : Std.HashMap String String := {}

private def Seen.add (seen : Seen) (key : String) : Seen where
  keys := seen.keys.insert key
  byLowerCase := seen.byLowerCase.insert (Unicode.lowerCase key) key

/-- Remembers the other keys of an entry. -/
private def addAliases (raw : Bibtex.Entry) (seen : Seen) : Stage Unit := do
  for field in raw.fields.filter (·.name == "ids") do
    for name in splitCommas field.value do
      if name == raw.key then
        warn s!"BAD RECURSION! Entry alias '{name}' is identical to the entry key, skipping ..."
      else if let some other := (← get).aliases[name]?.filter (· != raw.key) then
        warn s!"Entry alias '{name}' already has an alias '{other}', skipping ..."
      else if seen.keys.contains name then
        warn s!"Entry alias '{name}' is also a real entry key, skipping ..."
      else modify fun state => { state with aliases := state.aliases.insert name raw.key }

/-- Takes over what the parser has found in a file. -/
def addSource (name : String) (file : Bibtex.File) (seen : Seen) : Stage Seen := do
  let mut seen := seen
  let mut source : Source := { messages := file.messages }
  for raw in file.entries do
    let key := raw.key
    -- Perl takes the text `0` for nothing, too.
    if key.isEmpty || key == "0" then
      warn s!"Invalid or undefined BibTeX entry key in file '{name}', skipping ..."
      continue
    addAliases raw seen
    if let some other := seen.byLowerCase[Unicode.lowerCase key]?.filter (· != key) then
      warn s!"Possible typo (case mismatch) between datasource keys: '{key}' and '{other}' in file '{name}'"
    if seen.keys.contains key then
      warn s!"Duplicate entry key: '{key}' in file '{name}', skipping ..."
      if raw.isBroken || source.entries.contains key then continue
    else
      if (← get).aliases.contains key then
        warn s!"Citekey alias '{key}' is also a real entry key, skipping ..."
        modify fun state => { state with aliases := state.aliases.erase key }
      seen := seen.add key
      if raw.isBroken then
        warn s!"Entry {key} does not parse correctly"
        continue
    source := { source with
      entries := source.entries.insert key raw, keys := source.keys.push key
      byLowerCase := source.byLowerCase.insert (Unicode.lowerCase key) key }
  modify fun state => { state with
    sources := state.sources.insert name source, preambles := state.preambles ++ file.preambles.map (·.text) }
  return seen

/-! ## Entries -/

/-- Writes out the macros in the values of an entry, except where the text is meant as it is. -/
private def decodeFields (model : DataModel) (raw : Bibtex.Entry) : Bibtex.Entry :=
  { raw with fields := raw.fields.map fun field =>
    let isRaw := model.fields[field.name]?.any fun model => model.datatype == .verbatim || model.datatype == .uri
    { field with value := if isRaw then Unicode.nfc field.value else decode field.value } }

/-- Reads an entry into the section. Returns whether it can be used. -/
private def create (file : String) (raw : Bibtex.Entry) : Stage (Bool × Array Bibtex.Message) := do
  let { control, section_ } ← read
  let context := { control, file, section_ := section_.number }
  let (entry?, { log, details, .. }) := Fields.readEntry context raw (← get).entries.size
  modify fun state => { state with log := state.log.append log }
  if let some entry := entry? then setEntry entry
  return (entry?.isSome, details)

/-- Reads an entry of a file, and those that source maps make of it. -/
private def load (file key : String) (raw : Bibtex.Entry) : Stage (Bool × Array Bibtex.Message) := do
  let { control, section_, .. } ← read
  let raw := decodeFields control.model raw
  let changeValues (change : String → String) (raw : Bibtex.Entry) : Bibtex.Entry :=
    { raw with fields := raw.fields.map fun field => { field with value := change field.value } }
  let context := { datasource := file, section_ := section_.number, citation := section_.citation key }
  let { mapping, .. } ← get
  match ((SourceMap.apply? control.maps control.fieldSets context (changeValues Unicode.nfd raw)).run mapping) with
  | .error problem => fail problem
  | .ok ((kept?, created), mapping) =>
    modify fun state => { state with
      log.warnings := state.log.warnings ++ mapping.warnings, mapping := { mapping with warnings := #[] } }
    let mut isMade := false
    let mut details := #[]
    if let some raw := kept? then
      let (isUsable, more) ← create file (changeValues Unicode.nfc raw)
      isMade := isUsable
      details := more
    for { entry, isNocited } in created do
      let (isUsable, more) ← create "" (changeValues Unicode.nfc entry)
      details := details ++ more
      if !isUsable then removeEntry entry.key; continue
      modifyEntry entry.key ({ · with isMade := true, isNocited })
      if section_.hasAll then addKey entry.key
    return (isMade, details)

/-- Writes what the parser and names have to say about a file. -/
private def writeMessages (name : String) (messages : Array Bibtex.Message) : Stage Unit := do
  for message in messages do
    let text := message.toString name
    if message.isError then modify fun state => { state with log := state.log.fail text } else warn text

/-- Reads the entries with some keys from a file. Returns the keys that it does not have. -/
private def loadKeys (name : String) (keys : Array String) : Stage (Array String × Array Bibtex.Message) := do
  let source := (← get).sources.getD name {}
  let mut missing := #[]
  let mut details := #[]
  for key in keys do
    let { aliases, .. } ← get
    let real := if source.entries.contains key then key else aliases.getD key key
    let some raw := source.entries[real]?
      | missing := missing.push key
        if let some other := source.byLowerCase[Unicode.lowerCase key]? then
          warn s!"Possible typo (case mismatch) between citation and datasource keys: '{key}' and '{other}' in file '{name}'"
    if real != key then modify fun state => { state with usedAliases := state.usedAliases.insert key real }
    if (← get).entries.contains real then continue
    let (isMade, more) ← load name real raw
    details := details ++ more
    unless isMade do
      warn s!"Entry with key '{real}' in section '{(← read).section_.number}' is cited and found but not created"
      modify fun state => { state with
        sources := state.sources.modify name fun source => { source with keys := source.keys.filter (· != real) } }
  return (missing, details)

/-- Reads all entries of a file whose keys are not in a file before it, even if that entry cannot be used. Entries that source
maps make come before them in the list. -/
private def loadAll (name : String) : Stage (Array Bibtex.Message) := do
  let { sources, .. } ← get
  let source := sources.getD name {}
  let earlier := ((← read).section_.sources.takeWhile (·.file != name)).filterMap (sources[·.file]?)
  let mut details := #[]
  let mut keys := #[]
  for key in source.keys do
    let some raw := source.entries[key]? | continue
    if earlier.any (·.entries.contains key) then continue
    let (isMade, more) ← load name key raw
    details := details ++ more
    if isMade then keys := keys.push key
    else modify fun state => { state with
      sources := state.sources.modify name fun source => { source with keys := source.keys.filter (· != key) } }
  keys.forM addKey
  return details

/-- Reads what the citations need from a file. `keys` are those that no file before it has. -/
def loadCited (name : String) (keys : Array String) (isNew : Bool) : Stage (Array String) := do
  let (missing, details) ← if (← read).section_.hasAll then pure (keys, ← loadAll name) else loadKeys name keys
  let messages := ((← get).sources.getD name {}).messages
  /- After a mistake in the syntax, the parser does not check names. -/
  let hasFailed := messages.any (·.isError)
  writeMessages name ((if isNew then messages else #[]) ++ (if hasFailed then #[] else details))
  if hasFailed then throw ()
  return missing

/-! ## Entries that others need -/

/-- Adds the entry sets that the document defines. -/
def addSets : Stage Unit := do
  for { key, members } in (← read).section_.sets do
    if (← get).entries.contains key then continue
    setEntry { key, type := "set", number := (← get).entries.size, isDynamic := true, fields := .ofList [("entryset", .items members)] }

/-- The entries that source maps ask for as `\nocite` does, in the order in which they were made. -/
def madeKeys : Stage (Array String) := do
  let made := (← get).entries.valuesArray.filter (·.isNocited)
  return (made.qsort (·.number < ·.number)).map (·.key)

/-- The keys in the fields of an entry that refer to others, and what these are called in messages. -/
private def neededKeys (entry : Entry) : Array (String × String × Array String) :=
  let single (field : String) : Array String := (entry.text? field).toArray
  #[("xdata", "xdata entry", entry.items "xdata"), ("xref", "xref", single "xref"), ("crossref", "crossref", single "crossref"),
      ("related", "related entry", entry.items "related")]
    ++ if entry.type != "set" then #[] else
      #[("entryset", if entry.isDynamic then "dynamic set member" else "static set member", entry.items "entryset")]

/-- Reads the entries that others refer to, and what they need themselves. References to entries that are not there are
dropped. -/
partial def loadNeeded (keys : Array String) : Stage Unit := do
  let mut wanted := #[]
  unless (← read).section_.hasAll do
    for key in keys do
      let some entry ← entry? key | continue
      let needed := (neededKeys entry).flatMap (·.2.2) ++ entry.references.map (·.key)
      for key in needed do
        let real := (← get).aliases.getD key key
        unless (← get).entries.contains real || wanted.contains real do wanted := wanted.push real
  unless wanted.isEmpty do
    let mut missing := wanted
    for { file := name, .. } in (← read).section_.sources do
      let (rest, details) ← loadKeys name missing
      writeMessages name details
      missing := rest
    loadNeeded wanted
  for key in keys do
    let some entry ← entry? key | continue
    for (field, description, needed) in neededKeys entry do
      let mut found := #[]
      for key in needed do
        let { entries, aliases, .. } ← get
        let real := if entries.contains key then key else aliases.getD key key
        if entries.contains real then
          if real != key then modify fun state => { state with usedAliases := state.usedAliases.insert key real }
          found := found.push real
        else
          let where_ := if entry.isDynamic then "" else s!" in entry '{entry.key}'"
          let section_ := (← read).section_.number
          unless key == "0" && (field == "xref" || field == "crossref") do
            warn s!"I didn't find a database entry for {description} '{key}'{where_} - ignoring (section {section_})"
      if found != needed && field != "xdata" then
        modifyEntry entry.key fun entry =>
          if found.isEmpty && field != "entryset" then entry.remove field
          else if field == "xref" || field == "crossref" then entry.set field (.text found[0]!)
          else entry.set field (.items found)

/-- Reports citations of entries that are not there, and leaves only the keys of those that are. -/
def checkCited (missing : Array String) : Stage Unit := do
  let { section_, .. } ← read
  let { aliases, entries, .. } ← get
  let missing := if section_.hasAll then #[] else missing.filter (!entries.contains ·)
  for key in missing do warn s!"I didn't find a database entry for '{key}' (section {section_.number})"
  modify ({ · with missing })
  for key in section_.order do if entries.contains key then addKey key
  (← madeKeys).forM addKey
  if section_.hasAll then modify ({ · with usedAliases := aliases.filter fun _ key => entries.contains key })
  else
    for key in section_.citedKeys do
      if let some real := aliases[key]? then if !entries.contains key && entries.contains real then addKey real

end Library

end Biber
