import Biber.Bibtex
import Biber.Replacement
import Xml

/-!
# Source maps

biblatex, its styles and documents can change the entries of a `.bib` file before anything else is done with them. The names
of steps and what they do are in section 4.5.3 of biblatex's manual.
-/

namespace Biber

open Xml (Element)

/-- How the document cites an entry. -/
structure Citation where
  isCited : Bool := false
  isNocited : Bool := false
  /-- Whether `\nocite{*}` asks for all entries. -/
  isStarred : Bool := false

namespace SourceMap

/-- An entry that a map has made. -/
structure Created where
  entry : Bibtex.Entry
  isNocited : Bool := false
deriving Inhabited

/-- What is kept from one entry to the next. -/
structure State where
  /-- How many unique names were given out. -/
  unique : Nat := 0
  regexes : Std.HashMap (String × Bool) Regex := {}
  warnings : Array String := #[]

/-- The entry that a map works on, and what its steps have last looked at. -/
private structure Scope where
  entry : Bibtex.Entry
  created : Array Created := #[]
  found? : Option Match := none
  lastType : String
  lastField : String := ""
  lastValue? : Option String := none

/-- How it goes on after a step. -/
private inductive Outcome
  | next
  /-- The map ends here. -/
  | leave
  /-- The entry is dropped. -/
  | drop

private def State.warn (state : State) (text : String) : State :=
  { state with warnings := state.warnings.push text }

private abbrev Mapping := StateT Scope (StateT State (Except String))

/-- What a map is run for. -/
structure Context where
  /-- The level of the map, such as `user`. -/
  level : String := ""
  datasource : String
  section_ : Nat
  citation : Citation
  overwrites : Bool := false

private def fieldValue? (entry : Bibtex.Entry) (name : String) : Option String :=
  if name == "entrykey" then some entry.key else (entry.fields.findRev? (·.name == name)).map (·.value)

private def setField (entry : Bibtex.Entry) (name value : String) : Bibtex.Entry :=
  match entry.fields.findIdx? (·.name == name) with
  | some k => { entry with fields := (entry.fields.modify k ({ · with value })) }
  | none => { entry with fields := entry.fields.push { name, value, line := 0 } }

private def removeField (entry : Bibtex.Entry) (name : String) : Bibtex.Entry :=
  { entry with fields := entry.fields.filter (·.name != name) }

/-- Fills in `$0` to `$9` with what a step has matched. -/
private def fillIn (text : String) (found? : Option Match) (change : String → String := id) : String :=
  if !text.contains '$' then text else
  match text.splitOn "$" with
  | first :: pieces => pieces.foldl (init := first) fun result piece =>
    if piece.front.isDigit then
      let captured := found?.elim "" (·.group (piece.front.toNat - '0'.toNat))
      result ++ change captured ++ (piece.drop 1).copy
    else result ++ "$" ++ piece
  | [] => text

/-- Escapes a text so that an expression matches it as it is. -/
private def quote (text : String) : String :=
  text.foldl (init := "") fun result c =>
    if c.isAlphanum || c.val >= 0x80 then result.push c else (result.push '\\').push c

/-- Reads an expression, unless that was done before. -/
private def regex (pattern : String) (ignoresCase : Bool) : Mapping Regex := do
  let state ← getThe State
  if let some regex := state.regexes[(pattern, ignoresCase)]? then return regex
  match Regex.parse pattern ignoresCase with
  | .ok regex =>
    modifyThe State fun state => { state with regexes := state.regexes.insert (pattern, ignoresCase) regex }
    return regex
  | .error problem => throw s!"Cannot use '{pattern}' in a source map: {problem}"

/-- Replaces `$MAPUNIQ` by a new name, and `$MAPUNIQVAL` by the last one. -/
private def fillInUnique (text : String) : Mapping String := do
  if !text.contains '$' then return text
  let last := (← getThe State).unique
  let text := text.replace "$MAPUNIQVAL" (if last == 0 then "" else s!"mapuniq{last}")
  if (text.find? "$MAPUNIQ").isNone then return text
  modifyThe State ({ · with unique := last + 1 })
  return text.replace "$MAPUNIQ" s!"mapuniq{last + 1}"

/-- An attribute with the names and captures filled in that it refers to. -/
private def attribute? (step : Element) (name : String) : Mapping (Option String) := do
  let some value := step.value? name | return none
  return some (fillIn (← fillInUnique value) (← get).found?)

/-- The name of a type or field, which is the same in upper and lower case. -/
private def name? (step : Element) (name : String) : Mapping (Option String) :=
  return (← attribute? step name).map Unicode.lowerCase

private def isSet (step : Element) (name : String) : Bool :=
  step.value? name == some "1"

private def warn (context : Context) (text : String) : Mapping Unit := do
  let { entry, .. } ← get
  modifyThe State (·.warn s!"Source mapping (type={context.level}, key={entry.key}): {text}")

/-- Whether the way in which the entry is cited is the one that a step is for. -/
private def appliesToCitation (step : Element) (citation : Citation) : Bool :=
  let { isCited, isNocited, isStarred } := citation
  [("map_entrykey_cited", isCited), ("map_entrykey_nocited", isNocited || isStarred),
    ("map_entrykey_citedornocited", isCited || isNocited), ("map_entrykey_allnocited", isStarred),
    ("map_entrykey_starnocited", isStarred && !isCited && !isNocited)].all fun (name, holds) => !isSet step name || holds

/-- Replaces everything that an expression matches. A match stays if the replacement has a mistake. -/
private def replaceAll (regex : Regex) (value replacement : String) : Mapping String := do
  let (result, warnings) ← (regex.replace value fun found => do
    match Replacement.expand replacement found with
    | .ok text => return text
    | .error problem =>
      let text := found.group 0
      modify (·.push s!"Cannot use sourcemap replacement '{replacement}' for '{text}', leaving it unchanged: {problem}")
      return text : StateT (Array String) (Except String) String).run #[]
  modifyThe State fun state => { state with warnings := state.warnings ++ warnings }
  return result

/-- Matches the value of a field as the step says. Returns the new value, or nothing if the step does not apply. -/
private def transform? (step : Element) (value : String) : Mapping (Option String) := do
  let replacement? := step.value? "map_replace"
  for (name, isNegated, ignoresCase) in [("map_match", false, false), ("map_matchi", false, true),
      ("map_notmatch", true, false), ("map_notmatchi", true, true)] do
    let some pattern := step.value? name | continue
    let regex ← regex (fillIn (← fillInUnique pattern) (← get).found? quote) ignoresCase
    match replacement? with
    | some replacement =>
      if isNegated then return some value
      return some (← replaceAll regex value replacement)
    | none =>
      let found? ← regex.first? value
      modify ({ · with found? := if isNegated then none else found? })
      return if found?.isSome != isNegated then some value else none
  for (name, ignoresCase) in [("map_matches", false), ("map_matchesi", true)] do
    let some texts := step.value? name | continue
    let fold (text : String) : String := if ignoresCase then Unicode.lowerCase text else text
    let items (text : String) : List String := (text.splitOn ",").map (·.trimAscii.copy)
    let (texts, replacements) := (items texts, items (replacement?.getD ""))
    if texts.length != replacements.length then return some value
    return some (((texts.zip replacements).find? fun (text, _) => fold text == fold value).elim value (·.2))
  return some value

/-- Applies a step to the entry in the scope. -/
private def applyToEntry (step : Element) (overwrites : Bool) : Mapping Outcome := do
  let miss : Outcome := if isSet step "map_final" then .leave else .next
  if let some source ← name? step "map_type_source" then
    unless (← get).entry.type == source do return miss
    modify ({ · with lastType := source })
    if let some target := step.value? "map_type_target" then
      modify ({ · with entry.type := Unicode.lowerCase target })
  if let some field ← name? step "map_notfield" then
    if (fieldValue? (← get).entry field).isSome then return miss
  if let some field ← name? step "map_field_source" then
    let some value := fieldValue? (← get).entry field | return miss
    modify ({ · with lastField := field, lastValue? := some value })
    let some result ← transform? step value | return miss
    if field != "entrykey" then
      if result != value then modify fun scope => { scope with entry := setField scope.entry field result }
      if let some target ← name? step "map_field_target" then
        let { entry, .. } ← get
        if overwrites || (fieldValue? entry target).isNone then
          let line := ((entry.fields.find? (·.name == field)).map (·.line)).getD 0
          let entry := removeField (removeField entry target) field
          modify ({ · with entry := { entry with fields := entry.fields.push { name := target, value := result, line } } })
  if let some field := (step.value? "map_field_set").map Unicode.lowerCase then
    let { entry, lastType, lastField, lastValue?, .. } ← get
    if isSet step "map_null" then
      modify ({ · with entry := removeField entry field })
      return .next
    let before? := fieldValue? entry field
    if before?.isSome && !overwrites then return miss
    if ["entrykey", "entrytype"].contains field then return .next
    let value? ← if isSet step "map_origentrytype" then pure (some lastType)
      else if isSet step "map_origfield" then pure (some lastField)
      else if isSet step "map_origfieldval" then pure lastValue?
      else attribute? step "map_field_value"
    let some value := value? | return .next
    if isSet step "map_appendstrict" && (before?.getD "").isEmpty then return .next
    let isAppended := isSet step "map_append" || isSet step "map_appendstrict"
    modify ({ · with entry := setField entry field (if isAppended then before?.getD "" ++ value else value) })
  return .next

private def apply (step : Element) (context : Context) : Mapping Outcome := do
  let miss : Outcome := if isSet step "map_final" then .leave else .next
  unless appliesToCitation step context.citation do return miss
  if isSet step "map_entry_null" then return .drop
  let isNocited := isSet step "map_entry_nocite"
  let add (entry : Bibtex.Entry) : Mapping Unit := modify fun scope =>
    if entry.key == scope.entry.key || scope.created.any (·.entry.key == entry.key) then scope
    else { scope with created := scope.created.push { entry, isNocited } }
  if let some key ← attribute? step "map_entry_new" then
    match step.value? "map_entry_newtype" with
    | some type => add { type := Unicode.lowerCase type, key }
    | none =>
      warn context s!"Missing type for new entry '{key}', skipping step ..."
      return .next
  if let some key ← attribute? step "map_entry_clone" then add { (← get).entry with key }
  let some key ← attribute? step "map_entrytarget" | applyToEntry step context.overwrites
  let { entry, created, .. } ← get
  let some k := created.findIdx? (·.entry.key == key)
    | warn context s!"Dynamically created entry target '{key}' does not exist skipping step ..."
      return .next
  modify ({ · with entry := created[k]!.entry })
  let outcome ← applyToEntry step context.overwrites
  modify fun scope => { scope with entry, created := scope.created.modify k ({ · with entry := scope.entry }) }
  return outcome

/-- The values that a map is repeated for, if it is. -/
private def loopValues? (map : Element) (sets : Std.HashMap String (Array String)) (entry : Bibtex.Entry) : Option (List String) := do
  let loop ← map.value? "map_foreach"
  if let some set := sets[loop]? then return set.toList
  let values := (fieldValue? entry (Unicode.lowerCase loop)).getD loop
  return (values.splitOn ",").map (·.trimAscii.copy)

private def substitute (step : Element) (value : String) : Element :=
  { step with attributes := step.attributes.map fun (name, text) => (name, text.replace "$MAPLOOP" value) }

/-- Runs a map on the entry in the scope. Returns whether the entry stays. -/
private def run (map : Element) (sets : Std.HashMap String (Array String)) (context : Context) : Mapping Bool := do
  let { entry, .. } ← get
  let types (name : String) : Array String := (map.texts name).map Unicode.lowerCase
  let datasources := map.texts "per_datasource"
  unless datasources.isEmpty || datasources.contains context.datasource do return true
  unless (types "per_type").isEmpty || (types "per_type").contains entry.type do return true
  if (types "per_nottype").contains entry.type then return true
  if (map.value? "refsection").any (· != toString context.section_) then return true
  modify ({ · with found? := none, lastType := entry.type, lastField := "", lastValue? := none })
  let context := { context with overwrites := (map.value? "map_overwrite").elim context.overwrites (· == "1") }
  let steps := map.all "map_step"
  let values? := loopValues? map sets entry
  for value? in values?.elim [none] (·.map some) do
    for step in steps do
      match ← apply (value?.elim step (substitute step)) context with
      | .next => continue
      | .leave => break
      | .drop => return false
  return true

/-- Runs all maps for BibTeX's format on an entry, those of the document first and those of biblatex last. Returns the entry,
unless it is dropped, and the entries that were made. -/
def apply? (maps : Array Element) (sets : Std.HashMap String (Array String)) (context : Context) (entry : Bibtex.Entry) :
    StateT State (Except String) (Option Bibtex.Entry × Array Created) := do
  let (isKept, scope) ← (go : Mapping Bool).run { entry, lastType := entry.type }
  return (if isKept then some scope.entry else none, scope.created)
where
  go : Mapping Bool := do
    for group in maps do
      if (group.value? "datatype").any (· != "bibtex") then continue
      let context := { context with level := group.value "level", overwrites := isSet group "map_overwrite" }
      for map in group.all "map" do
        unless ← run map sets context do return false
    return true

end SourceMap

end Biber
