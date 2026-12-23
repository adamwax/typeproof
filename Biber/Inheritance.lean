import Biber.Library

/-!
# Data inheritance

Entries take fields from data containers (section 3.14.6 of biblatex's manual), and from the entries that they refer to with
`crossref` (section 4.5.14 and appendix B).
-/

namespace Biber.Inheritance

open Stage

/-! ## Data containers -/

private abbrev Resolver := StateT (Std.HashSet String) Stage

/-- The kind of a field's value. A value can only be taken from a field of the same kind. -/
private def sameKind (model : DataModel) (field source : String) : Bool :=
  match model.fields[field]?, model.fields[source]? with
  | some a, some b => a.datatype == b.datatype && a.isList == b.isList
  | _, _ => false

/-- The annotations of an entry, with those of one of its items replaced by those of another field or item. -/
private def annotate (entry : Entry) (field : String) (item? : Option Nat) (new : Array Annotation) : Entry :=
  if new.isEmpty then entry else
  let item := item?.elim "" fun k => toString (k + 1)
  let rest := entry.annotations.filter fun old => old.field != field || item?.isSome && old.item != item
  { entry with annotations := rest ++ new }

/-- The annotations of a field, or of one of its items, for another field or item. -/
private def annotationsOf (source : Entry) (field : String) (item? : Option Nat) (target : String) (targetItem? : Option Nat) :
    Array Annotation :=
  match item?, targetItem? with
  | some item, some target_ => (source.annotations.filter fun a => a.field == field && a.item == toString (item + 1)).map
      ({ · with field := target, item := toString (target_ + 1) })
  | _, some target_ => (source.annotations.filter fun a => a.field == field && !a.item.isEmpty).map fun a =>
      { a with field := target, item := toString (a.item.toNat?.getD 0 + target_) }
  | _, _ => (source.annotations.filter (·.field == field)).map ({ · with field := target })

/-- Puts items at the place of one. -/
private def splice {α : Type} (items new : Array α) (place : Nat) : Array α :=
  items.extract 0 place ++ new ++ items.extract (place + 1)

/-- The items of a list as they are written, where `others` at the end stands for more. -/
private def written (items : Array String) (hasMore : Bool) : Array String :=
  if hasMore then items.push "others" else items

private def asList (items : Array String) : Value :=
  if items.back? == some "others" then .list items.pop true else .list items false

/-- Puts a value or one of its items at the place of an item. Returns nothing if there is no such item. -/
private def insert? (value new : Value) (place : Nat) (item? : Option Nat) : Option Value := do
  let pick {α : Type} (items : Array α) : Option (Array α) := item?.elim (some items) fun k => (items[k]?).map (#[·])
  match value, new with
  | .names list, .names other => return .names { list with names := splice list.names (← pick other.names) place }
  | .list items hasMore, .list others otherHasMore =>
    return asList (splice (written items hasMore) (← pick (written others otherHasMore)) place)
  | .items items, .items others => return .items (splice items (← pick others) place)
  | _, _ => none

/-- Takes over what an entry refers to in data containers, after these have done the same. `path` are the entries on the way
to this one. -/
private partial def resolve (key : String) (path : List String) : Resolver Unit := do
  if (← getThe (Std.HashSet String)).contains key then return
  let some { references, type, .. } ← entry? key | return
  let section_ := (← read).section_.number
  let { model, .. } := (← read).control
  for { field, item?, key := source, source?, sourceItem? } in references do
    let some container ← entry? source
      | warnIn key s!"{type} entry '{key}' references XDATA entry '{source}' which does not exist, not resolving (section {section_})"
    if container.type != "xdata" then
      warnIn key s!"{type} entry '{key}' references XDATA entry '{source}' which is not an XDATA entry, not resolving (section {section_})"
      continue
    if source == key || path.contains source then fail s!"Circular XDATA inheritance between '{source}'<->'{key}'"
    resolve source (key :: path)
    let some container ← entry? source | continue
    let some name := source?
      | modifyEntry key fun entry => container.fields.fold (init := entry) fun entry name value =>
          if name == "ids" || name == "xdata" then entry
          else annotate (entry.set name value) name none (annotationsOf container name none name none)
    let what := s!"Field '{field}' in {type} entry '{key}'"
    unless sameKind model field name do
      warnIn key s!"{what} which xdata references field '{name}' in entry '{source}' are not the same types, not resolving (section {section_})"
      continue
    let some value := container.value? name
      | warnIn key s!"{what} references XDATA field '{name}' in entry '{source}' and this field does not exist, not resolving (section {section_})"
    let sourceItem? := sourceItem?.map (· - 1)
    let some entry ← entry? key | continue
    let new? := match item? with
      | none => some value
      | some place => (entry.value? field).bind (insert? · value place sourceItem?)
    match new? with
    | some new => setEntry (annotate (entry.set field new) field item? (annotationsOf container name sourceItem? field item?))
    | none =>
      let position := sourceItem?.elim "" fun k => s!" position {k + 1}"
      warnIn key s!"{what} references field '{name}'{position} in entry '{source}' and this position does not exist, not resolving (section {section_})"
  modifyThe (Std.HashSet String) (·.insert key)

/-- Resolves all references to data containers, but not those between containers that no other entry uses. -/
def resolveContainers : Stage Unit := do
  let keys := ((← get).entries.toArray.filter fun (_, entry) => entry.type != "xdata" && !entry.references.isEmpty).map (·.1)
  discard <| ((keys.qsort (· < ·)).forM (resolve · [])).run {}

/-! ## Parents -/

/-- Adds the entries to the list that enough entries in it refer to. -/
def addParents : Stage Unit := do
  let { control, .. } ← read
  let limit (option : String) : Nat := (control.program.getD option "2").toNat?.getD 2
  let mut counts : Std.HashMap (String × String) Nat := {}
  for key in (← get).keys do
    let some entry ← entry? key | continue
    if entry.type == "set" && entry.has "crossref" then
      warn s!"Field 'crossref' is no longer needed in set entries in Biber - ignoring in entry '{key}'"
      modifyEntry key (·.remove "crossref")
    for kind in ["crossref", "xref"] do
      if entry.type == "set" && kind == "crossref" then continue
      if let some parent := entry.text? kind then counts := counts.alter (kind, parent) fun count? => some (count?.getD 0 + 1)
  for (kind, option) in [("crossref", "mincrossrefs"), ("xref", "minxrefs")] do
    let parents := (counts.toArray.filter fun ((other, _), count) => other == kind && count >= limit option).map (·.1.2)
    for parent in parents.qsort (· < ·) do
      if (← get).hasKey.contains parent then continue
      modifyEntry parent ({ · with parentBy? := some kind })
      addKey parent

/-- The names of the date fields without `date`, and the parts of dates with nothing before them. -/
private def datePrefixes (model : DataModel) : Array String :=
  (model.names.filter fun name => (model.fields[name]?).any (·.datatype == .date)).map (·.dropSuffix "date" |>.copy)

/-- The parts of a date that say when it is. -/
private def datePoints : List String := ["year", "month", "day", "hour", "minute", "second", "timezone"]

private def dateParts : List String := datePoints ++ ["yeardivision", "season"]

/-- The date that a field is a part of, given by what stands before `date` in its name. -/
private def dateOf? (prefixes : Array String) (field : String) : Option String :=
  prefixes.find? fun start => dateParts.any fun part => field == start ++ part || field == start ++ "end" ++ part

/-- Gives an entry the fields of its parent that it can inherit. -/
private def inherit (control : Control) (child parent : Entry) : Entry := Id.run do
  let { defaults, exceptions, rules } := control.inheritance
  let applying (all : Array InheritanceRule) : Array InheritanceRule := all.filter (·.applies parent.type child.type)
  let default_ := (applying exceptions).foldl (init := defaults) fun current exception => { current with
    inheritsAll? := exception.inheritsAll? <|> current.inheritsAll?
    overrides? := exception.overrides? <|> current.overrides?
    ignored? := exception.ignored? <|> current.ignored? }
  let overrides := default_.overrides?.getD false
  let barred := control.fieldSets.getD (control.option child "noinherit") #[]
  let prefixes := datePrefixes control.model
  let ownDates := prefixes.filter child.dates.contains
  let mut entry := child
  let mut handled : Std.HashSet String := {}
  let take (entry : Entry) (source target : String) (value : Value) (ignored : Array String) : Entry :=
    let entry := annotate (entry.set target value) target none (annotationsOf parent source none target none)
    if ignored.isEmpty then entry else { entry with ignoredTests := entry.ignoredTests.insert target ignored }
  for rule in applying rules do
    for { source, target, isSkipped, overrides? } in rule.fields do
      let some value := parent.value? source | continue
      handled := handled.insert source
      if isSkipped || barred.contains target then continue
      if !entry.has target || overrides?.getD overrides then
        entry := take entry source target value (rule.ignored?.getD (default_.ignored?.getD #[]))
  if default_.inheritsAll?.getD true then
    for (start, info) in parent.dates do
      if ownDates.contains start then
        unless overrides do continue
        for part in datePoints do entry := (entry.remove (start ++ part)).remove (start ++ "end" ++ part)
      entry := { entry with dates := entry.dates.insert start ((entry.dates.getD start {}).inherit info) }
    for (name, value) in parent.fields.toArray do
      if handled.contains name || barred.contains name || entry.has name && !overrides then continue
      if !overrides && (dateOf? prefixes name).any ownDates.contains then continue
      entry := take entry name name value (default_.ignored?.getD #[])
  return entry

/-- Gives an entry what it inherits from its parent, after this one has done the same. -/
private partial def followCrossref (key : String) (path : List String) : Resolver Unit := do
  if (← getThe (Std.HashSet String)).contains key then return
  let some child ← entry? key | return
  if let some parent := child.text? "crossref" then
    if parent == key || path.contains parent then fail s!"Circular inheritance between '{parent}'<->'{key}'"
    followCrossref parent (key :: path)
    if let some parent ← entry? parent then setEntry (inherit (← read).control child parent)
  modifyThe (Std.HashSet String) (·.insert key)

/-- Lets all entries in the list inherit from their parents. -/
def followCrossrefs : Stage Unit := do
  discard <| ((← get).keys.forM (followCrossref · [])).run {}

end Biber.Inheritance
