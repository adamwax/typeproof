import Biber.Dates
import Biber.Decode
import Biber.Log
import Biber.Names

/-!
# Reading fields

The data model says what kind of value each field has. What is wrong with a value is only a warning in most cases, but an
entry with a name that cannot be read is left out.
-/

namespace Biber

/-! ## Options -/

/-- Reads the value of an option. One without a value is turned on. -/
private def optionValue (model : OptionModel) (value : String) : String :=
  let value := if value.isEmpty then "1" else value
  if model.isBoolean then if ["1", "true"].contains value.toLower then "1" else "0" else value

/-- Adds an option to others. An option can stand for several ones. -/
def Options.add (options : Options) (models : Std.HashMap String OptionModel) (name value : String) : Options :=
  match models[name]? with
  | none => options
  | some model =>
    let value := optionValue model value
    if model.standsFor.isEmpty then options.insert name value else
    model.standsFor.foldl (init := options) fun options (name, fixed?) =>
      let given := match fixed? with
        /- Turning off an option that turns on others turns them off. -/
        | some fixed => if value == "0" then (if fixed == "true" then "false" else "true") else fixed
        | none => value
      options.insert name (models[name]?.elim given (optionValue · given))

/-- Splits a text at the first equals sign. The second part is empty if there is none. -/
private def splitOption (text : String) : String × String :=
  match text.splitOn "=" with
  | name :: value => (name, "=".intercalate value)
  | [] => (text, "")

/-- Reads options such as `useprefix=true` and `skipbib`. Those that the control file does not know are left out. White space only
goes away if it is on both sides of the equals sign. -/
def readOptions (models : Std.HashMap String OptionModel) (items : Array String) : Options :=
  items.foldl (init := {}) fun options item =>
    let (name, value) := splitOption item
    if (name.back?.any Unicode.isSpace) && value.front?.any Unicode.isSpace then
      options.add models (name.dropEndWhile Unicode.isSpace).copy (value.dropWhile Unicode.isSpace).copy
    else options.add models name value

/-- Adds an option of a name or of a list of names. One that is neither on nor off counts for nothing there. -/
private def Options.addForNames (options : Options) (models : Std.HashMap String OptionModel) (name value : String) : Options :=
  let isClear := value.isEmpty || ["0", "1", "false", "true"].contains value.toLower
  if (models[name]?).any (·.isBoolean) && !isClear then options else options.add models name value

/-! ## Parts of values -/

/-- The items of a text with commas between them, without the white space beside these. Empty ones at the end don't count. -/
def splitCommas (text : String) : Array String :=
  let items := (text.splitOn ",").toArray
  let items := items.mapIdx fun k item =>
    let item := if k == 0 then item.toSlice else item.dropWhile Unicode.isSpace
    (if k + 1 == items.size then item else item.dropEndWhile Unicode.isSpace).copy
  popEmpty items items.size
where
  popEmpty (items : Array String) : Nat → Array String
    | 0 => items
    | fuel + 1 => if items.back?.any (·.isEmpty) then popEmpty items.pop fuel else items

/-- Splits a text at commas. A part in quotation marks can have commas in it, and two marks in such a part stand for one.
Returns nothing if there are marks elsewhere. -/
def splitQuoted? (text : String) : Option (Array String) :=
  go text.toList #[] "" false
where
  /-- `isQuoted` tells whether the part so far was in quotation marks that have ended. -/
  go (rest : List Char) (parts : Array String) (part : String) (isQuoted : Bool) : Option (Array String) :=
    match rest with
    | [] => some (parts.push part)
    | ',' :: rest => go rest (parts.push part) "" false
    | '"' :: rest => if part.isEmpty && !isQuoted then quoted rest parts "" else none
    | c :: rest => if isQuoted then none else go rest parts (part.push c) false
  quoted (rest : List Char) (parts : Array String) (part : String) : Option (Array String) :=
    match rest with
    | [] => none
    | '"' :: '"' :: rest => quoted rest parts (part.push '"')
    | '"' :: rest => go rest parts part true
    | c :: rest => quoted rest parts (part.push c)

/-- Takes the braces from around a text if it is one group. -/
private def withoutBraces (text : String) : String :=
  if text.length > 2 && Names.isGroup text then ((text.drop 1).dropEnd 1).copy else text

/-- A reference such as `xdata=key-field-2` to a field in a data container. -/
def isReference (value : String) : Bool :=
  (value.take 6).copy.toLower == "xdata=" && !((value.drop 6).copy.any Unicode.isSpace) && value.length > 6

/-! ## Ranges -/

private def dash : Thunk CharSet := Thunk.mk fun _ => (Unicode.property? "Pd").getD {}

/-- Splits a range at its dash. Without braces or two dashes, only a part that has no dash in it can be sure where it ends. With a
space in it, the first part keeps those at its end, too. -/
private def splitRange? (text : String) : Option (String × Option String) :=
  let characters := text.toList.toArray
  let isDash (k : Nat) : Bool := characters[k]?.any dash.get.contains
  let slice (start stop : Nat) : String := .ofList (characters.extract start stop).toList
  let rec skip (condition : Nat → Bool) (k fuel : Nat) : Nat :=
    match fuel with
    | 0 => k
    | fuel + 1 => if k < characters.size && condition k then skip condition (k + 1) fuel else k
  let skip (condition : Nat → Bool) (k : Nat) : Nat := skip condition k (characters.size - k)
  let plain (start : Nat) : String × Nat := let stop := skip (!isDash ·) start; (slice start stop, stop)
  let word (start : Nat) : String × Nat :=
    let stop := skip (fun k => !isDash k && characters[k]! != ' ') start
    (slice start stop, stop)
  /- One end of the range that starts here: a group in braces, or something else. -/
  let groupOr (other : Nat → String × Nat) (start : Nat) : String × Nat :=
    let close := skip (characters[·]! != '}') start
    if characters[start]? == some '{' && close > start + 1 && close < characters.size then (slice (start + 1) close, close + 1)
    else other start
  let skipSpace (k : Nat) : Nat := skip (Unicode.isSpace characters[·]!) k
  /- The whole text with parts read in one of two ways. -/
  let whole (first last : Nat → String × Nat) : Option (String × Option String) := do
    let (start, stop) := first 0
    guard (!start.isEmpty)
    if stop == characters.size then return (start, none)
    let next := skipSpace stop
    guard (isDash next)
    let (stop, rest) := last (skipSpace (skip isDash next))
    guard (rest == characters.size)
    return (start, some stop)
  /- The last place where a condition holds that leaves something on both sides. -/
  let last? (width : Nat) : Option Nat :=
    (List.range characters.size).reverse.find? fun k =>
      k > 0 && k + width < characters.size && (List.range width).all fun j => isDash (k + j)
  let first := if characters.any dash.get.contains then word else plain
  whole (groupOr first) (groupOr plain) <|> whole (groupOr first) plain <|> whole first (groupOr plain) <|> whole first plain
    <|> (last? 2 <|> none).map (fun k => (slice 0 k, some (slice (k + 2) characters.size)))
    <|> (last? 1).map (fun k => (slice 0 k, some (slice (k + 1) characters.size)))

/-- Reads ranges with commas or semicolons between them. The second part tells whether one of them has no start, so that its
text is taken as it is. -/
def readRanges (text : String) : Array (String × Option String) × Bool :=
  let parts := (splitCommas ((text.replace "~" " ").replace ";" ",")).map fun part =>
    let trimmed := Unicode.trim part
    if trimmed.isEmpty then part else trimmed
  let (ranges, _, isMalformed) := parts.foldl (init := (#[], none, false)) fun (ranges, last?, isMalformed) part =>
    /- A part that cannot be split repeats the one before. -/
    let found? := splitRange? part <|> last?
    match found? with
    | some (start, stop?) =>
      if start.isEmpty || start == "0" then (ranges.push (part, none), found?, true)
      else (ranges.push (start, stop?.map fun stop => if stop == "0" then "" else stop), found?, isMalformed)
    | none => (ranges.push (part, none), none, true)
  (ranges, isMalformed)

namespace Fields

/-! ## The state while an entry is read -/

structure Context where
  control : Control
  /-- The name of the `.bib` file, for messages. -/
  file : String
  section_ : Nat

structure State where
  entry : Entry
  log : Log := {}
  /-- What there is to say about names and items of lists. It is written after everything else about the file. -/
  details : Array Bibtex.Message := #[]

/-- An error means that the entry cannot be used. -/
abbrev ReadM := ReaderT Context (ExceptT Unit (StateM State))

/-- Adds a warning, which is also written into the reference list if `isShown`. -/
private def warn (text : String) (isShown : Bool := false) : ReadM Unit :=
  modify fun state => { state with
    log := state.log.warn text
    entry := if isShown then { state.entry with warnings := state.entry.warnings.push text } else state.entry }

private def detail (line : Nat) (item text : String) : ReadM Unit :=
  modify fun state => { state with details := state.details.push { line, item, text := s!"warning: {text}" } }

private def set (field : String) (value : Value) : ReadM Unit :=
  modify fun state => { state with entry := state.entry.set field value }

/-- Remembers that a value is a reference to a data container. `xdata=key-field-2` can only be split in one way, so neither
the key nor the field can have a hyphen. -/
private def addReference (field text : String) (item? : Option Nat := none) : ReadM Unit := do
  let { entry, .. } ← get
  let add (key source : String) (sourceItem? : Option Nat) : ReadM Unit :=
    let reference := { field, item?, key, source? := some source, sourceItem? }
    modify fun state => { state with entry.references := state.entry.references.push reference }
  match (text.drop 6).copy.splitOn "-" with
  | [key, source] => add key source none
  | [key, source, number] => if let some number := number.toNat? then add key source (some number) else fail entry
  | _ => fail entry
where
  fail (entry : Entry) : ReadM Unit := do
    let { section_, .. } ← read
    warn (isShown := true)
      s!"{entry.type} entry '{entry.key}' has XDATA reference from field '{field}' that contains no source field (section {section_})"

/-! ## Names -/

/-- Whether a name is written with the names of its parts, as in `family=Beethoven, prefix=van`. -/
private def isExtended (parts : Array String) (name : String) : Bool :=
  parts.any fun part => ((name.splitOn part).drop 1).any fun rest => (rest.trimAsciiStart).startsWith "="

/-- The initials that `given-i` and others give: each character, or everything if it is in braces. -/
private def givenInitials (text : String) : Array String :=
  if Names.isGroup text then #[((text.drop 1).dropEnd 1).copy] else Names.clusters text

/-- Reads a name that names its parts. -/
private def extendedName (field text : String) : ReadM Name := do
  let { control, .. } ← read
  let { entry, .. } ← get
  let mut name : Name := {}
  let mut initials : Array (String × String) := #[]
  for item in (splitQuoted? text).getD #[""] do
    let (key, value) := splitOption item
    let value := Unicode.trim value
    let key := if value.isEmpty then "" else (Unicode.trim key).toLower
    if control.model.nameParts.contains key then
      name := { name with parts := name.parts.insert key (Names.part (Names.wordsOf value) control.noInits) }
    else if key.endsWith "-i" && control.model.nameParts.contains (key.dropEnd 2).copy then
      initials := initials.push ((key.dropEnd 2).copy, value)
    else if key == "id" then name := { name with id? := some value }
    else if control.nameOptions.contains key then
      name := { name with options := name.options.addForNames control.nameOptions key value }
    else warn s!"Invalid namepart option '{key}' found in extended name format name '{field}' in entry '{entry.key}', ignoring"
  for (part, value) in initials do
    name := { name with parts := name.parts.modify part ({ · with initials := givenInitials value }) }
  return name

private def plainName (text item : String) (line : Nat) : ReadM Name := do
  let { control, .. } ← read
  let { entry, .. } ← get
  let removeComma : ReadM Unit := do
    if (Unicode.trim text).endsWith "," then detail line item "comma(s) at end of name (removing)"
  match Names.parse text with
  | .ok { given, pre, family, suffix } =>
    removeComma
    let parts := [("family", family), ("given", given), ("prefix", pre), ("suffix", suffix)]
    return { parts := .ofList ((parts.filter (!·.2.isEmpty)).map fun (part, words) => (part, Names.part words control.noInits)) }
  | .error mistake =>
    match mistake with
    | .isEmpty =>
      if text.isEmpty then
        detail line item "empty name"
        warn s!"Name in key '{entry.key}' is empty (probably consecutive 'and'): skipping entry '{entry.key}'"
      else warn s!"Name \"{text}\" in key '{entry.key}' has no family part: skipping entry '{entry.key}'"
    | .hasManyCommas =>
      let text := Unicode.nfd s!"Name \"{text}\" has too many commas, skipping entry '{entry.key}'"
      modify fun state => { state with log := state.log.fail text }
    | .hasCommasInARow => warn s!"Name \"{text}\" in key '{entry.key}' has consecutive commas: skipping entry '{entry.key}'"
    | .hasNoFamily =>
      removeComma
      if text != "," then detail line item "name has no last name"
      warn s!"Name \"{text}\" in key '{entry.key}' has no family part: skipping entry '{entry.key}'"
    throw ()

private def readNames (field text : String) (line : Nat) : ReadM NameList := do
  let { control, .. } ← read
  let mut list : NameList := {}
  let mut number := 0
  for item in Names.splitList text do
    number := number + 1
    let (option, value) := splitOption item
    let option := (option.dropEndWhile Unicode.isSpace).copy
    let value := (value.dropWhile Unicode.isSpace).copy
    if Names.isOthers (Unicode.trim item) then list := { list with hasMore := true }
    else if control.nameListOptions.contains option && !value.any (fun c => c == ',' || Unicode.isSpace c) then
      list := { list with options := list.options.addForNames control.nameListOptions option value }
    else if isReference item then
      addReference field item (some list.names.size)
      list := { list with names := list.names.push {} }
    else
      let name ← if isExtended control.model.nameParts item then extendedName field item
        else plainName item s!"name {number}" line
      list := { list with names := list.names.push name }
  return list

/-! ## Lists -/

private def readList (field text : String) (line : Nat) : ReadM Value := do
  let items := Names.splitList text
  let hasMore := items.back?.any Names.isOthers
  let items := if hasMore then items.pop else items
  for item in items, k in [0:items.size] do
    if item.isEmpty then detail line s!"list item {k + 1}" "empty list item"
    if isReference item then addReference field item (some k)
  return .list (items.map withoutBraces) hasMore

/-! ## Dates -/

/-- Reads a date into fields for its parts. The parts of `date` are more important than a year or month of the entry. -/
private def readDate (raw : Bibtex.Entry) (field text : String) : ReadM Unit := do
  let { control, file, .. } ← read
  let { entry, .. } ← get
  let prefix_ := (field.dropSuffix "date").copy
  let complain (what : String) : ReadM Unit :=
    warn s!"{entry.type} entry '{entry.key}' ({file}): Invalid format '{text}' of {what} field '{field}' - ignoring" (isShown := true)
  let some (range, isStopWrong) := Dates.parse? text | complain "date"
  if isStopWrong then complain "end date"
  let range := match control.isOn entry "julian", Dates.parse? (control.option entry "gregorianstart") with
    | true, some ({ start := .point start, .. }, _) => range.toJulian start
    | _, _ => range
  let (fields, info) := range.fields prefix_ control.model.division
  for (name, value) in fields do
    let isOther (old : String) : Bool := !old.isEmpty && old != value && (old.toInt?).all (some · != value.toInt?)
    if ["year", "month"].contains name && raw.fields.any (fun other => other.name == name && isOther other.value) then
      warn s!"Overwriting field '{name}' with {name} value from field '{field}' for entry '{entry.key}'" (isShown := true)
    set name (.text value)
  modify fun state => { state with entry.dates := state.entry.dates.insert prefix_ info }

/-- The numbers of months by the start of their names. -/
private def monthNumber? (text : String) : Option Nat :=
  let start := ((text.dropWhile Unicode.isSpace).take 3).copy.toLower
  (["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"].idxOf? start).map (· + 1)

/-- Reads the parts of dates, which older `.bib` files have instead of the date itself. -/
private def readDatePart (raw : Bibtex.Entry) (field text : String) : ReadM Unit := do
  unless ["year", "month"].contains field do return ← set field (.text text)
  let { entry, .. } ← get
  if isReference text then set field (.text text); return ← addReference field text
  if raw.fields.any (·.name == "date") && entry.has field then return
  let text := if field == "month" then (monthNumber? text).elim text toString else text
  let isNumber := !text.isEmpty && text.all (((Unicode.property? "Nd").getD {}).contains ·)
  unless isNumber do
    warn s!"legacy {field} field '{text}' in entry '{entry.key}' is not an integer - this will probably not sort properly."
  set field (.text text)

/-! ## Numbers of books -/

/-- Whether a text has a number of a book with the right check digit, whatever else is in it. -/
private def isIsbn (text : String) : Bool :=
  let digits := text.toList.filterMap fun c =>
    if c.isDigit then some (c.toNat - '0'.toNat) else if c == 'X' || c == 'x' then some 10 else none
  let sum (weight : Nat → Nat) : Nat := (digits.mapIdx fun k digit => weight k * digit).sum
  let hasTenAt (place : Nat) : Bool := (digits.zipIdx).all fun (digit, k) => digit < 10 || k == place
  match digits.length with
  | 10 => hasTenAt 9 && sum (10 - ·) % 11 == 0
  | 13 => hasTenAt 13 && sum (fun k => if k % 2 == 0 then 1 else 3) % 10 == 0
  | _ => false

/-! ## Annotations -/

/-- Splits a text at semicolons that are not in quotation marks. -/
private def splitAnnotations (text : String) : List String :=
  let (parts, part, _) := text.foldl (init := (([] : List String), "", false)) fun (parts, part, isQuoted) c =>
    if c == ';' && !isQuoted then (part :: parts, "", false) else (parts, part.push c, if c == '"' then !isQuoted else isQuoted)
  (part :: parts).reverse.map Unicode.trim

/-- Reads annotations such as `1:family=student; ="a text"`, which are about a part, an item or the whole field. -/
private def readAnnotations (field name source text : String) : ReadM Unit := do
  for item in (splitAnnotations text).filter (!·.isEmpty) do
    let (place, value) := match item.splitOn "=" with
      | place :: rest => (place, "=".intercalate rest)
      | [] => ("", "")
    if value.isEmpty then
      let { entry, .. } ← get
      warn s!"Invalid annotation '{item}' in field '{source}' of entry '{entry.key}', ignoring" (isShown := true)
      continue
    let number := place.takeWhile Char.isDigit |>.copy
    let part := (place.drop number.length).copy
    let part := if part.startsWith ":" then (part.drop 1).copy else part
    let quoted := (value.dropWhile Unicode.isSpace).copy
    let isText := quoted.length > 2 && quoted.startsWith "\"" && quoted.endsWith "\""
    let annotation := { field, name, item := number, part, isText, value := if isText then ((quoted.drop 1).dropEnd 1).copy else value }
    modify fun state => { state with entry.annotations := state.entry.annotations.push annotation }

/-! ## Entries -/

private def readField (raw : Bibtex.Entry) (field : Bibtex.Field) : ReadM Unit := do
  let { control, .. } ← read
  let { name, value, line } := field
  if value.isEmpty then return
  match name.splitOn "+an" with
  | [annotated, rest] =>
    if control.model.fields.contains annotated then
      return ← readAnnotations annotated (if rest.startsWith ":" then (rest.drop 1).copy else "default") name value
  | _ => pure ()
  let some model := control.model.fields[name]? | return
  match model.datatype with
  | .name =>
    let names ← readNames name value line
    -- Without a single name, "others" says nothing.
    unless names.hasMore && names.names.isEmpty do set name (.names names)
  | .date => readDate raw name value
  | .datePart => readDatePart raw name value
  | .range =>
    if isReference value then set name (.text value); return ← addReference name value
    let (ranges, isMalformed) := readRanges value
    if isMalformed then
      let { entry, .. } ← get
      warn s!"Range field '{name}' in entry '{entry.key}' is malformed, falling back to literal" (isShown := true)
    unless ranges.isEmpty do set name (.ranges ranges)
  | .option =>
    let items := splitCommas value
    if isReference value then addReference name value
    if name == "options" then
      modify fun state => { state with entry.options := readOptions control.entryOptions items }
    else set name (.items items)
  | _ =>
    if name == "isbn" && !isIsbn value then
      let { entry, .. } ← get
      warn s!"ISBN '{value}' in entry '{entry.key}' is invalid - run biber with '--validate_datamodel' for details."
    if model.isList then return ← set name (← readList name value line)
    if isReference value && !model.isSeparated then addReference name value
    if !model.isSeparated then return ← set name (.text value)
    let items := splitCommas value
    for item in items, k in [0:items.size] do
      if name == "xdata" then
        modify fun state => { state with entry.references := state.entry.references.push { field := name, key := item } }
      else if isReference item then addReference name item (some k)
    set name (.items items)

/-- Reads an entry whose fields were decoded and mapped. Returns nothing if it cannot be used. -/
def readEntry (context : Context) (raw : Bibtex.Entry) (number : Nat) : Option Entry × State :=
  let entry := { key := raw.key, type := raw.type, number }
  let (result, state) := ((raw.fields.forM (readField raw)).run context).run { entry }
  (match result with | .ok () => some state.entry | .error () => none, state)

end Fields

end Biber
