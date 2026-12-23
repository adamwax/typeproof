import Biber.Address
import Biber.Decode
import Biber.Encoding
import Biber.Sorting
import Biber.Uniqueness

/-!
# The reference list

What biblatex reads: the lists of a document with their entries in macros (section 4.2 of biblatex's manual). Each version of
it reads one format, which has changed several times since 2018.
-/

namespace Biber.Output

open Labels

/-- How characters are written. -/
structure Form where
  encoding : Encoding
  /-- Whether macros stand for characters wherever there are some. -/
  usesMacros : Bool := false

private structure Written where
  text : String := ""
  /-- The keys of the entries with characters that the encoding lacks. -/
  lacking : Array String := #[]

private abbrev Writer := ReaderT Form (StateM Written)

private def write (line : String) : Writer Unit :=
  modify fun written => { written with text := written.text ++ line ++ "\n" }

/-- Whether a line of an entry has only keys or a verbatim text, which get no macros because of characters elsewhere in the entry. -/
private def standsAlone (line : String) : Bool :=
  let line := line.trimAsciiStart
  ["\\entry{", "\\inset{", "\\set{", "\\verb "].any (line.startsWith ·)

/-- Writes something, with macros for its characters if the encoding lacks one of them. Returns whether it does. -/
private def writeEncoded (part : Writer Unit) : Writer Bool := do
  let { encoding, usesMacros } ← read
  if encoding.isUnicode then
    part
    return false
  let before := (← get).text
  modify ({ · with text := "" })
  part
  let { text, .. } ← get
  let isLacking := !usesMacros && !encoding.canWrite text
  let withMacros (line : String) : String := if standsAlone line && encoding.canWrite line then line else encode line
  let text := if usesMacros || isLacking then "\n".intercalate ((text.splitOn "\n").map withMacros) else text
  modify ({ · with text := before ++ text })
  return isLacking

/-- What the lines of an entry follow from. -/
structure Context where
  control : Control
  dataList : DataList
  /-- The keys of all entries of the section. References to others are left out. -/
  keys : Std.HashSet String
  item : Item

/-! ## Hashes -/

/-- All parts of a name, whatever the document says about names of the same person. -/
private def fullName (model : DataModel) (name : Name) : String :=
  String.join (model.nameParts.toList.map name.text)

/-- The checksum of a list. A macro at the end of a name swallows the letters of the next one. -/
private def hashList (names : Array String) (isCut : Bool) : String :=
  hash (Names.normalizeForHash (String.join names.toList) ++ if isCut then "+" else "")

/-! ## Names -/

/-- The parts that are the base of a name, and those that tell it from others where the base is not enough. -/
private def uniqueParts (context : Context) (list : NameList) (name : Name) : Array String × Array String :=
  let { control, dataList, item, .. } := context
  let template := templateFor control control.uniqueNameTemplates item.entry list name "uniquenametemplatename" dataList.uniqueNameTemplate
  let (base, others) := (template.filter (allows control item.entry list name)).partition (·.isBase)
  (base.map (·.part), others.map (·.part))

private def writtenOptions (models : Std.HashMap String OptionModel) (options : Options) : Array String :=
  (options.toArray.qsort (·.1 < ·.1)).filterMap fun (name, value) => do
    let model ← models[name]?
    guard model.isWritten
    return s!"{name}={if model.isBoolean then toString (value == "1") else value}"

/-- Initials with macros for the periods and spaces between them. -/
private def initialsText (initials : Array String) : String :=
  "\\bibinitdelim ".intercalate (initials.toList.map fun initial => initial.replace "-" "\\bibinithyphendelim " ++ "\\bibinitperiod")

private def writeName (context : Context) (field : String) (list : NameList) (name : Name) (uniqueness? : Option Uniqueness) : Writer Unit := do
  let { control, dataList, item, .. } := context
  let level := if control.version < 6 then "uniquename" else "un"
  let marks := uniqueness?.elim #[] fun { level := count, part } => #[s!"{level}={count}", s!"uniquepart={part}"]
  let hash := hash (identity control dataList item.entry field list name)
  let head := marks ++ writtenOptions control.nameOptions name.options ++ #[s!"hash={hash}"]
  write s!"        \{\{{",".intercalate head.toList}}\{%"
  let (base, others) := uniqueParts context list name
  let parts := control.model.nameParts.filterMap fun part => (name.parts[part]?).map (part, ·)
  let lines := parts.flatMap fun (part, { joined, initials, .. }) =>
    let marks := uniqueness?.toArray.filterMap fun { level, part := last } =>
      let isNeeded := (others.idxOf? part).any fun place => (others.idxOf? last).any (place <= ·)
      if base.contains part then none else some s!"{part}un={if isNeeded then level else 0}"
    #[s!"{part}=\{{joined}}", s!"{part}i=\{{initialsText initials}}"] ++ marks
  write (if lines.isEmpty then "}}%" else s!"           {",\n           ".intercalate lines.toList}}}%")

private def writeNames (context : Context) (field : String) (list : NameList) : Writer Unit := do
  let { control, item, .. } := context
  let isLabel := item.labelName? == some field
  if list.hasMore then
    write s!"      \\true\{more{field}}"
    if isLabel then write "      \\true{morelabelname}"
  let mark := if control.version < 6 then "uniquelist" else "ul"
  let marks := (if isLabel then item.uniqueList?.toArray else #[]).map fun count => s!"{mark}={count}"
  let options := marks ++ writtenOptions control.nameListOptions list.options
  write s!"      \\name\{{field}}\{{list.names.size}}\{{",".intercalate options.toList}}\{%"
  for name in list.names, k in [0:list.names.size] do
    let isMarked := isLabel && control.nameOption item.entry list name "uniquename" != "false"
    writeName context field list name (if isMarked then item.uniqueness[k]? else none)
  write "      }"

private def writeHashes (context : Context) (fields : Array (String × NameList)) : Writer Unit := do
  let { control, dataList, item, .. } := context
  let hashes (field : String) (list : NameList) : Array (String × String) :=
    let names := list.names.map (hashedText control dataList item.entry field list)
    let { cite, bib, .. } := item.visible.getD field {}
    let ignoresOthers := (list.options["nohashothers"]?).getD (control.option item.entry "nohashothers") == "1"
    let visible (count : Nat) : String := hashList (names.extract 0 count) (!ignoresOthers && (list.hasMore || count < names.size))
    let hasMore := !ignoresOthers && list.hasMore
    let raw := if control.version < 11 then #[] else #[("fullhashraw", hashList (list.names.map (fullName control.model)) hasMore)]
    #[("namehash", visible cite), ("fullhash", hashList names hasMore)] ++ raw ++ #[("bibnamehash", visible bib)]
  let hashesOf (field? : Option String) : Array (String × String) :=
    (field?.bind fun field => (item.entry.names? field).map (hashes field)).getD #[]
  let label := hashesOf item.labelName?
  let full := if item.fullName? == item.labelName? then label else hashesOf item.fullName?
  for name in ["namehash", "fullhash", "fullhashraw", "bibnamehash"] do
    let hashes := if name.startsWith "fullhash" then full else label
    if let some (_, value) := hashes.find? (·.1 == name) then write s!"      \\strng\{{name}}\{{value}}"
  for (field, list) in fields do
    let hashes := hashes field list
    for name in ["bibnamehash", "namehash", "fullhash", "fullhashraw"] do
      for (other, value) in hashes do if other == name then write s!"      \\strng\{{field}{name}}\{{value}}"

/-! ## Values -/

private def writeField (name value : String) : Writer Unit :=
  write s!"      \\field\{{name}}\{{value}}"

/-- A year without its sign. Whether it is before Christ says the field for its era. -/
private def withoutSign (year : String) : String :=
  year.toInt?.elim year (toString ·.natAbs)

private def writeTrue (name : String) : Writer Unit :=
  write s!"      \\true\{{name}}"

private def writeVerbatim (name value : String) : Writer Unit := do
  write s!"      \\verb\{{name}}"
  write s!"      \\verb {value}"
  write "      \\endverb"

private def writeList (field : String) (items : Array String) (hasMore : Bool) : Writer Unit := do
  if hasMore then writeTrue s!"more{field}"
  write s!"      \\list\{{field}}\{{items.size}}\{%"
  for item in items do write s!"        \{{item}}%"
  write "      }"

/-- The number of a page, which can be a Roman numeral. -/
private def pageNumber? (text : String) : Option Int := do
  let text := Numerals.toAscii text
  if !text.isEmpty && text.all Char.isDigit then text.toInt? else Numerals.roman? text

/-- Whether a text can be a number. -/
private def isPage (text : String) : Bool :=
  let isNumeral (c : Char) : Bool := "ivxlcdmIVXLCDM".toList.contains c
    || ["Nd", "Nl"].any fun kind => (Unicode.property? kind).any (·.contains c)
  !text.isEmpty && text.all isNumeral

/-- How many pages a range has. A shorter number at its end leaves out the first digits, as in `100-5`. -/
private def pageCount? : String × Option String → Option Int
  | (start, none) => if isPage start then some 1 else none
  | (start, some stop) => do
    guard (isPage start && isPage stop)
    let first ← pageNumber? start
    let last ← pageNumber? stop
    let digits := toString first
    let stop := Numerals.toAscii stop
    let end_ := if stop.all Char.isDigit then stop else toString last
    let last ← if end_.length < digits.length then ((digits.take (digits.length - end_.length)).copy ++ end_).toInt? else pure last
    return last - first + 1

private def writeRanges (field : String) (ranges : Array (String × Option String)) : Writer Unit := do
  writeField field ("\\bibrangessep ".intercalate (ranges.toList.map fun (start, stop?) =>
    start ++ stop?.elim "" fun stop => if stop.isEmpty then "\\bibrangedash" else s!"\\bibrangedash {stop}"))
  let count := (ranges.mapM pageCount?).elim (-1) (·.sum)
  write s!"      \\range\{{field}}\{{count}}"

/-- What there is to say about a date apart from its parts. -/
private def writeDateInfo (entry : Entry) (name : String) (info : DateInfo) : Writer Unit := do
  let { start, stop, unspecified? } := info
  let start_ := name ++ "date"
  let stop_ := name ++ "enddate"
  if let some value := unspecified? then writeField s!"{start_}unspecified" value
  let marks : List (String × (DateFlags → Bool)) :=
    [("julian", (·.isJulian)), ("circa", (·.isCirca)), ("uncertain", (·.isUncertain)), ("unknown", (·.isUnknown))]
  for (mark, isOn) in marks do
    if isOn start then writeTrue (start_ ++ mark)
    if isOn stop then writeTrue (stop_ ++ mark)
  if let some era := stop.era? then if entry.has (name ++ "endyear") then writeField s!"{stop_}era" era
  if let some era := start.era? then if entry.has (name ++ "year") then writeField s!"{start_}era" era

/-! ## Entries -/

/-- The fields about the label and the place of an entry. -/
private def writeLabels (context : Context) : Writer Unit := do
  let { item, dataList, .. } := context
  let number (field : String) : Writer Unit := do
    if let some number := item.numbers[field]? then writeField field (toString number)
  let test (name : String) : Writer Unit := do if item.tests.contains name then writeTrue name
  number "extraname"
  if let some label := item.labelAlpha? then writeField "labelalpha" label
  if let some (initial, hash) := item.sortInitial? then
    writeField "sortinit" initial
    writeField "sortinithash" hash
  number "extradate"
  if let some scope := item.dateScope? then writeField "extradatescope" scope
  if let some { source, .. } := item.labelDate? then writeField "labeldatesource" source
  unless dataList.labelPrefix.isEmpty || item.entry.has "shorthand" do writeField "labelprefix" dataList.labelPrefix
  number "extratitle"
  number "extratitleyear"
  number "extraalpha"
  if let some kind := item.entry.parentBy? then writeTrue s!"{kind}source"
  for name in ["singletitle", "uniquetitle", "uniquebaretitle", "uniquework", "uniqueprimaryauthor"] do test name
  if let some field := item.labelName? then writeField "labelnamesource" field
  if let some field := item.labelTitle? then writeField "labeltitlesource" field

/-- The set that an entry is in, or the members of a set. -/
private def setItems (entry : Entry) : List String :=
  entry.set?.elim (entry.items "entryset").toList ([·])

/-- Writes an entry set. Its members have everything else. -/
private def writeSet (context : Context) : Writer Unit := do
  let { item, dataList, .. } := context
  let { entry, .. } := item
  write s!"      \\set\{{",".intercalate (setItems entry)}}"
  if let some label := item.labelAlpha? then writeField "labelalpha" label
  if let some number := item.numbers["extraalpha"]? then writeField "extraalpha" (toString number)
  if let some (initial, hash) := item.sortInitial? then
    writeField "sortinit" initial
    writeField "sortinithash" hash
  unless dataList.labelPrefix.isEmpty do writeField "labelprefix" dataList.labelPrefix
  for field in ["label", "annotation", "shorthand"] do
    if let some value := entry.text? field then writeField field value
  let keywords := entry.items "keywords"
  unless keywords.isEmpty do write s!"      \\keyw\{{",".intercalate keywords.toList}}"

private def writeEntry (context : Context) : Writer Unit := do
  let { control, item, keys, .. } := context
  let { entry, .. } := item
  let { model, .. } := control
  let ofKind (condition : FieldModel → Bool) : Array (String × Value) :=
    model.names.filterMap fun name => do
      let field ← model.fields[name]?
      guard (field.isWritten && condition field)
      return (name, ← entry.value? name)
  let options := writtenOptions control.entryOptions entry.options
  write (s!"    \\entry\{{entry.key}}\{{entry.type}}\{{",".intercalate options.toList}}" ++ if control.version < 11 then "" else "{}")
  if entry.type == "set" then
    writeSet context
    return ← write "    \\endentry"
  unless (setItems entry).isEmpty do write s!"      \\inset\{{",".intercalate (setItems entry)}}"
  let names := (ofKind (·.datatype == .name)).filterMap fun (field, value) =>
    match value with
    | .names list => if list.names.isEmpty && !list.hasMore then none else some (field, list)
    | _ => none
  for (field, list) in names do writeNames context field list
  for (field, value) in ofKind (·.isList) do
    if let .list items hasMore := value then writeList field items hasMore
  writeHashes context names
  writeLabels context
  if let some original := entry.copyOf? then writeField "clonesourcekey" original
  for (field, value) in ofKind fun field => !field.isSeparated do
    if let .text value := value then
      match ((model.fields[field]?).map (·.datatype)).getD .literal with
      | .verbatim | .uri => continue
      | .entryKey => if keys.contains value then write s!"      \\strng\{{field}}\{{value}}"
      | _ => writeField field (if field.endsWith "year" then withoutSign value else value)
  for name in model.names do
    if (model.fields[name]?).any (·.datatype == .date) then
      let start := (name.dropSuffix "date").copy
      if let some info := entry.dates[start]? then writeDateInfo entry start info
  for (field, value) in ofKind fun field => field.isSeparated && field.datatype != .keyword do
    if let .items items := value then writeField field (",".intercalate items.toList)
  if item.isNocited then writeTrue "nocite"
  for (field, value) in ofKind (·.datatype == .range) do
    if let .ranges ranges := value then writeRanges field ranges
  for (field, value) in ofKind fun field => field.datatype == .verbatim || field.datatype == .uri do
    if let .text value := value then
      if (model.fields[field]?).any (·.datatype == .uri) then
        writeVerbatim s!"{field}raw" value
        writeVerbatim field (Address.encode (Unicode.trim value))
      else writeVerbatim field value
  for (_, value) in ofKind (·.datatype == .keyword) do
    if let .items items := value then write s!"      \\keyw\{{",".intercalate items.toList}}"
  let scope (annotation : Annotation) : String :=
    if !annotation.part.isEmpty then "part" else if !annotation.item.isEmpty then "item" else "field"
  let place (annotation : Annotation) : List String :=
    [scope annotation, annotation.field, annotation.name, annotation.item, annotation.part]
  for annotation in entry.annotations.qsort fun a b => place a < place b do
    let { field, name, item, part, isText, value } := annotation
    let scope := scope annotation
    write (if control.version < 5 then s!"      \\annotation\{{scope}}\{{field}}\{{item}}\{{part}}\{{value}}"
      else s!"      \\annotation\{{scope}}\{{field}}\{{name}}\{{item}}\{{part}}\{{if isText then 1 else 0}}\{{value}}")
  for warning in entry.warnings do write s!"      \\warn\{\\item {warning}}"
  write "    \\endentry"

/-! ## The file -/

/-- What goes into the file for a section. -/
structure Section where
  number : Nat
  keys : Std.HashSet String
  lists : Array (DataList × Array Item)
  aliases : Array (String × String)
  missing : Array String

/-- Puts lists in the order of the names of their templates. Bibliographies in the document's own order come last. -/
private def arrange (control : Control) (lists : Array (DataList × Array Item)) : List (DataList × Array Item) :=
  let isLast (list : DataList) : Bool := list.type == "entry" && list.sortingTemplate == control.ownSortingTemplate
  lists.toList.mergeSort fun (a, _) (b, _) =>
    if isLast a == isLast b then a.sortingTemplate ≤ b.sortingTemplate else isLast b

/-- Whether an entry is written and not only there for others. -/
private def isWritten (control : Control) (item : Item) : Bool :=
  !control.model.hiddenTypes.contains item.entry.type

private def writeSection (control : Control) (section_ : Section) : Writer Unit := do
  unless !section_.missing.isEmpty || section_.lists.any (·.2.any (isWritten control)) do return
  write ""
  write s!"\\refsection\{{section_.number}}"
  let { keys, .. } := section_
  for (dataList, items) in arrange control section_.lists do
    if items.isEmpty then continue
    write s!"  \\datalist[{dataList.type}]\{{dataList.name}}"
    for item in items do
      if isWritten control item then
        if ← writeEncoded (writeEntry { control, dataList, keys, item }) then
          modify fun written => { written with lacking := written.lacking.push item.entry.key }
    write "  \\enddatalist"
  for (name, key) in section_.aliases do write s!"  \\keyalias\{{name}}\{{key}}"
  for key in section_.missing do write s!"  \\missing\{{key}}"
  write "\\endrefsection"

/-- The format that biblatex reads, by the version of its control file. It reads no other one. -/
private def format (version : Nat) : String :=
  if version < 5 then "2.9" else if version < 6 then "3.0" else if version < 8 then "3.1" else if version < 11 then "3.2" else "3.3"

private def head (version : Nat) : String := "% $ biblatex auxiliary file $
% $ biblatex bbl format version " ++ format version ++ " $
% Do not modify the above lines!
%
% This is an auxiliary file used by the 'biblatex' package.
% This file may safely be deleted. It will be recreated by
% biber as required.
%
\\begingroup
\\makeatletter
\\@ifundefined{ver@biblatex.sty}
  {\\@latex@error
     {Missing 'biblatex' package}
     {The bibliography requires the 'biblatex' package.}
      \\aftergroup\\endinput}
  {}
\\endgroup
"

private def writePreambles (texts : Array String) : Writer Unit := do
  if texts.isEmpty then return
  write "\\preamble{%"
  for text in texts do write (text ++ "%")
  write "}\n"

/-- What goes into the `.bbl` file, and the keys of the entries with characters that its encoding lacks. The numbers of sections are in
the order of texts, so 10 comes before 2. -/
def file (control : Control) (form : Form) (preambles : Array String) (sections : Array Section) : ByteArray × Array String :=
  let sections := sections.qsort fun a b => toString a.number < toString b.number
  let writer : Writer Unit := do
    write (head control.version)
    discard <| writeEncoded (writePreambles preambles)
    sections.forM (writeSection control)
    write "\\endinput\n"
  let ((), { text, lacking }) := (writer.run form).run {}
  (form.encoding.encode text, lacking)

end Biber.Output
