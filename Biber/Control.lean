import Biber.Regex
import Biber.Transliteration
import Std.Data.HashMap
import Std.Data.HashSet
import Xml

/-!
# The control file

biblatex writes the options of a document, the templates of its style, the data model and the citations into a `.bcf` file.
-/

namespace Biber

open Xml (Element)

/-! ## Options -/

/-- Values of options. Those that are true or false have the values `1` and `0`. -/
abbrev Options := Std.HashMap String String

/-- An option that an entry, a list of names or a name can set. -/
structure OptionModel where
  isBoolean : Bool
  /-- Options that it stands for, with their values if they have fixed ones. -/
  standsFor : Array (String × Option String) := #[]
  /-- Whether it is written into the reference list. -/
  isWritten : Bool

/-- A choice of a value from several fields, such as those that a label is made of. -/
structure FieldChoice where
  name : String
  /-- Whether this is not a field but a text. -/
  isText : Bool := false

/-- What biblatex says for all entries, or for those of a type. -/
structure Settings where
  options : Options := {}
  choices : Std.HashMap String (Array FieldChoice) := {}
deriving Inhabited

/-! ## Templates -/

/-- A part of a name in a template. -/
structure PartTemplate where
  part : String
  /-- If it is there, the part is only used when an option such as `useprefix` has this value. -/
  use? : Option Bool := none
  isBase : Bool := false
  disambiguation : String := ""
  /-- Whether only the initials count for whether two names are of the same person. -/
  hashesInitials : Bool := false
  isPrefix : Bool := false
  isCompound : Bool := false
  width? : Option Nat := none
  isFromRight : Bool := false
  isText : Bool := false
  usesInitials : Bool := false

/-- How a value is cut or filled up to a width. -/
structure Shape where
  width? : Option Nat := none
  isFromRight : Bool := false
  padWidth? : Option Nat := none
  padsLeft : Bool := false
  padding : String := "0"

structure SortItem where
  name : String
  isText : Bool := false
  shape : Shape := {}

/-- One of the things that entries are sorted by. The first item that an entry has is used. -/
structure SortLevel where
  items : Array SortItem := #[]
  /-- Whether nothing after this counts for an entry that has one of the items. -/
  isFinal : Bool := false
  isDescending : Bool := false
  isCaseSensitive? : Option Bool := none
  upperFirst? : Option Bool := none
  locale? : Option String := none

structure SortingTemplate where
  name : String
  locale? : Option String := none
  levels : Array SortLevel := #[]
deriving Inhabited

/-- How names become keys for sorting. -/
structure NameKeyTemplate where
  name : String := ""
  /-- Which of the names in a list are used. -/
  visibility : String := "sort"
  keys : Array (Array PartTemplate) := #[]
deriving Inhabited

/-! ## Templates for labels -/

/-- How many characters of a field are in a label. -/
inductive LabelWidth
  | all
  | count (count : Nat)
  /-- As many as tell a name from all others, or a text from those of other entries. If `isEven`, all names at the same place in
  their lists get as many as the one that needs most. -/
  | unique (isEven : Bool)
  /-- As many as tell whole lists of names apart. -/
  | uniqueList

/-- Where a range of names ends. -/
inductive LastName
  | number (number : Nat)
  /-- The last name that is not cut off. -/
  | visible
  | last

/-- Which names of a list count, such as the second and the third. -/
structure NameRange where
  first : Nat := 1
  last : LastName := .visible

/-- A field or a text in the template for labels. -/
structure LabelPart where
  name : String
  /-- Whether the label ends here if the entry has the field. -/
  isFinal : Bool := false
  width : LabelWidth := .all
  isFromRight : Bool := false
  /-- The most characters that a name can have if as many are used as needed. -/
  maxWidth? : Option Nat := none
  /-- How many names have to need as many characters before all others get them, too. -/
  evenCount : Nat := 1
  padding? : Option String := none
  padsLeft : Bool := false
  isUpper : Bool := false
  isLower : Bool := false
  /-- How many names a list has to show for this part. -/
  nameCounts? : Option NameRange := none
  names : NameRange := {}
  separator : String := ""
  /-- Whether the sign for more names is missing. -/
  hidesOthers : Bool := false

/-! ## Data model -/

inductive Datatype
  | name | literal | key | verbatim | uri | integer | range | date | datePart | entryKey | keyword | option | code
deriving BEq, Inhabited

structure FieldModel where
  name : String
  isList : Bool := false
  isSeparated : Bool := false
  datatype : Datatype := .literal
  /-- Whether it may be there without a value. -/
  isNullable : Bool := false
  isWritten : Bool := true
deriving Inhabited

structure DataModel where
  fields : Std.HashMap String FieldModel := {}
  /-- The names of all fields in the order in which they are written. -/
  names : Array String := #[]
  /-- The types whose entries are not written. -/
  hiddenTypes : Array String := #[]
  /-- The fields that a set can have. -/
  setFields : Std.HashSet String := {}
  nameParts : Array String := #[]
  /-- What stands at the end of the names of fields for seasons and quarters. -/
  division : String := "yeardivision"
deriving Inhabited

/-! ## Sections and lists -/

/-- A citation of an entry in the document. -/
structure CitedKey where
  key : String
  order : Nat
  /-- The place among the keys of the same command. -/
  innerOrder : Nat
  isNocited : Bool := false

/-- An entry set that the document defines. -/
structure DynamicSet where
  key : String
  members : Array String

structure DataSource where
  /-- What the document calls it. This can be a pattern for the names of several files. -/
  name : String
  /-- The file, if its name is another one. -/
  file : String := name
  isRemote : Bool := false
  isGlob : Bool := false
  datatype : String := "bibtex"
  encoding? : Option String := none

structure Section where
  number : Nat
  sources : Array DataSource := #[]
  citations : Array CitedKey := #[]
  /-- The keys that are only cited with `\nocite`, in this section or in one before it. -/
  nocited : Std.HashSet String := {}
  sets : Array DynamicSet := #[]
  /-- The keys of citations and sets as they come in the file. -/
  order : Array String := #[]
  counts : Std.HashMap String Nat := {}
deriving Inhabited

/-- What entries must be like to be in a list. -/
inductive Filter
  | one (type value : String)
  | any (filters : Array Filter)
deriving Inhabited

/-- A list of entries that the document prints or takes citations from. -/
structure DataList where
  section_ : Nat
  name : String
  /-- `entry` for bibliographies and `list` for lists such as those of shorthands. -/
  type : String := "entry"
  sortingTemplate : String
  nameKeyTemplate : String := "global"
  labelPrefix : String := ""
  uniqueNameTemplate : String := "global"
  labelAlphaNameTemplate : String := "global"
  nameHashTemplate : String := "global"
  filters : Array Filter := #[]

/-! ## Cross-references -/

/-- What becomes of a field of a parent. -/
structure InheritedField where
  source : String
  target : String
  isSkipped : Bool := false
  /-- Whether it replaces a field that the child has. -/
  overrides? : Option Bool := none

/-- What entries of some types inherit from entries of others. A type can be `*` for any type. -/
structure InheritanceRule where
  /-- The types of the parent and the child. -/
  pairs : Array (String × String)
  fields : Array InheritedField := #[]
  /-- Whether a child also inherits fields that no rule is about. -/
  inheritsAll? : Option Bool := none
  overrides? : Option Bool := none
  /-- The tests for uniqueness, such as `singletitle`, that inherited fields don't count for. -/
  ignored? : Option (Array String) := none

structure Inheritance where
  defaults : InheritanceRule := { pairs := #[("*", "*")] }
  /-- What is different from the defaults for some types. -/
  exceptions : Array InheritanceRule := #[]
  rules : Array InheritanceRule := #[]
deriving Inhabited

/-- Whether a rule is for a parent and a child of some types. -/
def InheritanceRule.applies (rule : InheritanceRule) (parent child : String) : Bool :=
  rule.pairs.any fun (source, target) => (source == "*" || source == parent) && (target == "*" || target == child)

/-! ## The file -/

/-- What is left out of fields before they are used for something. -/
structure Removal where
  /-- The fields that it is for, or nothing if it is for all. -/
  fields? : Option (Array String) := none
  regex : Regex

/-- Leaves out of a field what it should not have. -/
def Removal.apply (removals : Array Removal) (field text : String) : String :=
  removals.foldl (init := text) fun text { fields?, regex } =>
    if fields?.all (·.contains field) then regex.remove text else text

/-- Fields that are sorted as if they were written in other letters. -/
structure SortScript where
  /-- The type of the entries that it is for, or `*` for all. -/
  type : String
  /-- The languages of the entries that it is for, or nothing if it is for all. -/
  languages : Array String
  /-- The fields that it is for, or nothing if it is for all. -/
  fields? : Option (Array String)
  way : Transliteration

/-- What a control file says. -/
structure Control where
  /-- The second number of its version, such as 11 in 3.11. It has been 3.4 since the end of 2017. -/
  version : Nat := 11
  /-- The options that are for Biber itself. -/
  program : Options := {}
  settings : Settings := {}
  typeSettings : Std.HashMap String Settings := {}
  /-- The options that can be set in an entry, a list of names, or a name. -/
  entryOptions : Std.HashMap String OptionModel := {}
  nameListOptions : Std.HashMap String OptionModel := {}
  nameOptions : Std.HashMap String OptionModel := {}
  model : DataModel := {}
  uniqueNameTemplates : Std.HashMap String (Array PartTemplate) := {}
  nameHashTemplates : Std.HashMap String (Array PartTemplate) := {}
  labelAlphaNameTemplates : Std.HashMap String (Array PartTemplate) := {}
  /-- Templates for alphabetic labels, by the type of the entry. -/
  labelAlphaTemplates : Std.HashMap String (Array (Array LabelPart)) := {}
  nameKeyTemplates : Std.HashMap String NameKeyTemplate := {}
  sortingTemplates : Std.HashMap String SortingTemplate := {}
  /-- Texts that entries are sorted by first, by the types of the entries. The one for all others has no type. -/
  presort : Std.HashMap String String := {}
  /-- Fields that entries of a type are not sorted by. -/
  sortExclusions : Std.HashMap String (Array String) := {}
  /-- Fields that entries of a type are sorted by although they are excluded for all types. -/
  sortInclusions : Std.HashMap String (Array String) := {}
  sortScripts : Array SortScript := #[]
  /-- What is not counted for the initials of names. -/
  noInits : Array Removal := #[]
  noSorts : Array Removal := #[]
  noLabels : Array Removal := #[]
  noNameStrings : Array Removal := #[]
  /-- The parts of a date that an extra letter is for, with several fields that a part can be in. -/
  extraDateScopes : Array (Array String) := #[]
  /-- Sets of fields that have names. -/
  fieldSets : Std.HashMap String (Array String) := {}
  inheritance : Inheritance := {}
  /-- The source maps, in the order in which they are run. -/
  maps : Array Element := #[]
  sections : Array Section := #[]
  /-- The places in the file with citations: the numbers of the sections and how many keys there are, or nothing for all. -/
  citationGroups : Array (Nat × Option Nat) := #[]
  lists : Array DataList := #[]

namespace Control

/-- The settings for entries of a type. -/
def settingsFor (control : Control) (type : String) : Settings :=
  control.typeSettings.getD type control.settings

/-- The same with everything in the order of one locale. -/
def inOrderOf (control : Control) (locale : String) : Control :=
  let { settings, sortingTemplates, .. } := control
  { control with
    settings := { settings with options := settings.options.insert "sortlocale" locale }
    sortingTemplates := sortingTemplates.map fun _ template =>
      { template with locale? := none, levels := template.levels.map ({ · with locale? := none }) } }

/-- The name of the template that the document sorts bibliographies by. -/
def ownSortingTemplate (control : Control) : String :=
  control.settings.options.getD "sortingtemplatename" "nty"

/-- The lists of a section. Every section has one in the document's own order, even if nothing prints it, because citations
outside of a context come from there. -/
def listsOf (control : Control) (section_ : Nat) : Array DataList :=
  let template := control.ownSortingTemplate
  let others := if control.version < 11 then "global/global" else "global/global/global"
  let usual : DataList := { section_, name := s!"{template}/global//{others}", sortingTemplate := template }
  let lists := control.lists.filter (·.section_ == section_)
  if lists.any fun { type, name, .. } => type == usual.type && name == usual.name then lists else lists.push usual

/-- The version of a control file, if it is one of those since 2018. -/
def version? (root : Element) : Option Nat := do
  let ["3", version] := (root.value "version").splitOn "." | none
  (← version.toNat?) |> fun version => if 4 <= version && version <= 11 then some version else none

private def isOne (value? : Option String) : Bool := value? == some "1"

/-- What options stand for in control files before version 3.6, which don't say it. -/
private def usualMeanings : List (String × String) := [
  ("nametemplates", "sortingnamekeytemplatename,uniquenametemplatename,labelalphanametemplatename"),
  ("dataonly", "uniquename=false,uniquelist=false,skipbib=true,skipbiblist=true,skiplab=true"),
  ("maxnames", "maxcitenames,maxbibnames,maxsortnames"),
  ("minnames", "mincitenames,minbibnames,minsortnames")]

/-- The options that biblatex does not need to know from the reference list. These control files don't say it either. -/
private def usualSecrets : List String := ["noinherit", "noroman", "presort", "uniquelist", "uniquename"]

private def optionScope (root : Element) (version : Nat) (type : String) : Std.HashMap String OptionModel :=
  let models := ((root.all "optionscope").filter (·.value "type" == type)).flatMap (·.all "option")
  .ofList (models.toList.map fun element =>
    let meaning := if version < 6 then (usualMeanings.lookup element.text).getD "" else element.value "backendin"
    let standsFor := (meaning.splitOn ",").filter (!·.isEmpty)
    (element.text, {
      /- These two only had other values than true and false in the manual before version 3.6. -/
      isBoolean := element.value "datatype" == "boolean" && !["uniquelist", "uniquename"].contains element.text
      standsFor := standsFor.toArray.map fun item =>
        match item.splitOn "=" with
        | [name, value] => (name, some value)
        | _ => (item, none)
      isWritten := if version < 6 then !usualSecrets.contains element.text else isOne (element.value? "backendout") }))

/-- What a value means. Before version 3.6, some options have numbers in control files. -/
private def readValue (option value : String) : String :=
  let values := match option with
    | "uniquename" => ["false", "init", "full", "allinit", "allfull", "mininit", "minfull"]
    | "uniquelist" => ["false", "true", "minyear"]
    | _ => []
  (value.toNat?.bind (values[·]?)).getD value

/-- Reads the options for all entries or for those of a type. -/
private def readSettings (element : Element) : Settings :=
  (element.all "option").foldl (init := {}) fun settings option =>
    let key := ((option.first? "key").map (·.text)).getD ""
    if option.value "type" == "multivalued" then
      let choices := (option.all "value").map fun value =>
        ({ name := value.text, isText := value.value "type" == "string" } : FieldChoice)
      { settings with choices := settings.choices.insert key choices }
    else { settings with options := settings.options.insert key (readValue key (((option.first? "value").map (·.text)).getD "")) }

private def commaSeparated (text : String) : Array String :=
  (((text.splitOn ",").map (·.trimAscii.copy)).filter (!·.isEmpty)).toArray

private def partTemplate (element : Element) : PartTemplate where
  part := element.text
  use? := (element.value? "use").map (· == "1")
  isBase := isOne (element.value? "base")
  disambiguation := element.value "disambiguation"
  hashesInitials := element.value "hashscope" == "init"
  isPrefix := isOne (element.value? "pre")
  isCompound := isOne (element.value? "substring_compound")
  width? := (element.value "substring_width").toNat?
  isFromRight := element.value "substring_side" == "right"
  isText := element.value "type" == "literal"
  usesInitials := isOne (element.value? "inits")

/-- Templates for names, by their own names. -/
private def nameTemplates (root : Element) (name : String) : Std.HashMap String (Array PartTemplate) :=
  .ofList ((root.all name).toList.map fun template => (template.value "name", (template.all "namepart").map partTemplate))

/-- Templates for checksums of names. Other than the manual says, parts without a scope don't count, and the order is that of
the data model. -/
private def hashTemplates (root : Element) (model : DataModel) : Std.HashMap String (Array PartTemplate) :=
  .ofList ((root.all "namehashtemplate").toList.map fun template =>
    let parts := (template.all "namepart").filter fun part => ["full", "init"].contains (part.value "hashscope")
    (template.value "name", model.nameParts.filterMap fun name => (parts.find? (·.text == name)).map partTemplate))

/-- Reads a range such as `2-3`, `2-` or `-+`, in which a plus sign is for the last name that is not cut off. -/
private def nameRange (text : String) : NameRange :=
  let parts := (text.toList.splitOnP Unicode.dashes.get.contains).map String.ofList
  { first := if parts.length > 1 then ((parts.head?.bind (·.toNat?)).getD 1) else 1
    last := match parts.getLast?.getD "" with
      | "" => .last
      | "+" => .visible
      | number => .number ((number.toNat?).getD 0) }

private def labelPart (element : Element) : LabelPart where
  name := element.text
  isFinal := isOne (element.value? "final")
  width := match element.value "substring_width" with
    | "v" => .unique false
    | "vf" => .unique true
    | "l" => .uniqueList
    | count => (count.toNat?).elim .all fun count => .count (max count 1)
  isFromRight := element.value "substring_side" == "right"
  maxWidth? := (element.value "substring_width_max").toNat?
  evenCount := ((element.value "substring_fixed_threshold").toNat?).getD 1
  padding? := element.value? "pad_char"
  padsLeft := element.value "pad_side" == "left"
  isUpper := isOne (element.value? "uppercase")
  isLower := isOne (element.value? "lowercase")
  nameCounts? := ((element.value? "ifnames").filter (· != "0")).map fun counts =>
    nameRange (if (counts.toNat?).isSome then s!"{counts}-{counts}" else counts)
  names := (element.value? "names").elim {} nameRange
  separator := element.value "namessep"
  hidesOthers := isOne (element.value? "noalphaothers")

private def sortItem (element : Element) : SortItem where
  name := element.text
  isText := isOne (element.value? "literal")
  shape :=
    let has (name : String) : Bool := (element.value? name).isSome
    let isCut := has "substring_width" || has "substring_side"
    let isPadded := has "pad_width" || has "pad_side" || has "pad_char"
    { width? := if isCut then some (((element.value "substring_width").toNat?).getD 4) else none
      isFromRight := element.value "substring_side" == "right"
      padWidth? := if isPadded then some (((element.value "pad_width").toNat?).getD 4) else none
      padsLeft := element.value "pad_side" != "right"
      padding := (element.value? "pad_char").getD "0" }

private def sortingTemplate (element : Element) : SortingTemplate where
  name := element.value "name"
  locale? := element.value? "locale"
  levels := (element.all "sort").map fun sort => {
    items := (sort.all "sortitem").map sortItem
    isFinal := isOne (sort.value? "final")
    isDescending := sort.value "sort_direction" == "descending"
    isCaseSensitive? := (sort.value? "sortcase").map (· == "1")
    upperFirst? := (sort.value? "sortupper").map (· == "1")
    locale? := sort.value? "locale" }

private def nameKeyTemplate (element : Element) : NameKeyTemplate where
  name := element.value "name"
  visibility := (element.value? "visibility").getD "sort"
  keys := (element.all "keypart").map fun key => (key.all "part").map partTemplate

private def datatype : String → Datatype
  | "name" => .name
  | "key" => .key
  | "verbatim" => .verbatim
  | "uri" => .uri
  | "integer" => .integer
  | "range" => .range
  | "date" => .date
  | "datepart" => .datePart
  | "entrykey" => .entryKey
  | "keyword" => .keyword
  | "option" => .option
  | "code" => .code
  | _ => .literal

private def dataModel (root : Element) : DataModel :=
  let models := (root.all "datamodel")
  let within (name : String) : Array Element := models.flatMap fun model => (model.all name).flatMap (·.children)
  let fields := Std.HashMap.ofList <| (within "fields").toList.map fun element => (element.text, {
    name := element.text
    isList := element.value "fieldtype" == "list"
    isSeparated := element.value "format" == "xsv"
    datatype := datatype (element.value "datatype")
    isNullable := element.value "nullok" == "true"
    isWritten := element.value "skip_output" != "true" : FieldModel })
  let setFields := (models.flatMap (·.all "entryfields")).foldl (init := ({} : Std.HashSet String)) fun known group =>
    let types := group.texts "entrytype"
    if types.isEmpty || types.contains "set" then known.insertMany (group.texts "field") else known
  { fields
    names := fields.keysArray.qsort (· < ·)
    hiddenTypes := ((within "entrytypes").filter (·.value "skip_output" == "true")).map (·.text)
    setFields
    nameParts := ((within "constants").findRev? (·.value "name" == "nameparts")).elim #[] (commaSeparated ·.text)
    division := if fields.contains "yeardivision" then "yeardivision" else "season" }

/-- The key in an element, with its characters composed as the keys in files are. -/
private def keyOf (element : Element) : String :=
  Unicode.nfc element.text

private def citedKey (element : Element) : CitedKey where
  key := keyOf element
  order := ((element.value "order").toNat?).getD 0
  innerOrder := ((element.value "intorder").toNat?).getD 0
  isNocited := isOne (element.value? "nocite")

private def dataSource (element : Element) : DataSource where
  name := element.text
  isRemote := element.value "type" == "remote"
  isGlob := element.value "glob" == "true"
  datatype := (element.value? "datatype").getD "bibtex"
  encoding? := element.value? "encoding"

/-- The sections of the document. The citations of one can be in several places of the file. -/
private def readSections (root : Element) : Array Section :=
  let number (element : Element) (name : String) : Nat := ((element.value name).toNat?).getD 0
  let groups := root.all "section"
  let numbers := groups.foldl (init := #[]) fun numbers group =>
    let next := number group "number"
    if numbers.contains next then numbers else numbers.push next
  let citations := groups.flatMap fun group => ((group.all "citekey").filter (·.value "type" != "set")).map fun key =>
    (number group "number", citedKey key)
  let (nocited, _) := citations.foldl (init := (({} : Std.HashMap Nat (Std.HashSet String)), ({} : Std.HashSet String)))
    fun (nocited, cited) (number, { key, isNocited, .. }) =>
      let own := nocited.getD number {}
      if !isNocited then (nocited.insert number (own.erase key), cited.insert key)
      else if cited.contains key then (nocited, cited) else (nocited.insert number (own.insert key), cited)
  numbers.map fun next =>
    let keys := (groups.filter (number · "number" == next)).flatMap (·.children)
    let sets := keys.filter fun key => key.name == "citekey" && key.value "type" == "set"
    { number := next
      sources := ((root.all "bibdata").filter (number · "section" == next)).flatMap fun data =>
        (data.all "datasource").map dataSource
      citations := (citations.filter (·.1 == next)).map (·.2)
      nocited := nocited.getD next {}
      sets := sets.map fun set => {
        key := keyOf set
        members := ((Unicode.nfc (set.value "members")).splitOn ",").toArray.map (·.trimAscii.copy) }
      order := (keys.filter (·.name == "citekey")).map keyOf
      counts := .ofList ((keys.filter (·.name == "citekeycount")).toList.map fun count => (keyOf count, number count "count")) }

private partial def filter (element : Element) : Filter :=
  if element.name == "filteror" then .any (element.children.map filter) else .one (element.value "type") element.text

private def dataList (element : Element) : DataList where
  section_ := ((element.value "section").toNat?).getD 0
  name := element.value "name"
  type := element.value "type"
  sortingTemplate := element.value "sortingtemplatename"
  nameKeyTemplate := element.value "sortingnamekeytemplatename"
  labelPrefix := element.value "labelprefix"
  uniqueNameTemplate := element.value "uniquenametemplatename"
  labelAlphaNameTemplate := element.value "labelalphanametemplatename"
  nameHashTemplate := (element.value? "namehashtemplatename").getD "global"
  filters := element.children.map filter

/-- The places with citations. A key that a section has had before does not count again, but one that is cited after the document
has defined a set with it does, unless only `\nocite` asks for it. -/
private def readCitationGroups (root : Element) : Array (Nat × Option Nat) :=
  let known : Std.HashMap Nat (Std.HashSet (String × Bool)) := {}
  let (groups, _) := (root.all "section").foldl (init := (#[], known)) fun (groups, known) group =>
    let number := ((group.value "number").toNat?).getD 0
    let before := known.getD number {}
    let after := (group.all "citekey").foldl (init := before) fun known element =>
      let { key, isNocited, .. } := citedKey element
      let isSet := element.value "type" == "set"
      if (isNocited || isSet) && known.contains (key, !isSet) then known else known.insert (key, isSet)
    let hasAll := (group.texts "citekey").contains "*"
    (groups.push (number, if hasAll then none else some (after.size - before.size)), known.insert number after)
  groups

private def inheritanceRule (element : Element) (pairs : Array Element) : InheritanceRule where
  pairs := pairs.map fun pair => (pair.value "source", pair.value "target")
  fields := (element.all "field").map fun field => {
    source := field.value "source"
    target := field.value "target"
    isSkipped := field.value "skip" == "true"
    overrides? := (field.value? "override_target").map (· == "true") }
  inheritsAll? := (element.value? "inherit_all").map (· == "true")
  overrides? := (element.value? "override_target").map (· == "true")
  ignored? := (element.value? "ignore").map commaSeparated

private def readInheritance (root : Element) : Inheritance :=
  match root.first? "inheritance" with
  | none => {}
  | some element =>
    let defaults := (element.first? "defaults").getD default
    { defaults := { inheritanceRule defaults #[] with pairs := #[("*", "*")] }
      exceptions := (defaults.all "type_pair").map fun pair => inheritanceRule pair #[pair]
      rules := (element.all "inherit").map fun rule => inheritanceRule rule (rule.all "type_pair") }

/-- The fields of the sets that a style or document defines. A set can have single fields, or all fields of a kind. -/
private def readFieldSets (root : Element) (model : DataModel) : Std.HashMap String (Array String) :=
  .ofList ((root.all "datafieldset").toList.map fun set =>
    (set.value "name", (set.all "member").flatMap fun member =>
      match member.value? "field" with
      | some field => #[field]
      | none => model.names.filter fun name => (model.fields[name]?).any fun field =>
        (member.value? "datatype").all (field.datatype == datatype ·) && (member.value? "fieldtype").all fun type => field.isList == (type == "list")))

/-- Reads elements such as `nosorts`, which have elements such as `nosort` in them. `default` are the fields and patterns
that count if there are none. -/
private def removals (root : Element) (fieldSets : Std.HashMap String (Array String)) (name : String)
    (default_ : List (String × String) := []) : Array Removal :=
  let own := ((root.all (name ++ "s")).flatMap (·.all name)).toList.map fun element => (element.value "field", element.value "value")
  ((if own.isEmpty then default_ else own).filterMap fun (field, pattern) => do
    let regex ← (Regex.parse pattern).toOption
    return { fields? := if field.isEmpty then none else some (fieldSets.getD field #[field]), regex }).toArray

/-- Prefixes such as `al-`, and signs for sounds. -/
private def ignoredInNames (prefix_ : String) : List String := [prefix_, "[\\x{2bf}\\x{2018}]"]

/-- What names are compared by. Before version 3.11, control files don't say it. -/
private def usualNameHash : Array PartTemplate :=
  #["family", "given", "prefix", "suffix"].map ({ part := · })

/-- What entries have to have in common to get an `extradate`. Before version 3.9, control files don't say it. -/
private def usualDateContext : Array FieldChoice :=
  #["labelname", "labeltitle"].map ({ name := · })

/-- Reads the root element of a control file. -/
def ofElement (root : Element) (version : Nat) : Control :=
  let settings := (root.all "options").filter (·.value "component" == "biblatex")
  let (all, byType) := settings.partition (·.value "type" == "global")
  let model := dataModel root
  let fieldSets := readFieldSets root model
  let byEntryType (name inner : String) : Std.HashMap String (Array String) :=
    .ofList ((root.all name).toList.map fun element => (element.value "type", element.texts inner))
  let global := (all[0]?.map readSettings).getD {}
  { version
    program := ((root.all "options").filter (·.value "component" == "biber")).foldl (init := {}) fun options element =>
      options.insertMany (readSettings element).options
    settings := { global with choices := global.choices.insertIfNew "extradatecontext" usualDateContext }
    typeSettings := .ofList (byType.toList.map fun element => (element.value "type", readSettings element))
    entryOptions := optionScope root version "ENTRY"
    nameListOptions := optionScope root version "NAMELIST"
    nameOptions := optionScope root version "NAME"
    model
    uniqueNameTemplates := nameTemplates root "uniquenametemplate"
    nameHashTemplates := (hashTemplates root model).insertIfNew "global" usualNameHash
    labelAlphaNameTemplates := nameTemplates root "labelalphanametemplate"
    labelAlphaTemplates := .ofList ((root.all "labelalphatemplate").toList.map fun template =>
      (template.value "type", (template.all "labelelement").map fun element => (element.all "labelpart").map labelPart))
    nameKeyTemplates := .ofList ((root.all "sortingnamekeytemplate").toList.map fun template =>
      (template.value "name", nameKeyTemplate template))
    sortingTemplates := .ofList ((root.all "sortingtemplate").toList.map fun template =>
      (template.value "name", sortingTemplate template))
    presort := .ofList ((root.all "presort").toList.map fun element => (element.value "type", element.text))
    sortExclusions := byEntryType "sortexclusion" "exclusion"
    sortInclusions := byEntryType "sortinclusion" "inclusion"
    sortScripts := (root.all "transliteration").flatMap fun element => (element.all "translit").filterMap fun rule => do
      let target := rule.value "target"
      return {
        type := element.value "entrytype"
        languages := (commaSeparated (rule.value "langids")).map Unicode.lowerCase
        fields? := if target == "*" then none else some (fieldSets.getD target #[target])
        way := ← Transliteration.ofNames? (rule.value "from") (rule.value "to") }
    noInits := removals root fieldSets "noinit" ((ignoredInNames "\\b\\p{Ll}{2}\\p{Pd}(?=\\S)").map ("", ·))
    noSorts := removals root fieldSets "nosort" ((ignoredInNames "\\A\\p{L}{2}\\p{Pd}(?=\\S)").map ("setnames", ·))
    /- Other than the manual says, dashes stay. -/
    noLabels := removals root fieldSets "nolabel" [("", "[\\p{Pc}\\p{Ps}\\p{Pe}\\p{Pi}\\p{Pf}\\p{Po}\\p{S}\\p{C}]+")]
    noNameStrings := removals root fieldSets "nonamestring"
    extraDateScopes := (root.all "extradatespec").flatMap fun element => (element.all "scope").map (·.texts "field")
    fieldSets
    inheritance := readInheritance root
    maps := (root.all "sourcemap").flatMap (·.all "maps")
    sections := readSections root
    citationGroups := readCitationGroups root
    lists := (root.all "datalist").map dataList }

end Control

end Biber
