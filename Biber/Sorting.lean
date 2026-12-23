import Biber.Collation
import Biber.Labels
import Biber.Library
import Biber.Locale
import Biber.Numerals
import Biber.Plain

/-!
# Sorting

A template says what entries are sorted by: a list of levels, each with some fields of which the first counts that an entry has
(section 4.5.6 of biblatex's manual).
-/

namespace Biber.Sorting

open Labels

/-! ## Texts -/

/-- Stands at the end of a list from which something is left out, so that it comes after those that go on. -/
private def endMark : String := .singleton (.ofNat 0x10FFFD)

/-- What a text is sorted by: it without macros, braces, and more than one space at a time. -/
def plain (text : String) : String :=
  let text := Plain.withoutMacros (Plain.withoutTies (Unicode.nfd text))
  Unicode.nfc (Unicode.withSingleSpaces (text.foldl (init := "") fun result c => if c == '{' || c == '}' then result else result.push c))

private def fill (text : String) (width : Nat) (padding : String := " ") : String :=
  String.join (List.replicate (width - text.length) padding)

/-- Cuts a text or fills it up. -/
private def reshape (shape : Shape) (text : String) : String :=
  let text := match shape.width? with
    | some width => if shape.isFromRight then (text.takeEnd width).copy else (text.take width).copy
    | none => text
  match shape.padWidth? with
  | some width => let more := fill text width shape.padding; if shape.padsLeft then more ++ text else text ++ more
  | none => text

/-! ## Values -/

/-- What sorting needs to know apart from the entry. -/
structure Context where
  control : Control
  dataList : DataList
  /-- The width of the longest part of each kind in the names of the section, for whole parts and for initials. -/
  widths : Std.HashMap (String × Bool) Nat := {}
  /-- The place of the first citation of an entry, and the one within its command. -/
  orders : Std.HashMap String (Nat × Option Nat) := {}
  counts : Std.HashMap String Nat := {}

/-- The widths of the longest parts of the names in some entries. -/
def widths (entries : Std.HashMap String Entry) : Std.HashMap (String × Bool) Nat :=
  let add (widths : Std.HashMap (String × Bool) Nat) (part : String) (isInitials : Bool) (text : String) :=
    widths.alter (part, isInitials) fun width? => some (max (width?.getD 0) (Unicode.nfd text).length)
  entries.fold (init := {}) fun widths _ entry => entry.fields.fold (init := widths) fun widths _ value =>
    match value with
    | .names { names, hasMore, .. } =>
      let widths := names.foldl (init := widths) fun widths name => name.parts.fold (init := widths) fun widths part { text, initials, .. } =>
        add (add widths part false text) part true (String.join initials.toList)
      /- The words at the end of a list count as a name here. -/
      if hasMore then add (add widths "family" false "others") "family" true "o" else widths
    | _ => widths

/-- Where the entries of a section are first cited. With `\nocite{*}`, those that were not cited before it follow in the order
of the files. -/
def orders (section_ : Section) (keys : Array String) : Std.HashMap String (Nat × Option Nat) :=
  let first := section_.citations.foldl (init := ({} : Std.HashMap String (Nat × Option Nat))) fun orders { key, order, innerOrder, .. } =>
    orders.insertIfNew key (order, some innerOrder)
  match first["*"]? with
  | none => first
  | some (all, _) =>
    let last := first.fold (init := 0) fun last _ (order, _) => max last order
    keys.zipIdx.foldl (init := first) fun orders (key, place) =>
      match first[key]? with
      /- Before version 3.9, the star is not counted, and all keys that are cited come before the others. -/
      | some (order, inner?) => if all == 0 || order < all then orders else orders.insert key (last + place + 1, inner?)
      | none => orders.insert key (last + place + 1, none)

/-- What a list of names is sorted by. -/
private def nameKey (context : Context) (item : Item) (field : String) (list : NameList) : String := Id.run do
  let { control, dataList, widths, .. } := context
  let templateFor (name : Name) : NameKeyTemplate :=
    let own := control.nameOption item.entry list name "sortingnamekeytemplatename"
    control.nameKeyTemplates.getD (if own.isEmpty then dataList.nameKeyTemplate else own) {}
  let visible := item.visible.getD field {}
  let count := if (templateFor {}).visibility == "cite" then visible.cite else visible.sort
  let mut result := ""
  for name in list.names.extract 0 count do
    for part in (templateFor name).keys.flatten do
      if part.isText then result := result ++ part.part
      else if let some { text, initials, .. } := name.part? part.part then
        if allows control item.entry list name part then
          let text := plain (Removal.apply control.noSorts field (if part.usesInitials then String.join initials.toList else text))
          result := result ++ text ++ fill text (widths.getD (part.part, part.usesInitials) 0)
  let ignoresOthers := (list.options["nosortothers"]?).getD (control.option item.entry "nosortothers") == "1"
  return if count < list.names.size && !ignoresOthers then result ++ endMark else result

/-- What a list of texts is sorted by. -/
private def listKey (control : Control) (entry : Entry) (field : String) (items : Array String) (hasMore : Bool) : String :=
  let items := if hasMore then items.push "others" else items
  let isCut := items.size > control.number entry "maxitems"
  let items := if isCut then items.extract 0 (control.number entry "minitems") else items
  "!".intercalate (items.toList.map fun item => plain (Removal.apply control.noSorts field item)) ++ if isCut then endMark else ""

/-- Fields that are not in the `.bib` file but can be sorted by. -/
private def isSpecial (field : String) : Bool :=
  ["citecount", "citeorder", "entrykey", "entrytype", "intciteorder", "labelalpha", "labelname", "labeltitle", "labelyear", "labelmonth",
    "labelday", "presort"].contains field

private def isNumeric (model : DataModel) (field : String) : Bool :=
  ["citecount", "citeorder", "intciteorder", "labelyear", "labelmonth", "labelday"].contains field ||
    (model.fields[field]?).any fun { datatype, .. } => datatype == .integer || datatype == .datePart

/-- Whether entries can be sorted by a field at all. -/
def isSortable (model : DataModel) (field : String) : Bool :=
  isSpecial field || (model.fields[field]?).any fun { datatype, isSeparated, .. } =>
    !isSeparated && ![.range, .date, .entryKey, .keyword, .option, .code].contains datatype

/-- Whether an item of a template is a text. Before version 3.6, control files don't mark them. -/
private def isText (control : Control) (item : SortItem) : Bool :=
  item.isText || control.version < 6 && !isSortable control.model item.name

/-- What an entry is sorted by in other letters, if the document says so. -/
private def inScript (control : Control) (entry : Entry) (field text : String) : String :=
  let language := Unicode.lowerCase ((entry.text? "langid").getD "")
  let script? := control.sortScripts.find? fun { type, languages, fields?, .. } =>
    (type == "*" || type == entry.type) && (languages.isEmpty || languages.contains language) && fields?.all (·.contains field)
  script?.elim text (·.way.apply text)

/-- What an entry has in a field. -/
private def fieldValue? (context : Context) (item : Item) (field : String) : Option String := do
  let { control, orders, counts, .. } := context
  let { entry, .. } := item
  let text (field value : String) : String :=
    if isNumeric control.model field then
      let isRoman := control.option entry "noroman" != "1" && !value.isEmpty
      ((Numerals.number? value <|> if isRoman then Numerals.roman? value else none).map toString).getD value
    else plain (Removal.apply control.noSorts field value)
  let ofEntry (field : String) : Option String := do
    let text ← match ← entry.value? field with
      | .names list => if control.option entry s!"use{field}" == "0" then none else some (nameKey context item field list)
      | .list items hasMore => some (listKey control entry field items hasMore)
      | .text value => some (text field value)
      | _ => none
    return if isNumeric control.model field then text else inScript control entry field text
  match field with
  | "presort" =>
    let byType := (control.presort[entry.type]? <|> control.presort[""]?).getD ""
    return (entry.text? "presort").getD ((entry.options["presort"]?).getD byType)
  | "entrykey" => return entry.key
  | "entrytype" => return entry.type
  | "citeorder" => return toString (← orders[entry.key]?).1
  | "intciteorder" => return toString (← (← orders[entry.key]?).2)
  | "citecount" => return ((counts[entry.key]?).map toString).getD "-1"
  | "labelalpha" => item.sortLabelAlpha?
  | "labelname" => ofEntry (← item.labelName?)
  | "labeltitle" => ofEntry (← item.labelTitle?)
  | "labelyear" => text "year" (← item.datePart? "year")
  | "labelmonth" => text "month" (← item.datePart? "month")
  | "labelday" => text "day" (← item.datePart? "day")
  | _ => ofEntry field

/-- Whether entries of a type are not sorted by a field. -/
private def isExcluded (control : Control) (type field : String) : Bool :=
  let has (table : Std.HashMap String (Array String)) (type : String) : Bool := (table[type]?).any (·.contains field)
  (has control.sortExclusions type || has control.sortExclusions "*") && !has control.sortInclusions type

/-- What an entry has for a part of a template. -/
private def value? (context : Context) (item : Item) (part : SortItem) : Option String :=
  if isText context.control part then some part.name
  else if isExcluded context.control item.entry.type part.name then none
  else ((fieldValue? context item part.name).map (reshape part.shape)).filter (!·.isEmpty)

/-- What an entry is sorted by at each level of a template. After a final level that it has a value for, this value is used
for all others. -/
def values (context : Context) (template : SortingTemplate) (item : Item) : Array String :=
  let valueOf? (level : SortLevel) : Option String := level.items.findSome? (value? context item)
  (template.levels.foldl (init := (#[], none)) fun (values, final?) level =>
    match final? with
    | some value => (values.push value, final?)
    | none =>
      let value? := valueOf? level
      if level.isFinal then (values.push "", value?) else (values.push (value?.getD ""), none)).1

/-- The fields that a template would sort entries by although nothing can be sorted by them, for each entry that has nothing
better. -/
def unsortable (context : Context) (template : SortingTemplate) (items : Array Item) : Array String :=
  let isUnsortable (item : SortItem) : Bool := !isText context.control item && !isSortable context.control.model item.name
  if !template.levels.any (·.items.any isUnsortable) then #[] else
  items.flatMap fun item => template.levels.flatMap fun level =>
    let tried := level.items.takeWhile fun part => (value? context item part).isNone
    (tried.filter fun part => isUnsortable part && !isExcluded context.control item.entry.type part.name).map (·.name)

/-! ## Order -/

/-- What two entries are compared by at a level. -/
private inductive Key
  | text (bytes : ByteArray)
  /-- What is not a number comes after all numbers. -/
  | number (value? : Option Int)

private def compareBytes (a b : ByteArray) : Ordering :=
  go 0 (a.size + 1)
where
  go (k fuel : Nat) : Ordering :=
    match fuel with
    | 0 => .eq
    | fuel + 1 =>
      if h : k < a.size then
        if h' : k < b.size then (compare a[k] b[k]).then (go (k + 1) fuel) else .gt
      else if k < b.size then .lt else .eq

private def Key.compare : Key → Key → Ordering
  | .text a, .text b => compareBytes a b
  | .number (some a), .number (some b) => Ord.compare a b
  | .number (some _), .number none => .lt
  | .number none, .number (some _) => .gt
  | _, _ => .eq

private def isNumericLevel (model : DataModel) (level : SortLevel) : Bool :=
  level.items[0]?.any fun { name, isText, .. } => !isText && isNumeric model name

/-- The characters that nothing is filed under, such as punctuation. -/
private def withoutInitial : Thunk CharSet := Thunk.mk fun _ =>
  ["P", "S", "C"].foldl (init := {}) fun set name => set.union ((Unicode.property? name).getD {})

private def separators : Thunk CharSet := Thunk.mk fun _ => (Unicode.property? "Z").getD {}

/-- The first character of what an entry is sorted by and the hash of its weights, by which reference lists are divided. They are
missing if a template has only one level and the entry has nothing for it. -/
private def initial? (collator : Collator) (template : SortingTemplate) (values : Array String) : Option (String × String) :=
  let isPresort := (template.levels[0]?).any (·.items.any (·.name == "presort"))
  let text := ",".intercalate (if isPresort then values.extract 1 else values).toList
  if text.isEmpty && !isPresort then none else
  let text := if isPresort then (text.dropWhile (· == ',')).copy else text
  /- A zero alone counts as nothing. -/
  let text := if text == "0" then "" else Plain.withoutMacros text
  let text := (Unicode.nfd text).toList.filter (!withoutInitial.get.contains ·)
  let text := Unicode.nfc (.ofList (text.dropWhile separators.get.contains))
  let first := String.ofList (Names.firstCluster text.toList).1
  some (first, hash (collator.primaryText (Unicode.nfd first)))

/-- The locale whose order a template follows. -/
def locale (control : Control) (template : SortingTemplate) : String :=
  Locale.ofLanguage (template.locale?.getD (control.settings.options.getD "sortlocale" "english"))

/-- Puts entries in the order that a template describes. -/
def sort (context : Context) (template : SortingTemplate) (items : Array Item) : Array Item :=
  let { control, .. } := context
  let isOn (name : String) : Bool := control.program.getD name "1" == "1"
  let tailoring (locale : String) : Collation.Tailoring := (Locale.tailoring? locale).getD {}
  let collator : Collator :=
    { tailoring := tailoring (locale control template), upperFirst := isOn "sortupper", isCaseSensitive := isOn "sortcase" }
  let levels := template.levels.map fun level => (level, isNumericLevel control.model level, {
    tailoring := level.locale?.elim collator.tailoring (tailoring ∘ Locale.ofLanguage)
    upperFirst := level.upperFirst?.getD collator.upperFirst
    isCaseSensitive := level.isCaseSensitive?.getD collator.isCaseSensitive : Collator })
  let keyed := items.map fun item =>
    let values := values context template item
    let keys := (values.zip levels).map fun (value, _, isNumeric, collator) =>
      if isNumeric then Key.number (Numerals.number? value) else .text (collator.key (Unicode.nfd value))
    ({ item with sortInitial? := initial? collator template values }, keys)
  let compare (a b : Array Key) : Ordering :=
    ((a.zip b).zip template.levels).foldl (init := .eq) fun order ((a, b), level) =>
      order.then (if level.isDescending then b.compare a else a.compare b)
  ((keyed.toList.mergeSort fun a b => compare a.2 b.2 != .gt).map (·.1)).toArray

end Biber.Sorting
