import Biber.Plain
import Biber.Uniqueness

/-!
# Alphabetic labels

Labels such as `Knu86` are made from parts of names and dates by a template (section 4.5.5 of biblatex's manual).
-/

namespace Biber.LabelAlpha

open Labels Uniqueness

/-! ## Texts -/

/-- The words of a compound name, such as those of `Smith-Jones`. -/
private def wordsOf (text : String) : List String :=
  ((text.toList.splitOnP fun c => Unicode.isSpace c || Unicode.dashes.get.contains c).filter (!·.isEmpty)).map .ofList

/-- The first characters of a text, or the last ones. -/
private def cut (text : String) (count : Nat) (isFromRight : Bool := false) : String :=
  let characters := Names.clusters text
  String.join (characters.extract (if isFromRight then characters.size - count else 0)
    (if isFromRight then characters.size else count)).toList

/-- The first or last characters of each word of a compound name, or of the whole text if it is none. -/
private def cutWords (isCompound : Bool) (text : String) (count : Nat) (isFromRight : Bool := false) : String :=
  String.join ((if isCompound then wordsOf text else [text]).map (cut · count isFromRight))

/-- Writes characters that mean something to TeX as macros. -/
private def escape (text : String) : String :=
  text.foldl (init := "") fun result c => result ++ match c with
    | '~' => "{\\textasciitilde}"
    | '<' => "{\\textless}"
    | '>' => "{\\textgreater}"
    | _ => if "_^$&%#".contains c then s!"\\{c}" else c.toString

/-- A text as it was before `escape`. Labels are sorted by it. -/
private def unescape (text : String) : String :=
  let text := ((text.replace "{\\textasciitilde}" "~").replace "{\\textless}" "<").replace "{\\textgreater}" ">"
  (text.foldl (init := "") fun result c =>
    if "_^$&%#~".contains c && result.endsWith "\\" then (result.dropEnd 1).copy.push c else result.push c)

/-- What of a text can be in a label. -/
private def plain (control : Control) (field text : String) : String :=
  let text := Plain.withoutMacros (Plain.withoutTies text)
  Unicode.nfc (Unicode.withSingleSpaces (Removal.apply control.noLabels field text))

private def changeCase (part : LabelPart) (text : String) : String :=
  if part.isUpper == part.isLower then text
  else if part.isUpper then Unicode.upperCase text else Unicode.lowerCase text

/-- Cuts a text to a width, or fills it up. -/
private def fit (part : LabelPart) (width : Nat) (text : String) (isCompound : Bool := false) : String :=
  let text := cutWords isCompound text width part.isFromRight
  match part.padding? with
  | none => text
  | some padding =>
    let more := String.join (List.replicate (width - (Names.clusters text).size) (unescape padding))
    escape (if part.padsLeft then more ++ text else text ++ more)

/-! ## Fields -/

/-- What a part of a template takes from an entry. -/
private inductive Source
  | names (field : String) (list : NameList)
  /-- A text that goes into the label as it is. -/
  | label (text : String)
  | text (text : String)

private def source? (control : Control) (item : Item) (name : String) : Option Source :=
  let names? (field : String) : Option Source := do
    guard (Labels.isUsed control item.entry field && (control.model.fields[field]?).all (·.isWritten))
    return .names field (← item.entry.names? field)
  match name with
  | "citekey" | "entrykey" => some (.label item.entry.key)
  | "label" | "shorthand" => (item.entry.text? name).map .label
  | "labelname" => item.labelName?.bind names?
  | "labeltitle" => item.title?.map .text
  | "labelyear" | "labelmonth" | "labelday" => (item.dateRange? (name.drop 5).copy).map .text
  | _ => names? name <|> (item.entry.text? name).map .text

/-- Whether a part of a template is a text and not a field. -/
private def isLiteral (control : Control) (name : String) : Bool :=
  !control.model.fields.contains name &&
    !["citekey", "entrykey", "labelname", "labeltitle", "labelyear", "labelmonth", "labelday"].contains name

/-- The parts of a name that a label can have, with their words. -/
private def partsOf (control : Control) (dataList : DataList) (entry : Entry) (list : NameList) (name : Name) :
    Array (PartTemplate × String) :=
  let template := templateFor control control.labelAlphaNameTemplates entry list name "labelalphanametemplatename"
    dataList.labelAlphaNameTemplate
  template.filterMap fun part => do
    guard (allows control entry list name part)
    return (part, (← name.part? part.part).text)

/-- The parts of a name that count when it is compared with others, which are those that its label has of it. -/
private def comparedParts (parts : Array (PartTemplate × String)) : List String :=
  (parts.toList.filter (!·.1.isPrefix)).map (·.1.part)

/-! ## Telling labels apart -/

/-- How many characters are needed where a template does not say it. -/
private structure Widths where
  /-- For each text. -/
  texts : Std.HashMap String Nat := {}
  /-- For each place in lists of names, how many different texts need a number of characters. -/
  counts : Std.HashMap Nat (Std.HashMap Nat Nat) := {}
  /-- For the names of the list of each entry, which is given by its number. -/
  lists : Std.HashMap Nat (Array Nat) := {}
deriving Inhabited

/-- Widths for each field that needs them, and for the parts of names that are compared. -/
private abbrev AllWidths := Std.HashMap (String × List String) Widths

/-- Finds out how many characters each text needs so that no other one starts with them. A text needs all of them if another one
starts with it. -/
private def uniqueWidths (texts : Array String) : Std.HashMap String Nat :=
  let starts (text : String) : Array String :=
    ((Names.clusters text).foldl (init := (#[], "")) fun (starts, start) c => (starts.push (start ++ c), start ++ c)).1
  let meanings := texts.foldl (init := ({} : Meanings)) fun meanings text =>
    (starts text).foldl (init := meanings) fun meanings start => meanings.add "" start text
  texts.foldl (init := {}) fun widths text =>
    let starts := starts text
    widths.insert text ((starts.findIdx? (meanings.isUnique "")).elim starts.size (· + 1))

/-- Finds out how many characters the names in each list need. It is one, but one name gets another character if a later list
starts like this one: the first that is different from all in these lists, or else the first of all. -/
private def listWidths (lists : Array (Array String)) : Array (Array Nat) :=
  let starts := lists.map fun names => (names.map (cut · 1)).toList
  let same := (starts.zipIdx).foldl (init := ({} : Std.HashMap (List String) (Array Nat))) fun same (start, k) =>
    same.alter start fun places? => some ((places?.getD #[]).push k)
  lists.mapIdx fun k names =>
    let others := ((same.getD starts[k]! #[]).filter (· > k)).filterMap fun k => lists[k]?.filter (· != names)
    let longer := if others.isEmpty then names.size else
      ((List.range names.size).find? fun place => others.all fun other => other[place]? != names[place]?).getD 0
    names.mapIdx fun place _ => if place == longer then 2 else 1

/-- How many of some texts at each place need a number of characters. A text counts once at each place. -/
private def countsOf (widths : Std.HashMap String Nat) (texts : Array (Nat × String)) : Std.HashMap Nat (Std.HashMap Nat Nat) :=
  (Std.HashSet.ofArray texts).fold (init := {}) fun counts (place, text) =>
    counts.alter place fun known? => some ((known?.getD {}).alter (widths.getD text 0) fun count? => some (count?.getD 0 + 1))

/-- The widths for a field that has a text. -/
private def widthsOfTexts (texts : Array String) : Widths :=
  let widths := uniqueWidths texts
  { texts := widths, counts := countsOf widths (texts.map (0, ·)) }

/-- The widths for some parts of the names in a field. The lists are given with the numbers of their entries. -/
private def widthsOfNames (control : Control) (field : String) (parts : List String) (lists : Array (Nat × Array Name)) : Widths :=
  let texts := lists.map fun (_, names) => names.map fun name =>
    String.join (parts.map fun part => plain control field (name.text part))
  let widths := uniqueWidths texts.flatten
  { texts := widths
    counts := countsOf widths (texts.flatMap fun texts => texts.mapIdx fun place text => (place, text))
    lists := .ofList (lists.zipWith (bs := listWidths (lists.map fun (_, names) => names.map fun name =>
      String.join (parts.map name.text))) fun (number, _) widths => (number, widths)).toList }

/-- Looks at the fields of all entries for which a template does not say how many characters to use. -/
private def widthsOf (control : Control) (dataList : DataList) (items : Array Item) : AllWidths :=
  let templates := (control.labelAlphaTemplates.toArray.flatMap fun (_, elements) => elements.flatten).filter fun part =>
    part.width matches .unique _ | .uniqueList
  if templates.isEmpty then {} else
  let visible (item : Item) (field : String) (list : NameList) : Array Name := list.names.extract 0 (item.visible.getD field {}).alpha
  let texts := items.foldl (init := ({} : Std.HashMap String (Array String))) fun texts item => templates.foldl (init := texts) fun texts { name, .. } =>
    match source? control item name with
    | some (.text text) => texts.alter name fun known? => some ((known?.getD #[]).push text)
    | some (.label text) => if item.entry.has name then texts.alter name fun known? => some ((known?.getD #[]).push text) else texts
    | _ => texts
  let ofTexts := texts.fold (init := ({} : AllWidths)) fun all field texts => all.insert (field, []) (widthsOfTexts texts)
  let compared := items.foldl (init := ({} : Std.HashSet (String × List String))) fun compared item => templates.foldl (init := compared) fun compared { name, .. } =>
    match source? control item name with
    | some (.names field list) => (visible item field list).foldl (init := compared) fun compared name =>
      compared.insert (field, comparedParts (partsOf control dataList item.entry list name))
    | _ => compared
  compared.fold (init := ofTexts) fun all (field, parts) =>
    let lists := (items.zipIdx).filterMap fun (item, number) => (item.entry.names? field).map fun list => (number, visible item field list)
    all.insert (field, parts) (widthsOfNames control field parts lists)

/-- The most characters that at least `several` texts need, if none can need more than `limit` says. -/
private def evenWidth? (counts : Std.HashMap Nat Nat) (limit : Nat → Nat) (several : Nat) : Option Nat :=
  let limited := counts.fold (init := ({} : Std.HashMap Nat Nat)) fun limited width count =>
    limited.alter (limit width) fun known? => some (known?.getD 0 + count)
  limited.fold (init := none) fun most? width count => if count >= several then max most? (some width) else most?

/-- As much of a text as is needed to tell it from others, or nothing if it is not known. -/
private def distinct (widths : Widths) (part : LabelPart) (place : Nat) (text : String) : String :=
  widths.texts[text]?.elim "" fun width =>
    let limit (width : Nat) : Nat := part.maxWidth?.elim width (min width)
    let even? := if part.width matches .unique true then evenWidth? (widths.counts.getD place {}) limit part.evenCount else none
    cut text (even?.getD (limit width))

/-! ## Labels -/

/-- What a label has of a name: first the parts that always come before the others. -/
private def nameLabel (control : Control) (widths : AllWidths) (part : LabelPart) (field : String) (place number : Nat)
    (parts : Array (PartTemplate × String)) : String :=
  let widths := widths.getD (field, comparedParts parts) {}
  let ownWidth (template : PartTemplate) (default_ : Nat) : Nat := (template.width?.filter (· > 0)).getD default_
  let (before, main) := parts.partition (·.1.isPrefix)
  let before := before.map fun (template, text) =>
    cutWords template.isCompound (plain control field text) (ownWidth template 1)
  let main := main.map fun (template, text) =>
    match part.width with
    | .all => plain control field text
    | .count count => fit part (ownWidth template count) (plain control field text) template.isCompound
    | .unique _ => distinct widths part place (plain control field text)
    | .uniqueList => cut (String.join (main.map (·.2)).toList) (((widths.lists.getD number #[])[place]?).getD 0)
  String.join (before ++ main).toList

/-- What a part of a template gives for an entry, whose place among the others is `number`. `others` is the sign for more
names. -/
private def partLabel (control : Control) (dataList : DataList) (widths : AllWidths) (item : Item) (number : Nat) (others : String)
    (part : LabelPart) : String :=
  let cutText (text : String) : String := changeCase part <| match part.width with
    | .all => text
    | .count count => fit part count text
    | .unique _ | .uniqueList => distinct (widths.getD (part.name, []) {}) part 0 text
  if isLiteral control part.name then escape (unescape part.name) else
  match source? control item part.name with
  | none | some (.label "0") => ""
  | some (.label text) => cutText text
  | some (.text text) =>
    let text := plain control part.name text
    if text == "0" then "" else cutText text
  | some (.names field list) =>
    let visible := (item.visible.getD field {}).alpha
    let lastOf (range : NameRange) : Nat := match range.last with
      | .number number => number
      | .visible => visible
      | .last => list.names.size
    if part.nameCounts?.any fun range => visible < range.first || visible > lastOf range then "" else
    let last := lastOf part.names
    let names := ((list.names.zipIdx).extract (part.names.first - 1) last).map fun (name, place) =>
      changeCase part (nameLabel control widths part field place number (partsOf control dataList item.entry list name))
    let hasOthers := list.hasMore || last < list.names.size
    part.separator.intercalate names.toList ++ if hasOthers && !part.hidesOthers then others else ""

/-- The label of an entry, or nothing if the template finds nothing in the entry. Each element gives what its first part finds.
Biber takes a zero for nothing, so the next part comes after it. -/
private def label? (template : Array (Array LabelPart)) (partLabel : LabelPart → String) : Option String :=
  let rec go : List (List LabelPart) → String
    | [] => ""
    | [] :: rest => go rest
    | (part :: others) :: rest =>
      match partLabel part with
      | "" => go (others :: rest)
      | "0" => "0" ++ go (others :: rest)
      | text => if part.isFinal then text else text ++ go rest
  let label := go (template.toList.map (·.toList))
  if label.isEmpty then none else some label

/-- Adds the labels to the entries of a list. -/
def add (control : Control) (dataList : DataList) (items : Array Item) : Array Item :=
  let hasLabel (item : Item) : Bool := control.isTypeOn item.entry "labelalpha" && !control.isOn item.entry "skiplab"
  if !items.any hasLabel then items else
  let widths := widthsOf control dataList items
  items.mapIdx fun number item =>
    if !hasLabel item then item else
    let template := (control.labelAlphaTemplates[item.entry.type]? <|> control.labelAlphaTemplates["global"]?).getD #[]
    let label? (sign : String) : Option String :=
      label? template (partLabel control dataList widths item number (control.option item.entry sign))
    { item with labelAlpha? := label? "alphaothers", sortLabelAlpha? := (label? "sortalphaothers").map unescape }

end Biber.LabelAlpha
