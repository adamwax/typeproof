import Biber.Entry
import Biber.Hash
import Biber.Names

/-!
# Labels

Citations name an entry by its label name, label title and label date. These are taken from the first field of several that an
entry has (sections 4.2.4.2 and 4.5.11 of biblatex's manual).
-/

namespace Biber

/-! ## Entries in lists -/

/-- How many names of a list are printed in some places. -/
structure Visible where
  cite : Nat := 0
  bib : Nat := 0
  sort : Nat := 0
  alpha : Nat := 0
deriving Inhabited

/-- How much of a name tells it from others. -/
structure Uniqueness where
  /-- 0 if the base, such as the family name, is enough, 1 if initials are needed, and 2 if a part is needed in full. -/
  level : Nat := 0
  /-- The part that is needed last, or `base`. -/
  part : String := "base"
deriving Inhabited, BEq

/-- The date that the label of an entry shows. -/
structure LabelDate where
  /-- What the reference list calls it. -/
  source : String
  /-- What stands before `year` and other parts in the names of the fields, if it is a date. -/
  prefix? : Option String := none
  /-- The value, if it is not a date but from another field. -/
  text? : Option String := none
deriving Inhabited

/-- An entry in a list, with what the list makes of it. -/
structure Item where
  entry : Entry
  /-- Whether the entry is only in the list because of `\nocite`. -/
  isNocited : Bool := false
  /-- The field that has the names for the label. -/
  labelName? : Option String := none
  /-- The field that would have them if there were no short names. -/
  fullName? : Option String := none
  labelTitle? : Option String := none
  labelDate? : Option LabelDate := none
  /-- By the names of the fields. -/
  visible : Std.HashMap String Visible := {}
  /-- One for each name for the label. -/
  uniqueness : Array Uniqueness := #[]
  /-- How many names have to be printed to tell the list from others. -/
  uniqueList? : Option Nat := none
  labelAlpha? : Option String := none
  /-- The label with another sign for names that are left out. Entries are sorted by it. -/
  sortLabelAlpha? : Option String := none
  /-- The first character of what the entry is sorted by, and the hash of its weights. -/
  sortInitial? : Option (String × String) := none
  /-- Other fields for the label, such as `extradate`. -/
  numbers : Std.HashMap String Nat := {}
  /-- The part of a date that `extradate` tells entries apart by. -/
  dateScope? : Option String := none
  /-- Tests that hold, such as `singletitle`. -/
  tests : Array String := #[]
deriving Inhabited

namespace Item

/-- The names for the label. -/
def names (item : Item) : NameList :=
  (item.labelName?.bind item.entry.names?).getD {}

def title? (item : Item) : Option String :=
  item.labelTitle?.bind item.entry.text?

/-- A part of the date for the label, such as `year` or `endmonth`. -/
def datePart? (item : Item) (part : String) : Option String := do
  let { source, prefix?, text? } ← item.labelDate?
  match prefix?, part with
  | some start, _ => item.entry.text? (start ++ part)
  | none, "year" => text?
  | none, "endyear" => text? *> item.entry.text? ((if source.endsWith "year" then source.dropSuffix "year" else "").toString ++ part)
  | none, _ => none

/-- A part of the date for the label, with the one at the end of a range unless it is the same. -/
def dateRange? (item : Item) (part : String) : Option String := do
  let start ← item.datePart? part
  return start ++ ((item.datePart? ("end" ++ part)).filter (· != start)).elim "" ("\\bibdatedash " ++ ·)

/-- How many of the names for the label are printed in citations. -/
def visibleNames (item : Item) : Nat :=
  (item.labelName?.bind (item.visible[·]?)).elim 0 (·.cite)

end Item

namespace Labels

/-! ## Where labels come from -/

private def dateOf? (control : Control) (entry : Entry) : Option LabelDate :=
  (control.choices entry "labeldatespec").findSome? fun { name, isText } =>
    if isText then some { source := name }
    else if (control.model.fields[name]?).any (·.datatype == .date) then
      let start := (name.dropSuffix "date").copy
      /- Before version 3.9, a year that is not from a date has its own name as the source. -/
      let isThere := if control.version < 9 then entry.dates.contains start else entry.has (start ++ "year") || entry.has (start ++ "endyear")
      if isThere then some { source := start, prefix? := some start } else none
    else (entry.text? name).map fun text => { source := name, text? := some text }

/-- The number of names of a list that are printed in each place. `needed?` is how many tell it from other lists. -/
def visible (control : Control) (entry : Entry) (names : NameList) (needed? : Option Nat := none) : Visible :=
  let count := names.names.size
  let shown (needed? : Option Nat) (place : String) : Nat :=
    if count > control.number entry s!"max{place}names" then min count (needed?.getD (control.number entry s!"min{place}names")) else count
  /- Before version 3.5, control files have no limits of their own for sorting. -/
  let sort := if control.version < 5 then "bib" else "sort"
  { cite := shown needed? "cite", bib := shown needed? "bib", sort := shown needed? sort, alpha := shown none "alpha" }

/-- The field that one such as `shortauthor` is short for. -/
def longField? (field : String) : Option String :=
  if field.startsWith "short" && field != "short" then some (field.drop 5).copy else none

/-- Whether labels can use the names in a field. The option that turns `author` off also turns `shortauthor` off. -/
def isUsed (control : Control) (entry : Entry) (field : String) : Bool :=
  control.option entry s!"use{(longField? field).getD field}" == "1"

/-- The fields with names that the label of an entry can come from. -/
private def labelNames (control : Control) (entry : Entry) : Array String :=
  (control.choices entry "labelnamespec").filterMap fun { name, .. } =>
    if (entry.names? name).any (!·.names.isEmpty) && isUsed control entry name then some name else none

/-- Finds the fields for the label of an entry. -/
def item (control : Control) (entry : Entry) : Item where
  entry
  labelName? := (labelNames control entry)[0]?
  fullName? := (labelNames control entry).find? (longField? · |>.isNone)
  labelTitle? := ((control.choices entry "labeltitlespec").find? (entry.has ·.name)).map (·.name)
  labelDate? := if control.isTypeOn entry "labeldateparts" then dateOf? control entry else none
  visible := entry.fields.fold (init := {}) fun known field value =>
    match value with
    | .names names => known.insert field (visible control entry names)
    | _ => known

/-! ## Texts for names -/

/-- A text that stands for a name: its base, and what tells it from others. -/
structure NameText where
  base : String
  rest : String := ""
  uniqueness : Uniqueness := {}

def NameText.text (text : NameText) : String := text.base ++ text.rest

/-- The template that an entry, a list of names, or a name asks for, or else the one of the data list. -/
def templateFor (control : Control) (templates : Std.HashMap String (Array PartTemplate)) (entry : Entry) (list : NameList)
    (name : Name) (option default_ : String) : Array PartTemplate :=
  let own := control.nameOption entry list name option
  templates.getD (if own.isEmpty then default_ else own) #[]

/-- What is wrong if an entry asks for a template that there is not. -/
def missingTemplate? (control : Control) (dataList : DataList) (entries : Array Entry) : Option String :=
  let missing? (templates : Std.HashMap String (Array PartTemplate)) (option default_ : String) : Option String :=
    entries.findSome? fun entry => entry.fields.toArray.findSome? fun
      | (_, .names list) => list.names.findSome? fun name =>
        let own := control.nameOption entry list name option
        let wanted := if own.isEmpty then default_ else own
        if templates.contains wanted then none else some wanted
      | _ => none
  (missing? control.uniqueNameTemplates "uniquenametemplatename" dataList.uniqueNameTemplate).map
      (s!"No uniquenametemplate called '{·}' found, cannot continue.")
    <|> (missing? control.nameHashTemplates "namehashtemplatename" dataList.nameHashTemplate).map (s!"No namehash template called '{·}'")

/-- Whether options such as `useprefix` allow a part where a template has it. -/
def allows (control : Control) (entry : Entry) (list : NameList) (name : Name) (template : PartTemplate) : Bool :=
  template.use?.all (· == (control.nameOption entry list name s!"use{template.part}" == "1"))

/-- The parts of a name that are the base of its texts. -/
private def baseText (control : Control) (field : String) (name : Name) (template : Array PartTemplate) : String :=
  (template.filter (·.isBase)).foldl (init := "") fun text { part, .. } =>
    text ++ Removal.apply control.noNameStrings field (name.text part)

/-- The texts for a name, from its base to the longest one that `uniquename` allows. -/
def nameTexts (control : Control) (dataList : DataList) (entry : Entry) (field : String) (list : NameList) (name : Name)
    (option : String) : Array NameText := Id.run do
  let template := templateFor control control.uniqueNameTemplates entry list name "uniquenametemplatename" dataList.uniqueNameTemplate
  let template := template.filter (allows control entry list name)
  let base := baseText control field name template
  if option == "false" then return #[{ base }]
  let default_ := if option.endsWith "init" then [1] else [1, 2]
  let mut before := ""
  let mut result := #[{ base }]
  for { part, disambiguation, .. } in template.filter (!·.isBase) do
    let some { text, initials, .. } := name.part? part | continue
    let levels := (([("none", []), ("init", [1]), ("initorfull", [1, 2]), ("full", [2])]).lookup disambiguation).getD default_
    let mut rest := before
    for level in levels do
      rest := before ++ Removal.apply control.noNameStrings field (if level == 1 then String.join initials.toList else text)
      result := result.push { base, rest, uniqueness := { level, part } }
    before := rest
  return result

/-- What a printed name is told from others by. Braces, periods and spaces don't count, but a prefix does even if an option such
as `useprefix` leaves it out. -/
def printedName (control : Control) (dataList : DataList) (entry : Entry) (field : String) (list : NameList) (name : Name)
    (uniqueness : Uniqueness) : String :=
  let template := templateFor control control.uniqueNameTemplates entry list name "uniquenametemplatename" dataList.uniqueNameTemplate
  let texts := nameTexts control dataList entry field list name (control.nameOption entry list name "uniquename")
  let rest := (texts.find? (·.uniqueness == uniqueness)).elim "" (·.rest)
  Names.normalizeForHash (baseText control field name template ++ rest)

/-- What the checksum of a name is made of, before it is normalized. -/
def hashedText (control : Control) (dataList : DataList) (entry : Entry) (field : String) (list : NameList) (name : Name) : String :=
  name.id?.getD <|
    let template := templateFor control control.nameHashTemplates entry list name "namehashtemplatename" dataList.nameHashTemplate
    String.join (template.toList.map fun { part, hashesInitials, .. } => (name.part? part).elim "" fun { text, initials, .. } =>
      Removal.apply control.noNameStrings field (if hashesInitials then String.join initials.toList else text))

/-- A name with everything that counts for whether it is of the same person as another. -/
def identity (control : Control) (dataList : DataList) (entry : Entry) (field : String) (list : NameList) (name : Name) : String :=
  Names.normalizeForHash (hashedText control dataList entry field list name)

end Labels

end Biber
