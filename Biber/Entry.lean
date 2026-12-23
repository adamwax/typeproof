import Biber.Bibtex
import Biber.Control

/-!
# Entries

An entry after its fields were read as the data model says.
-/

namespace Biber

/-! ## Names -/

/-- A part of a name, such as the family name. -/
structure NamePart where
  /-- The words with ties between them. Braces around everything are left out. -/
  text : String
  /-- The words with the macros between them that biblatex sets as spaces. -/
  joined : String
  /-- The initials of the words. Those of a word with hyphens are joined by hyphens. -/
  initials : Array String
deriving Inhabited, BEq

structure Name where
  parts : Std.HashMap String NamePart := {}
  options : Options := {}
  /-- What to take instead of the parts to tell whether two names are of the same person. -/
  id? : Option String := none
deriving Inhabited

namespace Name

def part? (name : Name) (part : String) : Option NamePart := name.parts[part]?

/-- The words of a part, or nothing if the name does not have it. -/
def text (name : Name) (part : String) : String := (name.parts[part]?.map (·.text)).getD ""

end Name

structure NameList where
  names : Array Name := #[]
  /-- Whether the list ends in `and others`. -/
  hasMore : Bool := false
  options : Options := {}
deriving Inhabited

/-! ## Values -/

inductive Value
  | text (value : String)
  | list (items : Array String) (hasMore : Bool)
  | names (names : NameList)
  /-- Ranges such as those of pages. The end is empty if the range is open. -/
  | ranges (ranges : Array (String × Option String))
  /-- Values that were separated by commas. -/
  | items (items : Array String)
deriving Inhabited

/-- What is known about a date apart from its parts. -/
structure DateFlags where
  isCirca : Bool := false
  isUncertain : Bool := false
  isUnknown : Bool := false
  isJulian : Bool := false
  /-- Whether the year is before or after the beginning of our era. -/
  era? : Option String := none
deriving Inhabited, BEq

structure DateInfo where
  start : DateFlags := {}
  stop : DateFlags := {}
  /-- Which part of the date was left open, such as `yearindecade`. -/
  unspecified? : Option String := none
deriving Inhabited, BEq

/-- Adds what is known about the date of a parent. That it is unknown is not inherited. -/
def DateFlags.inherit (own parent : DateFlags) : DateFlags where
  isCirca := own.isCirca || parent.isCirca
  isUncertain := own.isUncertain || parent.isUncertain
  isUnknown := own.isUnknown
  isJulian := own.isJulian || parent.isJulian
  era? := parent.era? <|> own.era?

def DateInfo.inherit (own parent : DateInfo) : DateInfo where
  start := own.start.inherit parent.start
  stop := own.stop.inherit parent.stop
  unspecified? := parent.unspecified? <|> own.unspecified?

/-- What a field has to say about itself or about one of its items. -/
structure Annotation where
  field : String
  name : String
  /-- The number of the item, or nothing if it is about the field. -/
  item : String := ""
  /-- The part of a name, or nothing if it is about the whole item. -/
  part : String := ""
  isText : Bool
  value : String
deriving Inhabited

/-- A value that is to be taken from a data container. -/
structure Reference where
  /-- The field that has the reference, which is `xdata` if it is to all fields of the container. -/
  field : String
  /-- The place in a list where the value goes, counted from 0. -/
  item? : Option Nat := none
  key : String
  /-- The field that is taken, unless all are. -/
  source? : Option String := none
  /-- The number of the item that is taken from a list. -/
  sourceItem? : Option Nat := none
deriving Inhabited

/-! ## Entries -/

structure Entry where
  key : String
  type : String
  /-- The place among all entries that were read. -/
  number : Nat := 0
  fields : Std.HashMap String Value := {}
  options : Options := {}
  /-- By the name of the field without `date`. -/
  dates : Std.HashMap String DateInfo := {}
  annotations : Array Annotation := #[]
  references : Array Reference := #[]
  /-- What the reference list says is wrong with the entry. -/
  warnings : Array String := #[]
  /-- The key of the entry that this is a copy of, if it was made for a related entry. -/
  copyOf? : Option String := none
  /-- Whether this is an entry set that the document defines. -/
  isDynamic : Bool := false
  /-- Whether a source map made the entry. -/
  isMade : Bool := false
  /-- Whether that source map asks for it as `\nocite` does. -/
  isNocited : Bool := false
  /-- The entry set that this entry belongs to. -/
  set? : Option String := none
  /-- How enough others refer to this entry so that it is in the list without being cited: `crossref` or `xref`. -/
  parentBy? : Option String := none
  /-- The tests for uniqueness that a field doesn't count for because it was inherited. -/
  ignoredTests : Std.HashMap String (Array String) := {}
deriving Inhabited

namespace Entry

def value? (entry : Entry) (field : String) : Option Value := entry.fields[field]?

def has (entry : Entry) (field : String) : Bool := entry.fields.contains field

/-- The value of a field that has a text. -/
def text? (entry : Entry) (field : String) : Option String :=
  match entry.fields[field]? with
  | some (.text value) => some value
  | _ => none

def names? (entry : Entry) (field : String) : Option NameList :=
  match entry.fields[field]? with
  | some (.names names) => some names
  | _ => none

/-- The values of a field that has several of them with commas between them. -/
def items (entry : Entry) (field : String) : Array String :=
  match entry.fields[field]? with
  | some (.items items) => items
  | some (.text value) => #[value]
  | _ => #[]

def set (entry : Entry) (field : String) (value : Value) : Entry :=
  { entry with fields := entry.fields.insert field value }

def remove (entry : Entry) (field : String) : Entry :=
  { entry with fields := entry.fields.erase field }

end Entry

/-- An option for an entry, which can come from the entry, its type, or the document. -/
def Control.option (control : Control) (entry : Entry) (name : String) : String :=
  match entry.options[name]? with
  | some value => value
  | none => ((control.settingsFor entry.type).options[name]? <|> control.settings.options[name]?).getD ""

/-- Whether an option is on that only the document and types can set. -/
def Control.isTypeOn (control : Control) (entry : Entry) (name : String) : Bool :=
  ((control.settingsFor entry.type).options[name]? <|> control.settings.options[name]?) == some "1"

def Control.isOn (control : Control) (entry : Entry) (name : String) : Bool :=
  control.option entry name == "1"

def Control.number (control : Control) (entry : Entry) (name : String) : Nat :=
  (control.option entry name).toNat?.getD 0

def Control.choices (control : Control) (entry : Entry) (name : String) : Array FieldChoice :=
  (control.settingsFor entry.type).choices.getD name (control.settings.choices.getD name #[])

/-- An option for a name, which can also come from the name or its list. -/
def Control.nameOption (control : Control) (entry : Entry) (list : NameList) (name : Name) (option : String) : String :=
  (name.options[option]? <|> list.options[option]?).getD (control.option entry option)

end Biber
