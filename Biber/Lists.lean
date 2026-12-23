import Biber.LabelAlpha
import Biber.Sorting
import Biber.Uniqueness

/-!
# Lists of entries

A document can print several lists of the same entries, each with its own order and labels.
-/

namespace Biber.Lists

open Labels Uniqueness

/-! ## Several entries with the same label -/

/-- Whether an entry counts for the numbers that tell equal labels apart. -/
private def isCounted (control : Control) (item : Item) : Bool :=
  !control.isOn item.entry "skiplab"

/-- What a field has as one text, which can be a field that is only for labels. -/
private def value? (control : Control) (dataList : DataList) (item : Item) (field : String) : Option String :=
  match field with
  | "labelname" => printedNames? control dataList item
  | "labeltitle" => title? control dataList item
  | _ => if field.startsWith "label" then item.dateRange? (field.drop 5).copy else item.entry.text? field

/-- The date of an entry as far as `extradate` looks at it, and the name of its last part. -/
private def date? (control : Control) (dataList : DataList) (item : Item) : Option (String × String) :=
  let parts := control.extraDateScopes.filterMap (·.findSome? fun field => (value? control dataList item field).map (·, field))
  parts.back?.map fun (_, scope) => ("\x00".intercalate (parts.toList.map (·.1)), scope)

private def pair? (a? b? : Option String) : Option String := do
  return (← a?) ++ "\x00" ++ (← b?)

/-- Numbers entries that have equal labels. They are in the order of the list. -/
private def addNumbers (control : Control) (dataList : DataList) (isListed : Item → Bool) (items : Array Item) : Array Item :=
  let ifOn (option : String) (value? : Item → Option String) (item : Item) : Option String :=
    if isCounted control item && control.isTypeOn item.entry option then value? item else none
  let number (field : String) := Uniqueness.number field isListed
  let names? := printedNames? control dataList
  let title? := title? control dataList
  let context? (item : Item) : Option String :=
    (control.choices item.entry "extradatecontext").findSome? fun { name, .. } => (value? control dataList item name).map (name ++ "\x00" ++ ·)
  let year? (item : Item) : Option String :=
    if control.isTypeOn item.entry "labeldateparts" then item.dateRange? "year" else item.entry.text? "year"
  let dates := items.map (ifOn "labeldateparts" fun item => (date? control dataList item).map (·.2))
  let items := items.zipWith (bs := dates) fun item dateScope? => { item with dateScope? }
  let items := number "extraname" (fun item => if isCounted control item then names? item else none) items
  let items := number "extradate" (ifOn "labeldateparts" fun item => pair? (context? item) (((date? control dataList item).map (·.1)).getD "")) items
  let items := number "extratitle" (ifOn "labeltitle" fun item => pair? ((names? item).getD "") (title? item)) items
  let items := number "extratitleyear" (ifOn "labeltitleyear" fun item => pair? (title? item) ((year? item).getD "")) items
  number "extraalpha" (ifOn "labelalpha" (·.labelAlpha?)) items

/-- Finds out which entries are the only ones by their authors, with their titles, and so on. An entry that is kept out of the
bibliography doesn't count, unless only the options of its type do so. -/
private def addTests (control : Control) (dataList : DataList) (items : Array Item) : Array Item :=
  let names? := allNames? control dataList
  let title? := title? control dataList
  let isSkipped (item : Item) : Bool := (item.entry.options["skipbib"]? <|> control.settings.options["skipbib"]?) == some "1"
  let test (name : String) (value? : Item → Option String) : Array Item → Array Item :=
    Uniqueness.test name fun item => if control.isOn item.entry name && !isSkipped item then value? item else none
  let items := test "singletitle" names? items
  let items := test "uniquetitle" title? items
  let items := test "uniquebaretitle" (fun item => if item.labelName?.isSome then none else title? item) items
  let items := test "uniquework" (fun item => pair? (names? item) (title? item)) items
  testFirstNames control dataList items

/-! ## Filters -/

/-- Whether an entry is in a list with a filter. -/
partial def isIn (entry : Entry) : Filter → Bool
  | .any filters => filters.any (isIn entry)
  | .one type value =>
    match type with
    | "type" => entry.type == value
    | "nottype" => entry.type != value
    | "subtype" => entry.text? "entrysubtype" == some value
    | "notsubtype" => entry.text? "entrysubtype" != some value
    | "keyword" => (entry.items "keywords").contains value
    | "notkeyword" => !(entry.items "keywords").contains value
    | "field" => entry.has value
    | "notfield" => !entry.has value
    | _ => true

/-! ## Lists -/

/-- Puts the members of each set in the order of the list. -/
private def sortMembers (items : Array Item) : Array Item :=
  let places : Std.HashMap String Nat := .ofList (items.toList.mapIdx fun place item => (item.entry.key, place))
  let place (key : String) : Nat := places.getD key items.size
  items.map fun item =>
    if item.entry.type != "set" then item else
    let members := (item.entry.items "entryset").toList.mergeSort fun a b => place a <= place b
    { item with entry := item.entry.set "entryset" (.items members.toArray) }

/-- The entries of a list in their order, with everything that the list says about them, and the fields that they cannot be
sorted by although they should. -/
def items (control : Control) (dataList : DataList) (entries : Array (Entry × Bool)) (context : Sorting.Context) :
    Array Item × Array String :=
  let items := entries.map fun (entry, isNocited) => { Labels.item control entry with isNocited }
  let items := addTests control dataList (Uniqueness.mark control dataList items)
  let items := LabelAlpha.add control dataList items
  let (items, unsortable) := match control.sortingTemplates[dataList.sortingTemplate]? with
    | some template => (Sorting.sort context template items, Sorting.unsortable context template items)
    | none => (items, #[])
  let items := if control.settings.options["sortsets"]? == some "1" then sortMembers items else items
  let isListed (item : Item) : Bool := dataList.filters.all (isIn item.entry)
  ((addNumbers control dataList isListed items).filter isListed, unsortable)

end Biber.Lists
