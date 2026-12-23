import Biber.Labels

/-!
# Telling names apart

Names that several people have need initials or more, and lists of names that are cut to the same names need more of them
(the options `uniquename` and `uniquelist`, section 4.11.4 of biblatex's manual).
-/

namespace Biber.Uniqueness

open Labels

/-- What a text stands for: one thing, or several that it does not tell apart. -/
inductive Meaning
  | one (thing : String)
  | several

/-- Which things each text stands for. -/
abbrev Meanings := Std.HashMap (String × String) Meaning

def Meanings.add (meanings : Meanings) (context text thing : String) : Meanings :=
  meanings.alter (context, text) fun
    | none => some (.one thing)
    | some (.one other) => some (if other == thing then .one thing else .several)
    | some .several => some .several

def Meanings.isUnique (meanings : Meanings) (context text : String) : Bool :=
  match meanings[(context, text)]? with
  | some (.one _) => true
  | _ => false

/-- A sign that separates names in a text, and one for names that are left out. Neither can be in a name. -/
private def separator : String := "\x00"
private def others : String := "\x01"

/-- The start of a list of names as one text. -/
private def joined (names : Array String) (count : Nat) (isCut : Bool) : String :=
  separator.intercalate (names.extract 0 count).toList ++ if isCut then others else ""

/-- Whether names are missing at the end of a list if only some of them are printed. -/
private def isCut (list : NameList) (count : Nat) : Bool :=
  list.hasMore || count < list.names.size

/-! ## Names -/

/-- An entry while its names are told from those of others. -/
private structure Candidate where
  item : Item
  /-- What `uniquename` says for each name, such as `init`. -/
  options : Array String
  texts : Array (Array NameText)
  /-- The names in full. -/
  full : Array String
  /-- How much of each name would be needed if none was hidden. -/
  needed : Array Uniqueness

namespace Candidate

private def ofItem (control : Control) (dataList : DataList) (item : Item) : Candidate :=
  let list := item.names
  let texts := nameTexts control dataList item.entry (item.labelName?.getD "") list
  let options := list.names.map (control.nameOption item.entry list · "uniquename")
  let base := list.names.map fun _ => {}
  { item := { item with uniqueness := base }
    options
    texts := list.names.zipWith (bs := options) texts
    full := list.names.map fun name => ((texts name "full").back?.map (·.text)).getD ""
    needed := base }

/-- How many names of a list `uniquename` looks at. Names before `and others` are never hidden. -/
private def looked (candidate : Candidate) (option : String) : Nat :=
  let { item, .. } := candidate
  if item.names.hasMore || option.startsWith "all" || option.startsWith "minyear" then item.names.names.size else item.visibleNames

private def isPrinted (candidate : Candidate) (place : Nat) : Bool :=
  let { item, options, .. } := candidate
  place < item.visibleNames || item.names.hasMore || options[place]!.startsWith "all"

/-- Among which names a name has to be unique, and what it is there. If the option begins with `min`, it is only told from names in
lists with the same bases, and by the whole list. -/
private def scope (candidate : Candidate) (place : Nat) : String × String :=
  let { item, options, texts, full, .. } := candidate
  let option := options[place]!
  if option.startsWith "min" then
    let count := candidate.looked option
    let year := if option.startsWith "minyear" then (item.dateRange? "year").getD "" else ""
    let joined (names : Array String) : String := joined names count (isCut item.names count) ++ separator ++ year
    (joined (texts.map fun texts => (texts[0]?.map (·.text)).getD ""), joined full)
  else ("", separator.intercalate (texts[place]!.toList.map (·.text)))

/-- The names with as much of them as would be needed if none was hidden. -/
private def neededTexts (candidate : Candidate) : Array String :=
  candidate.texts.zipWith (bs := candidate.needed) fun texts uniqueness =>
    ((texts.find? (·.uniqueness == uniqueness)).map (·.text)).getD ""

end Candidate

/-- Finds out how much of each name is needed. Where nothing is enough, it stays as it was. -/
private def markNames (candidates : Array Candidate) : Array Candidate :=
  let prepared := candidates.map fun candidate => (candidate, (Array.range candidate.texts.size).map candidate.scope)
  let meaningsOf (isCounted : Candidate → Nat → Bool) : Meanings :=
    prepared.foldl (init := {}) fun meanings (candidate, scopes) =>
      scopes.zipIdx.foldl (init := meanings) fun meanings ((context, whole), place) =>
        if candidate.options[place]! == "false" || !isCounted candidate place then meanings else
        candidate.texts[place]!.foldl (init := meanings) fun meanings text => meanings.add context text.text whole
  let looked := meaningsOf fun candidate place => place < candidate.looked candidate.options[place]!
  let all := meaningsOf fun _ _ => true
  prepared.map fun (candidate, scopes) =>
    let enough (meanings : Meanings) (place : Nat) (old : Uniqueness) : Uniqueness :=
      ((candidate.texts[place]!.find? fun text => meanings.isUnique scopes[place]!.1 text.text).map (·.uniqueness)).getD old
    let uniqueness := candidate.item.uniqueness.mapIdx fun place old =>
      if candidate.isPrinted place then enough looked place old else {}
    { candidate with item := { candidate.item with uniqueness }, needed := candidate.needed.mapIdx (enough all) }

/-! ## Lists -/

/-- What the lists of all entries begin with. -/
private structure Starts where
  /-- The lists that begin with some names. -/
  lists : Meanings := {}
  /-- How many entries have such a list. -/
  counts : Std.HashMap String Nat := {}
  /-- How many of them have more names after these, in all years and in each year. -/
  longer : Std.HashMap (Option String × String) Nat := {}

private def Starts.add (starts : Starts) (names : Array String) (year : String) : Starts :=
  let whole := joined names names.size false
  let increase {α : Type} [BEq α] [Hashable α] (counts : Std.HashMap α Nat) (key : α) : Std.HashMap α Nat :=
    counts.alter key fun count? => some (count?.getD 0 + 1)
  names.size.fold (init := starts) fun k _ { lists, counts, longer } =>
    let start := joined names (k + 1) false
    { lists := lists.add "" start whole
      counts := increase counts start
      longer := if k + 1 == names.size then longer else increase (increase longer (none, start)) (some year, start) }

/-- How many names of a list tell it from all others, unless as many are printed anyway. If no other list goes on after a start, one
name less is enough, because the others end where this one has `et al.`. -/
private def Starts.needed? (starts : Starts) (names : Array String) (printed : Nat) (year? : Option String) : Option Nat := do
  let start (count : Nat) : String := joined names count false
  let isOne (count : Nat) : Bool := starts.lists.isUnique "" (start count)
  let first := ((List.range names.size).find? fun k => isOne (k + 1)).elim names.size (· + 1)
  /- For a list that several entries have, Biber also says so if it is fewer than are printed anyway, and prints fewer. -/
  if isOne first && starts.counts.getD (start first) 0 > 1 then
    guard (first > 1)
    return first
  guard (first > printed)
  return if first < names.size && starts.longer.getD (year?, start (first - 1)) 0 == 1 then first - 1 else first

/-- Finds out how many names of each list are needed to tell it from others. -/
private def markLists (control : Control) (candidates : Array Candidate) : Array Candidate :=
  let option (item : Item) : String := (item.names.options["uniquelist"]?).getD (control.option item.entry "uniquelist")
  let year (item : Item) : String := (item.dateRange? "year").getD ""
  let printed (item : Item) : Nat := (visible control item.entry item.names).cite
  let prepared := candidates.map fun candidate =>
    (candidate, if option candidate.item == "false" then #[] else candidate.neededTexts)
  let starts := prepared.foldl (init := ({} : Starts)) fun starts ({ item, .. }, names) => starts.add names (year item)
  let cut := prepared.foldl (init := ({} : Meanings)) fun lists ({ item, .. }, names) =>
    if printed item < names.size then lists.add (year item) (joined names (printed item) false) (joined names names.size false) else lists
  prepared.map fun (candidate, names) =>
    let { item, .. } := candidate
    let count := printed item
    let isMinYear := option item == "minyear"
    if count >= names.size || isMinYear && cut.isUnique (year item) (joined names count false) then candidate else
    match starts.needed? names count (if isMinYear then some (year item) else none) with
    | none => candidate
    | needed? => { candidate with item := { item with
        uniqueList? := needed?
        visible := item.visible.insert (item.labelName?.getD "") (visible control item.entry item.names needed?) } }

/-- Finds out how much of each name and how many names of each list have to be printed. Longer lists show more names, which can be
like others, so both are done in turns until nothing changes. -/
def mark (control : Control) (dataList : DataList) (items : Array Item) : Array Item :=
  let rec go (candidates : Array Candidate) : Nat → Array Candidate
    | 0 => candidates
    | rounds + 1 =>
      let longer := markLists control candidates
      if longer.map (·.item.uniqueList?) == candidates.map (·.item.uniqueList?) then candidates else
      let next := markNames longer
      if next.map (·.item.uniqueness) == longer.map (·.item.uniqueness) then next else go next rounds
  (go (markNames (items.map (.ofItem control dataList))) 50).map (·.item)

/-! ## What several entries have in common -/

/-- The names for the label as citations print them. -/
def printedNames? (control : Control) (dataList : DataList) (item : Item) : Option String := do
  let list := item.names
  guard (!list.names.isEmpty)
  let names := list.names.zipWith (bs := item.uniqueness) (printedName control dataList item.entry (item.labelName?.getD "") list)
  let ignoresOthers := (list.options["nohashothers"]?).getD (control.option item.entry "nohashothers") == "1"
  return joined names item.visibleNames (!ignoresOthers && isCut list item.visibleNames)

/-- All names of a list, as they are compared to find out whether they are of the same people. -/
private def wholeList (control : Control) (dataList : DataList) (entry : Entry) (field : String) (list : NameList) : String :=
  joined (list.names.map (identity control dataList entry field list)) list.names.size list.hasMore

/-- All names for the label. -/
def allNames? (control : Control) (dataList : DataList) (item : Item) : Option String := do
  let field ← item.labelName?
  let list ← item.entry.names? field
  guard (!list.names.isEmpty)
  return wholeList control dataList item.entry field list

/-- What the title for the label is told from others by. If it is a list of names, these count. Any other list is unlike those of all
other entries. -/
def title? (control : Control) (dataList : DataList) (item : Item) : Option String := do
  let field ← item.labelTitle?
  match ← item.entry.value? field with
  | .text text => return text
  | .names list => return "names" ++ separator ++ wholeList control dataList item.entry field list
  | _ => return "list" ++ separator ++ item.entry.key

/-- How many entries have the same value of something. -/
private def count (values : Array (Option String)) : Std.HashMap String Nat :=
  values.foldl (init := {}) fun counts value? =>
    value?.elim counts fun value => counts.alter value fun count? => some (count?.getD 0 + 1)

/-- Numbers the entries that have the same value of something. An entry that has it alone gets no number, nor does one that is not
in the list. -/
def number (field : String) (isListed : Item → Bool) (value? : Item → Option String) (items : Array Item) : Array Item :=
  let values := items.map value?
  let counts := count values
  let (items, _) := (items.zip values).foldl (init := (#[], ({} : Std.HashMap String Nat))) fun (items, seen) (item, value?) =>
    match value? with
    | some value =>
      if counts.getD value 0 < 2 || !isListed item then (items.push item, seen) else
      let number := seen.getD value 0 + 1
      (items.push { item with numbers := item.numbers.insert field number }, seen.insert value number)
    | none => (items.push item, seen)
  items

/-- Notes for each entry whether nobody else has the same base name as its first author. -/
def testFirstNames (control : Control) (dataList : DataList) (items : Array Item) : Array Item :=
  let first? (item : Item) : Option (String × String) := do
    guard (control.isOn item.entry "uniqueprimaryauthor")
    let field ← item.labelName?
    let list := item.names
    let name ← list.names[0]?
    let texts := nameTexts control dataList item.entry field list name "false"
    return ((texts[0]?.map (·.text)).getD "", identity control dataList item.entry field list name)
  let firsts := items.map first?
  let meanings := firsts.foldl (init := ({} : Meanings)) fun meanings first? =>
    first?.elim meanings fun (base, whole) => meanings.add "" base whole
  (items.zip firsts).map fun (item, first?) =>
    if first?.any (meanings.isUnique "" ·.1) then { item with tests := item.tests.push "uniqueprimaryauthor" } else item

/-- Notes for each entry whether it is the only one with a value of something. -/
def test (name : String) (value? : Item → Option String) (items : Array Item) : Array Item :=
  let values := items.map value?
  let counts := count values
  (items.zip values).map fun (item, value?) =>
    if value?.any (counts.getD · 0 == 1) then { item with tests := item.tests.push name } else item

end Biber.Uniqueness
