import Biber.Hash
import Biber.Library

/-!
# Related entries and entry sets

An entry can name others in its field `related`. A style prints them with it, so the reference list has copies of them, which
don't count for labels and are not printed on their own (section 3.5 of biblatex's manual). The members of an entry set are
in the reference list too (section 3.14.5).
-/

namespace Biber.Related

open Stage

/-- Members of sets and copies of related entries are only there to be printed with others. -/
private def markAsData (options : Options) : Stage Options :=
  return options.add (← read).control.entryOptions "dataonly" "1"

/-- Replaces the related entries of an entry by copies of them, which can have related entries as well. -/
partial def copyRelated (key : String) : Stage Unit := do
  let some entry ← entry? key | return
  let mut copies := #[]
  for other in entry.items "related" do
    let some original ← entry? other | continue
    let copy := hash (Unicode.nfd other)
    copies := copies.push copy
    if (← get).copied.contains other then continue
    let own := entry.items "relatedoptions"
    let options ← if own.isEmpty then
      pure (original.options.fold (init := ← markAsData {}) fun options name value => options.insert name value)
    else
      let options := readOptions (← read).control.entryOptions own
      /- An entry that is in the list itself is not printed a second time. -/
      pure (if (← get).hasKey.contains other then (options.insert "skipbib" "1").insert "skipbiblist" "1" else options)
    setEntry { original with key := copy, copyOf? := some other, options, number := (← get).entries.size }
    modify fun state => { state with copied := state.copied.insert other }
    copyRelated copy
    addKey copy
  unless copies.isEmpty do modifyEntry key (·.set "related" (.items copies))

/-- Copies the related entries of the members of dynamic sets, and then those of the other entries in the list. -/
def copyAll : Stage Unit := do
  for { key, .. } in (← read).section_.sets do
    let some set ← entry? key | continue
    for member in set.items "entryset" do copyRelated member
  for key in (← get).keys do copyRelated key

/-- The fields that a set does not take from its first member. -/
private def ownFields : List String := ["annotation", "shorthand", "entryset", "ids"]

/-- Adds the members of the sets in the list to the list. A set has the fields of its first member if it has none of its own. -/
def addMembers : Stage Unit := do
  for key in (← get).keys do
    let some set ← entry? key | continue
    unless set.type == "set" do continue
    let members := set.items "entryset"
    for member in members do addKey member
    let some first ← (members[0]?.bindM entry? : Stage (Option Entry)) | continue
    let fields := first.fields.fold (init := set.fields) fun fields name value =>
      if ownFields.contains name then fields else fields.insertIfNew name value
    setEntry { set with fields }

/-- Tells the members of sets that they are members. -/
def markMembers : Stage Unit := do
  for key in (← get).keys do
    let some set ← entry? key | continue
    unless set.type == "set" do continue
    for member in set.items "entryset" do
      let some entry ← entry? member | continue
      setEntry { entry with set? := some key, options := ← markAsData entry.options }
      copyRelated member

/-- Removes what is only for other programs than Biber: sets don't need `crossref`, and members don't need `entryset`. -/
def checkSets : Stage Unit := do
  for key in (← get).keys do
    let some entry ← entry? key | continue
    if entry.type == "set" && !entry.isDynamic && !entry.has "entryset" then
      warn s!"Set entry '{key}' has no entryset field, ignoring"
  for key in (← get).keys do
    let some entry ← entry? key | continue
    if entry.set?.isSome && entry.has "entryset" then
      warnIn key s!"Field 'entryset' is no longer needed in set member entries in Biber - ignoring in entry '{key}'"
      modifyEntry key (·.remove "entryset")

end Biber.Related
