import Bib.Table

/-!
# Settling which entries there are (§276–§289)

An entry can refer to another one, and gets those fields from it that it lacks itself. After the databases are read, the
fields are filled in, and entries that are missing or that too few others refer to are taken out.
-/

namespace Bib

/-- §278. The location of a cite key, and the number of its entry, whatever the case of its letters. -/
def findEntry? (key : ByteArray) : BibM (Option (Nat × Nat)) := do
  let some lower ← find? (lowerCase key) .lowerCite | return none
  let { table, .. } ← get
  let .lowerCite location := table[lower]!.meaning | confusion "Cite hash error"
  let .cite number := table[location]!.meaning | confusion "Cite hash error"
  return some (location, number)

private def setCrossref (number : Nat) (value : Option ByteArray) : BibM Unit :=
  modifyEntry number fun entry => { entry with fields := entry.fields.set! crossrefField value }

/-- §277. Gives an entry the fields that it lacks from the one that it refers to. -/
private def addParentFields (number : Nat) : BibM Unit := do
  let some reference := (← get).entries[number]!.fields[crossrefField]! | return
  let some (location, parent) ← findEntry? reference | return
  setCrossref number (← textAt location)
  let inherited := (← get).entries[parent]!.fields
  modifyEntry number fun entry => { entry with
    fields := entry.fields.mapIdx fun field value? =>
      if field == crossrefField then value? else value?.or inherited[field]! }

/-- §280 -/
private def printReference (entry target : ByteArray) : BibM Unit :=
  print ["--entry \"", entry, "\"\nrefers to entry \"", target]

/-- §279, §281, §282. Checks what an entry refers to, and removes the reference if it is of no use. -/
private def checkReference (number : Nat) : BibM Unit := do
  let { entries, allEntries, citedKeys, .. } ← get
  let entry := entries[number]!
  let some reference := entry.fields[crossrefField]! | return
  let some (parent, { key, type, fields, references, .. }) :=
      ((← findEntry? reference).map fun (_, parent) => (parent, entries[parent]!) : Option (Nat × Entry))
    | badReference entry.key reference
  if type matches .unknown then return ← badReference entry.key reference
  if fields[crossrefField]!.isSome then
    print ["Warning--you've nested cross references"]
    printReference entry.key key
    print ["\", which also refers to something\n"]
    markWarning
  if !allEntries && parent ≥ citedKeys.size && references < (← read).minCrossrefs then setCrossref number none
where
  badReference (key reference : ByteArray) : BibM Unit := do
    print ["A bad cross reference-"]
    printReference key reference
    print ["\", which doesn't exist\n"]
    markError
    setCrossref number none

/-- §284 -/
private def reportMissing (key : ByteArray) : BibM Unit := do
  print ["Warning--I didn't find a database entry for \"", key, "\"\n"]
  markWarning

/-- §283, §285, §286. Takes out the entries that are missing, and those that too few others refer to. -/
private def removeUnused : BibM Unit := do
  let { entries, entryCount, allEntries, citedKeys, foundKeys, citedBefore, .. } ← get
  let { minCrossrefs, .. } ← read
  let mut kept := #[]
  for entry in entries, number in [0:entryCount] do
    if entry.type matches .unknown then reportMissing entry.key
    else if allEntries || number < citedKeys.size || entry.references ≥ minCrossrefs then
      let some (location, _) ← findEntry? entry.key | confusion "A cite key disappeared"
      setMeaning location (.cite kept.size)
      kept := kept.push entry
  modify ({ · with entries := kept, citeCount := kept.size })
  if allEntries then
    for number in [citedBefore:citedKeys.size] do
      unless foundKeys[number]! do reportMissing citedKeys[number]!

/-- §276. Settles which entries there are, and gets them ready for the style. -/
def settleEntries : BibM Unit := do
  -- The array can go on after these, with keys that were cited and not found.
  let count := (← get).entryCount
  for number in [0:count] do addParentFields number
  for number in [0:count] do checkReference number
  removeUnused
  modify fun state => { state with
    -- §287–§289
    entries := state.entries.map ({ · with
      integers := .replicate state.entryIntegerCount 0
      strings := .replicate state.entryStringCount .empty })
    sorted := .range state.entries.size }

end Bib
