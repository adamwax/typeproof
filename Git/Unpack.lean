import Std.Data.HashMap
import Std.Data.HashSet
import Git.Names
import Git.Pack

/-!
What comes in a pack from someone else. Nothing of it can be relied on: the names of objects are worked out from what they
hold, everything that they refer to has to be there, and there are limits, because a small pack can stand for any amount of
data.
-/

namespace Git

/-- How much a pack can hold, in bytes. -/
structure Limits where
  /-- For one object. -/
  largest : Nat
  /-- For all objects together, with those that are only needed to make others. -/
  whole : Nat

/-- An object that came in a pack. -/
structure Arrival where
  id : Id
  kind : Kind
  size : Nat
  /-- What it is written as a delta of. -/
  base : Option Id
  /-- How many deltas lead to it. -/
  depth : Nat
  entry : Entry
  start : Nat
  stop : Nat
deriving Inhabited

namespace Unpack

/-- Where an entry stands, and what is known about it so far. -/
private structure Raw where
  entry : Entry
  start : Nat
  stop : Nat
  /-- The first entry that is a delta of this one, and the next one with the same base, each counted from one. -/
  child : Nat := 0
  next : Nat := 0
  found : Option Arrival := none
deriving Inhabited

private structure State where
  limits : Limits
  /-- How many objects there are, with those that were here before. None can be needed that is not one of them. -/
  amount : Nat
  raw : Array Raw := #[]
  /-- Entries that are deltas of an object that is known by its name. -/
  waiting : Std.HashMap Id (List Nat) := ∅
  /-- What the objects refer to. -/
  needs : Std.HashMap Id Kind := ∅
  /-- How many bytes have been unpacked. -/
  unpacked : Nat := 0

private abbrev Work := ExceptT String (StateRefT State IO)

private def damaged : String := "What arrived is damaged."

def megabytes (bytes : Nat) : String := s!"{bytes / 1024 / 1024} MB"

private def count (size : Nat) : Work Unit := do
  let { limits, unpacked, .. } ← get
  if limits.largest < size then throw s!"There is a file that is larger than {megabytes limits.largest}."
  if limits.whole < unpacked + size then
    throw s!"All versions of all files are larger than {megabytes limits.whole} together."
  modify ({ · with unpacked := unpacked + size })

private def incomplete : String :=
  "The history is not complete. If this is a shallow clone, run `git fetch --unshallow` first."

private def need (id : Id) (kind : Kind) : Work Unit := do
  let { needs, amount, .. } ← get
  if let some other := needs[id]? then
    unless other == kind do throw damaged
  else if amount ≤ needs.size then throw incomplete
  else modify fun state => { state with needs := state.needs.insert id kind }

/-- Notes what an object refers to. -/
private def look (kind : Kind) (content : ByteArray) : Work Unit := do
  match kind with
  | .commit =>
    let some { tree, parents, .. } := readCommit? content | throw "There is a damaged commit."
    need tree .tree
    for parent in parents do need parent .commit
  | .tree =>
    let some items := readTree? content | throw "There is a damaged folder."
    for { mode, name, id } in items do
      if let some problem := problemWith? name then throw problem
      match mode with
      | .folder => need id .tree
      | .repository => pure ()
      | .file | .program | .link => need id .blob
  | .blob | .tag => pure ()

/-- The entry that begins at `start`, among those before the last one. -/
private def indexAt? (raw : Array Raw) (start : Nat) : Option Nat := Id.run do
  let mut low := 0
  let mut high := raw.size
  while low < high do
    let middle := (low + high) / 2
    if raw[middle]!.start < start then low := middle + 1 else high := middle
  return if raw[low]?.any (·.start == start) then some low else none

/-- Goes through all entries, one after another. Those that are not deltas are known at once. -/
private def readAll (data : ByteArray) (amount first last : Nat) : Work Unit := do
  let mut start := first
  for index in [0:amount] do
    let some entry := readEntry? data start | throw damaged
    count entry.size
    let some (content, stop) := inflate? data entry.data entry.size | throw damaged
    if last < stop then throw damaged
    let mut raw : Raw := { entry, start, stop }
    match entry.form with
    | .whole kind =>
      look kind content
      let id := idOf kind content
      raw := { raw with found := some { id, kind, size := entry.size, base := none, depth := 0, entry, start, stop } }
    | .delta base => modify fun state => { state with waiting := state.waiting.alter base fun others => index :: others.getD [] }
    | .deltaAt place =>
      let some base := indexAt? (← get).raw place | throw damaged
      raw := { raw with next := (← get).raw[base]!.child }
      modify fun state => { state with raw := state.raw.modify base ({ · with child := index + 1 }) }
    modify fun state => { state with raw := state.raw.push raw }
    start := stop
  unless start == last do throw damaged

/-- An object whose deltas are being worked out. -/
private structure Open where
  id : Id
  kind : Kind
  content : ByteArray
  depth : Nat
  /-- Those that are left. -/
  rest : List Nat
deriving Inhabited

/-- The entries that are deltas of an object, which is this entry if it is in the pack. -/
private def deltasOf (id : Id) (index : Option Nat) : Work (List Nat) := do
  let { raw, waiting, .. } ← get
  let named := waiting[id]?.getD []
  unless named.isEmpty do modify fun state => { state with waiting := state.waiting.erase id }
  let mut found := named
  let mut next := (index.map (raw[·]!.child)).getD 0
  while 0 < next do
    found := (next - 1) :: found
    next := raw[next - 1]!.next
  return found

/-- The most bytes of objects that are kept at the same time because deltas of them are left. -/
private def mostOpen : Nat := 1024 * 1024 * 1024

/-- Works out all deltas of an object, those of them, and so on. -/
private def follow (data : ByteArray) (first : Open) : Work Unit := do
  let mut stack := #[first]
  let mut size := first.content.size
  repeat
    let some { id := base, kind, content, depth, rest } := stack.back? | break
    let index :: rest := rest | break
    -- One that has no more deltas is not kept, and so a long chain of them takes little memory.
    stack := if rest.isEmpty then stack.pop else stack.set! (stack.size - 1) { id := base, kind, content, depth, rest }
    if rest.isEmpty then size := size - content.size
    let { entry, start, stop, .. } := (← get).raw[index]!
    let some (delta, _) := inflate? data entry.data entry.size | throw damaged
    count (← Delta.sizeOf delta)
    let object ← Delta.apply content delta (← get).limits.largest
    look kind object
    let id := idOf kind object
    let depth := depth + 1
    let found := some { id, kind, size := object.size, base, depth, entry, start, stop }
    modify fun state => { state with raw := state.raw.modify index ({ · with found }) }
    let deltas ← deltasOf id index
    unless deltas.isEmpty do
      stack := stack.push { id, kind, content := object, depth, rest := deltas }
      size := size + object.size
      if mostOpen < size then throw "Too many versions of large files belong together."

end Unpack

open Unpack in
/--
Works out the objects of the pack that is in `data` from `start` on. `known` reads an object that was here before, with how
many deltas lead to it, and `kindOf` tells what one is. `amount` is how many of those there are.
-/
def unpack (data : ByteArray) (start : Nat) (limits : Limits) (amount : Nat) (kindOf : Id → Option Kind)
    (known : Id → ExceptT String IO (Kind × ByteArray × Nat)) : ExceptT String IO (Array Arrival) := do
  let some (entries, first, last) := openPack? data start | throw damaged
  -- An entry has at least nine bytes.
  unless entries * 9 ≤ last - first do throw damaged
  let work : Work Unit := do
    readAll data entries first last
    for index in [0:entries] do
      let { entry, found, .. } := (← get).raw[index]!
      if let (some { id, kind, .. }, .whole _) := (found, entry.form) then
        let rest ← deltasOf id index
        unless rest.isEmpty do
          let some (content, _) := inflate? data entry.data entry.size | throw damaged
          follow data { id, kind, content, depth := 0, rest }
    for id in (← get).waiting.keysArray do
      let rest ← deltasOf id none
      unless rest.isEmpty do
        let (kind, content, depth) ← (known id).run >>= liftExcept
        follow data { id, kind, content, depth, rest }
  let (outcome, state) ← (work.run.run { limits, amount := entries + amount } : IO _)
  liftExcept outcome
  let mut arrivals := .emptyWithCapacity entries
  let mut here : Std.HashMap Id Kind := .emptyWithCapacity entries
  for { found, .. } in state.raw do
    let some arrival := found | throw damaged
    arrivals := arrivals.push arrival
    here := here.insert arrival.id arrival.kind
  for (id, kind) in state.needs do
    match here[id]?.orElse fun _ => kindOf id with
    | some other => unless other == kind do throw damaged
    | none => throw incomplete
  return arrivals

end Git
