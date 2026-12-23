import Git.Repository
import Git.Unpack
import Store.ProjectFolder

/-! Reading the objects of a repository, and adding new ones. -/

namespace Git

open Collab
open Store (ProjectFolder)
open System (FilePath)

/-- The objects of a repository, with those that are about to be added. -/
structure Shelf where
  folder : ProjectFolder
  /-- What is in the file of all objects. -/
  entries : ByteArray
  objects : Std.HashMap Id Stored
  /-- New entries, which come behind the others. -/
  added : ByteArray := .empty
  /-- The new objects. They are among `objects` too. -/
  new : Array (Id × Stored) := #[]
  /-- A pack that someone has pushed, with what is in it. -/
  pack : ByteArray := .empty
  arrivals : Std.HashMap Id Arrival := ∅
  /-- Objects that were read or added lately. -/
  recent : Std.HashMap Id ByteArray := ∅
  recentSize : Nat := 0

abbrev Shelving := StateRefT Shelf IO

/-- The largest object, in bytes. No project can have a larger file. -/
def largestObject : Nat := 64 * 1024 * 1024

namespace Shelf

private def mostRecent : Nat := 64 * 1024 * 1024

private def remember (id : Id) (content : ByteArray) : Shelving Unit := do
  unless content.size ≤ mostRecent / 4 do return
  modify fun shelf =>
    let isFull := mostRecent < shelf.recentSize + content.size
    { shelf with
      recent := (if isFull then ∅ else shelf.recent).insert id content
      recentSize := (if isFull then 0 else shelf.recentSize) + content.size }

/-- What an object is, and how many deltas lead to it. -/
def find? (shelf : Shelf) (id : Id) : Option (Kind × Nat) :=
  match shelf.objects[id]? with
  | some { kind, depth, .. } => some (kind, depth)
  | none => shelf.arrivals[id]?.map fun { kind, depth, .. } => (kind, depth)

def kindOf? (shelf : Shelf) (id : Id) : Option Kind :=
  (shelf.find? id).map (·.1)

private def damaged (id : Id) : IO.Error :=
  .userError s!"the object {id} of the repository is damaged"

/-- What an object holds. -/
partial def read (id : Id) : Shelving ByteArray := do
  if let some content := (← get).recent[id]? then return content
  let { folder, entries, added, objects, pack, arrivals, .. } ← get
  let content ← match objects[id]?, arrivals[id]? with
    | some { place := .upload doc, .. }, _ => IO.FS.readBinFile (folder.upload doc)
    | some { place := .entry start _, .. }, _ =>
      let (data, start) := if start < entries.size then (entries, start) else (added, start - entries.size)
      let some { form, size, data := place } := readEntry? data start | throw (damaged id)
      unpacked data place size (match form with | .delta base => some base | _ => none)
    | none, some { base, entry, .. } => unpacked pack entry.data entry.size base
    | none, none => throw (damaged id)
  remember id content
  return content
where
  unpacked (data : ByteArray) (start size : Nat) (base : Option Id) : Shelving ByteArray := do
    let some (content, _) := inflate? data start size | throw (damaged id)
    let some base := base | return content
    match Delta.apply (← read base) content largestObject with
    | .ok content => return content
    | .error _ => throw (damaged id)

private def keep (id : Id) (stored : Stored) (entry : ByteArray := .empty) : Shelving Unit :=
  modify fun shelf => { shelf with
    objects := shelf.objects.insert id stored
    new := shelf.new.push (id, stored)
    added := shelf.added ++ entry }

/-- How long the file of all objects gets. -/
def size (shelf : Shelf) : Nat :=
  shelf.entries.size + shelf.added.size

/-- The most deltas that lead to an object of ours. Each has to be followed to read it. -/
private def deepest : Nat := 50

/-- Adds an object, unless it is there. `like` is one that has much in common with it. -/
def put (kind : Kind) (content : ByteArray) (like : Option Id := none) : Shelving Id := do
  let id := idOf kind content
  if ((← get).objects[id]?).isSome then return id
  let start := (← get).size
  let delta? : Option (Id × Nat × ByteArray) ← do
    let some base := like | pure none
    let some (other, depth) := (← get).find? base | pure none
    if other == kind && depth < deepest then
      pure <| (Delta.make? (← read base) content).map fun delta => (base, depth + 1, delta)
    else pure none
  match delta? with
  | some (base, depth, delta) =>
    let entry := deltaEntry base delta
    keep id { kind, place := .entry start (start + entry.size), base, depth } entry
  | none =>
    let entry := wholeEntry kind content
    keep id { kind, place := .entry start (start + entry.size) } entry
  remember id content
  return id

/-- Keeps an object that came in a pack. `upload` is a file of the project that holds the same, if there is one. A delta stays
one if `isKept` holds for the object that it is made from. -/
def adopt (arrival : Arrival) (upload : Option DocId) (isKept : Id → Bool) : Shelving Unit := do
  let { id, kind, base, depth, entry, stop, .. } := arrival
  let { objects, pack, .. } ← get
  let start := (← get).size
  match upload, base with
  | some doc, _ => keep id { kind, place := .upload doc }
  | none, none =>
    let entry := entryStart (.inl kind) entry.size ++ pack.extract entry.data stop
    keep id { kind, place := .entry start (start + entry.size) } entry
  | none, some base =>
    if depth ≤ deepest && (isKept base || objects.contains base) then
      let entry := entryStart (.inr base) entry.size ++ pack.extract entry.data stop
      keep id { kind, place := .entry start (start + entry.size), base, depth } entry
    else discard <| put kind (← read id)

/-- Adds a file that someone uploaded. It stays where it is. -/
def putUpload (doc : DocId) : Shelving Id := do
  let id := idOf .blob (← IO.FS.readBinFile ((← get).folder.upload doc))
  if ((← get).objects[id]?).isNone then keep id { kind := .blob, place := .upload doc }
  return id

/-- Adds the folders that some files are in. `like` has the folders of other files, by their paths. Returns also those of
these. -/
def putFolders (files : Files) (like : Std.HashMap String Id) : Shelving (Id × Std.HashMap String Id) := do
  let made ← IO.mkRef (∅ : Std.HashMap String Id)
  let top ← files.write fun path content => do
    let id ← put .tree content like[path]?
    made.modify (·.insert path id)
    return id
  return (top, ← made.get)

/-- The files of a commit. -/
def filesOf (commit : Id) (most : Nat) : Shelving (Except String Files) := do
  let some { tree, .. } := readCommit? (← read commit) | throw (damaged commit)
  (Files.read tree most fun folder => read folder).run

/-- When a commit was made, and what it leads to. -/
def linksOf (commit : Id) : Shelving CommitLinks := do
  let some links := readCommit? (← read commit) | throw (damaged commit)
  return links

end Shelf

end Git
