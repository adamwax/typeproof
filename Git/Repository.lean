import Std.Data.HashMap
import Collab.Codec
import Git.Files
import Store.Bytes

/-!
What is kept about the repository of a project: where each object is, which commit is the last one, and how far that covers
what people did in the project. Commits are only made when someone clones or pulls, so there is usually something that is in
none yet.
-/

namespace Git

open Collab

inductive Place where
  /-- In the file of all objects, as an entry of a pack that goes from one index to another. -/
  | entry (start stop : Nat)
  /-- A file that someone uploaded. Those never change and are never removed. -/
  | upload (doc : DocId)
deriving Repr, Inhabited

/-- An object, and how it is kept. -/
structure Stored where
  kind : Kind
  place : Place
  /-- What it is written as a delta of. -/
  base : Option Id := none
  /-- How many deltas lead to it. -/
  depth : Nat := 0
deriving Repr, Inhabited

/--
Changes that people had made before a push, and that no commit has yet. They come into one of their own after it. The
versions that they wrote are of no use for that, because these lack what was pushed.
-/
structure Owed where
  /-- In the order in which they came. -/
  authors : List UserId
  /-- When the last of the changes was made. -/
  time : Time
deriving Repr, DecidableEq, Inhabited

/-- How far commits cover a file. -/
structure Covered where
  /-- Where the last commit has it. -/
  path : Option String
  /-- What it holds at `revision`. -/
  blob : Id
  /-- How many of its edits need no commit any more. An upload has none. -/
  revision : Revision := 0
  isProgram : Bool := false
  /-- Set if the last commit has something else in this file than `blob`. -/
  owed : Option Owed := none
deriving Repr, DecidableEq, Inhabited

/-- What a clone, a pull or a push adds. All of it counts, or nothing. -/
structure Addition where
  branch : String
  head : Id
  /-- How long the file of all objects is then. -/
  size : Nat
  objects : List (Id × Stored)
  /-- How many changes of the tree need no commit any more. -/
  changes : Nat
  /-- The files that are covered in another way than before, or not any more. -/
  files : List (DocId × Option Covered)
  /-- Set if the last commit lacks some of these changes of the tree. -/
  owed : Option Owed
deriving Inhabited

structure Repository where
  /-- There is only one branch. The first push into an empty project gives it its name. -/
  branch : String := "main"
  /-- The last commit. -/
  head : Option Id := none
  size : Nat := 0
  objects : Std.HashMap Id Stored := ∅
  changes : Nat := 0
  files : Std.HashMap DocId Covered := ∅
  owed : Option Owed := none
deriving Inhabited

def Repository.add (repository : Repository) (addition : Addition) : Option Repository :=
  let { branch, head, size, objects, changes, files, owed } := addition
  if repository.size ≤ size then
    some {
      branch, head := some head, size, changes, owed
      objects := repository.objects.insertMany objects
      files := files.foldl (init := repository.files) fun files (doc, covered) =>
        match covered with
        | some covered => files.insert doc covered
        | none => files.erase doc }
  else none

end Git

namespace Collab.Codec

open Git

instance : Codec Id where
  bytes id := id.bytes
  read input position := (Id.read? input position).map (·, position + 20)
  read_bytes value before after := by
    have : (before ++ value.bytes ++ after).extract before.size (before.size + 20) = value.bytes := by
      have := ByteArray.extract_middle before value.bytes after
      rwa [value.size_bytes] at this
    simp [Id.read?, this, value.size_bytes]

instance : Codec Kind where
  bytes
    | .commit => tagged 1 .empty
    | .tree => tagged 2 .empty
    | .blob => tagged 3 .empty
    | .tag => tagged 4 .empty
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 1 => some (.commit, position)
    | 2 => some (.tree, position)
    | 3 => some (.blob, position)
    | 4 => some (.tag, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Place where
  bytes
    | .entry start stop => tagged 0 (bytes (start, stop))
    | .upload doc => tagged 1 (bytes doc)
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun ((start, stop), position) => (.entry start stop, position)
    | 1 => (read input position).map fun (doc, position) => (.upload doc, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Stored where
  bytes stored := bytes (stored.kind, stored.place, stored.base, stored.depth)
  read input position :=
    (read input position).map fun ((kind, place, base, depth), position) => ({ kind, place, base, depth }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Owed where
  bytes owed := bytes (owed.authors, owed.time)
  read input position := (read input position).map fun ((authors, time), position) => ({ authors, time }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Covered where
  bytes covered := bytes (covered.path, covered.blob, covered.revision, covered.isProgram, covered.owed)
  read input position :=
    (read input position).map fun ((path, blob, revision, isProgram, owed), position) =>
      ({ path, blob, revision, isProgram, owed }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Addition where
  bytes addition := bytes (addition.branch, addition.head, addition.size, addition.objects, addition.changes,
    addition.files, addition.owed)
  read input position :=
    (read input position).map fun ((branch, head, size, objects, changes, files, owed), position) =>
      ({ branch, head, size, objects, changes, files, owed }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

end Collab.Codec
