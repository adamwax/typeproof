import Collab.Codec
import Collab.FileTree
import Store.Journal

namespace Store

open System (FilePath)
open Collab

/-- A change of the files and folders of a project. -/
structure TreeEntry where
  change : TreeChange
  /-- Who made it, and when. Before projects could be had with Git, nobody kept that. -/
  made : Option (UserId × Time)
deriving Repr, DecidableEq, Inhabited

/-- The log of all changes of the files and folders of a project. -/
abbrev TreeLog := Journal FileTree TreeEntry

end Store

namespace Collab.Codec

open Store

instance : Codec TreeEntry where
  bytes
    | { change, made := none } => bytes change
    | { change, made := some made } => tagged 4 (bytes (made, change))
  read input position := do
    let (tag, next) ← readByte input position
    if tag = 4 then
      (read input next).map fun ((made, change), position) => ({ change, made := some made }, position)
    else (read input position).map fun (change, position) => ({ change, made := none }, position)
  read_bytes value before after := by
    obtain ⟨change, made | made⟩ := value
    · have first : ∃ tag, readByte (before ++ bytes change ++ after) before.size = some (tag, before.size + 1) ∧ tag ≠ 4 := by
        cases change <;> exact ⟨_, readByte_tagged .., by decide⟩
      obtain ⟨tag, isTag, other⟩ := first
      simp [isTag, other, read_bytes]
    · simp

end Collab.Codec

namespace Store.TreeLog

open System (FilePath)
open Collab

def openAt (path : FilePath) : IO TreeLog :=
  Journal.openAt path (∅ : FileTree) fun tree entry => tree.change entry.change

/-- All changes that there have been so far. -/
def readAll (path : FilePath) : IO (Array TreeEntry) := do
  unless ← path.pathExists do return #[]
  let some entries := (Log.scan (← IO.FS.readBinFile path) 0).records.mapM decode
    | throw <| .userError s!"{path} holds a change that cannot be read"
  return entries

end Store.TreeLog
