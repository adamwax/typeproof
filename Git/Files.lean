import Std.Data.TreeMap
import Collab.FileTree
import Git.Names
import Git.Object

namespace Git

/-- A file in a commit. -/
structure File where
  blob : Id
  /-- Whether it may be run as a program. Nothing here does that, but other copies want to keep it. -/
  isProgram : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The files of a commit, by their paths. A folder without files is nothing to Git. -/
abbrev Files := Std.TreeMap String File

namespace Files

variable {m : Type → Type} [Monad m]

/--
Writes the folders that some files are in. `put` gets the path of each folder and what is in it, and returns its name as an
object.
-/
def write (files : Files) (put : String → ByteArray → m Id) : m Id :=
  let items := files.toList.map fun (path, file) => (path.splitOn "/", file)
  go (items.foldl (init := 1) fun depth (parts, _) => max depth parts.length) "" items
where
  go : (depth : Nat) → (above : String) → (items : List (List String × File)) → m Id
    | 0, above, _ => put above .empty
    | depth + 1, above, items => do
      -- What is in one folder stands together, because the paths are in order.
      let groups := items.splitBy fun (one, _) (other, _) => one.head? == other.head?
      let found ← groups.toArray.mapM fun group => do
        match group with
        | [([name], { blob, isProgram })] =>
          return { mode := if isProgram then .program else .file, name := name.toUTF8, id := blob : Item }
        | _ =>
          let name := (group.head?.bind (·.1.head?)).getD ""
          let id ← go depth s!"{above}{name}/" (group.map fun (parts, file) => (parts.tail, file))
          return { mode := .folder, name := name.toUTF8, id }
      put above (writeTree found)

/--
Reads the files of the folder `id` and of all folders in it. `read` reads a folder. Fails with a reason if there is something
that a project cannot have, or if there are more than `most` files.
-/
def read (id : Id) (most : Nat) (readFolder : Id → m ByteArray) : ExceptT String m Files := do
  let mut files : Files := ∅
  let mut waiting := [("", id)]
  -- Each round reads one folder, and a folder that holds nothing cannot be in another.
  let mut folders := 0
  -- A single path can be from before paths had a longest length, so only all of them together have one here.
  let mut room := 2 * most * Collab.longestPath
  repeat
    let (above, id) :: rest := waiting | break
    waiting := rest
    folders := folders + 1
    let some items := readTree? (← readFolder id) | throw s!"The folder {above} is damaged."
    for { mode, name, id } in items do
      let some name := String.fromUTF8? name
        | throw s!"{above}{String.fromUTF8Lossy name} has a name that is not in UTF-8. Rename it."
      let path := above ++ name
      if room < path.utf8ByteSize then throw "The paths of all files are too long together."
      room := room - path.utf8ByteSize
      match mode with
      | .folder => waiting := (path ++ "/", id) :: waiting
      | .file => files := files.insert path { blob := id }
      | .program => files := files.insert path { blob := id, isProgram := true }
      | .link => throw s!"{path} is a symbolic link, and a project here cannot have any. Put a copy of the file there."
      | .repository =>
        throw s!"{path} is a submodule, and a project here cannot have any. Add its files instead."
    if most < files.size || most < folders then throw s!"There are more than {most} files and folders."
  return files

end Files

end Git
