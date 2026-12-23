import Collab.Document.Variant
import Collab.FileTree
import Std.Data.HashMap
import Std.Data.HashSet
import Store.Disk

/-!
The folder with the files of a project, for the programs that work on it.

The sandbox of a program that stays holds on to the folder that it was given. So the folder has to stay where it is, and only what
is different may change in it.
-/

namespace Net.Compiler

open System (FilePath)

inductive Content where
  | text (text : String)
  /-- A file that lies elsewhere and is not copied. -/
  | file (path : FilePath)
deriving Hashable

/-- Which text of a file a program gets to see. -/
structure Version where
  /-- What the project calls the file. -/
  name : Collab.DocId
  text : Collab.Variant := { revision := 0 }
  /-- What leads from there to the text of the revision, which people have. -/
  missing : Thunk Collab.Op := .pure []

instance : BEq Version where
  beq one other := one.name == other.name && one.text == other.text

/-- A file of the project, with its path from the top, such as `chapters/intro.tex`. -/
structure Source where
  path : String
  content : Content
  version : Version := { name := path }

/-- What tells one content from another, without keeping all of it. -/
private inductive Mark where
  | text (size : Nat) (hash : UInt64)
  | file (path : FilePath)
deriving BEq

private def markOf : Content → Mark
  | .text text => .text text.utf8ByteSize (hash text)
  | .file path => .file path

structure InputFolder where
  private mk ::
  path : FilePath
  /-- What is in it. -/
  private files : IO.Ref (Std.HashMap String Mark)
  versions : IO.Ref (Std.HashMap String Version)

namespace InputFolder

/-- Where the files are that were in a folder before it was made again, until it is filled. -/
private def last (path : FilePath) : FilePath := path.toString ++ ".last"

/-- Starts with an empty folder. Whatever was in it is gone soon. -/
def make (path : FilePath) : IO InputFolder := do
  if ← (last path).pathExists then IO.FS.removeDirAll (last path)
  if ← path.pathExists then IO.FS.rename path (last path)
  IO.FS.createDirAll path
  return { path, files := ← IO.mkRef ∅, versions := ← IO.mkRef ∅ }

/-- Where a file is until it takes its place in the folder, so that nobody ever sees a part of one. -/
private def next (folder : InputFolder) : FilePath := folder.path.toString ++ ".next"

/-- Whether packages make a PDF of a file, and another one once the file is newer than that. -/
private def isConverted (path : String) : Bool := [".svg", ".eps"].any (path.toLower.endsWith ·)

/-- Writes a file that is newer than what was made up to a second. Documents compare dates without fractions of one. -/
private def writeAfter (made : Int) (path : FilePath) (data : ByteArray) : IO Unit := do
  Store.Disk.write path data
  let { sec, nsec } := (← path.metadata).modified
  if sec == made then
    -- The clock that files get their dates from can be some milliseconds late.
    IO.sleep (1020 - nsec / 1000000)
    Store.Disk.write path data

/-- Puts a file next to the folder. If packages convert it, it is only as old as in the folder before if it is the same. An upload
could be older than what a compile has made of the version before, if that was running then. -/
private def prepare (folder : InputFolder) (path : String) (content : Content) (made : Int) : IO Unit := do
  if !isConverted path then
    return ← match content with
      | .text text => Store.Disk.write folder.next text.toUTF8
      | .file original => IO.FS.hardLink original folder.next
  let data ← match content with
    | .text text => pure text.toUTF8
    | .file original => IO.FS.readBinFile original
  let before := last folder.path / path
  if (← (IO.FS.readBinFile before).toBaseIO).toOption == some data then IO.FS.hardLink before folder.next
  else writeAfter made folder.next data

private def put (folder : InputFolder) (path : String) (content : Content) (made : Int) : IO Unit := do
  let target := folder.path / path
  if let some parent := target.parent then IO.FS.createDirAll parent
  -- It is empty by now, or it would not be in the way.
  if ← target.isDir then IO.FS.removeDirAll target
  Store.Disk.remove folder.next
  folder.prepare path content made
  IO.FS.rename folder.next target

/-- Makes the folder have just these files. After an error, nothing is certain about it. `made` is the second in which programs
last wrote anything that they made of the files before. -/
def fill (folder : InputFolder) (sources : Array Source) (made : Int := 0) : IO Unit := do
  let before ← folder.files.get
  let after := Std.HashMap.ofList (sources.toList.map fun { path, content, .. } => (path, markOf content))
  -- What goes can be in the way of what comes.
  let gone := before.keys.filter (!after.contains ·)
  for path in gone do Store.Disk.remove (folder.path / path)
  -- On some disks, names that differ only in case are one file, and then a file is gone together with the other.
  let missing := Std.HashSet.ofList (gone.map (·.toLower))
  for { path, content, .. } in sources do
    if before[path]? != after[path]? || missing.contains path.toLower then folder.put path content made
  if ← (last folder.path).pathExists then IO.FS.removeDirAll (last folder.path)
  folder.files.set after
  folder.versions.set (.ofList (sources.toList.map fun { path, version, .. } => (path, version)))

end InputFolder

end Net.Compiler
