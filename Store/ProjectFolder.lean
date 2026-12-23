import Collab.Account
import Collab.FileTree
import Store.DocumentFile
import Store.Encoding
import Store.Sha256
import Store.TreeLog

namespace Store

open System (FilePath)
open Collab

/-- Where everything that belongs to one project is kept. -/
structure ProjectFolder where
  path : FilePath

namespace ProjectFolder

/--
Clients choose the ids of files. In hexadecimal any id is safe as a file name, and two ids never
share a file, even on a disk that ignores case.
-/
private def nameOf (doc : DocId) : String :=
  toHex doc.toUTF8

/-- File names may have 255 bytes. -/
def idAllowed (doc : DocId) : Bool :=
  !doc.isEmpty && doc.utf8ByteSize ≤ 100

/-- The changes that led to the files and folders of the project. -/
def tree (folder : ProjectFolder) : FilePath :=
  folder.path / "tree.log"

/-- Holds the id of the main file once someone has chosen one. -/
def root (folder : ProjectFolder) : FilePath :=
  folder.path / "root"

/-- The files of a text, without their extensions. -/
def document (folder : ProjectFolder) (doc : DocId) : FilePath :=
  folder.path / "documents" / nameOf doc

/-- A file that is not text, as it was uploaded. It stays there when someone deletes it, because Git still needs it. -/
def upload (folder : ProjectFolder) (doc : DocId) : FilePath :=
  folder.path / "uploads" / nameOf doc

/-- What there is of the project for Git. -/
def git (folder : ProjectFolder) : FilePath :=
  folder.path / "git"

/-- What the compiles of one root file work in. -/
def compile (folder : ProjectFolder) (root : DocId) : FilePath :=
  folder.path / "compile" / nameOf root

/-- The commands that the document had when it was last compiled. -/
def commands (folder : ProjectFolder) : FilePath :=
  folder.path / "commands"

/-- The words that the project has learned, one in each line. -/
def words (folder : ProjectFolder) : FilePath :=
  folder.path / "words"

/-- Everything that people have done with comments. -/
def comments (folder : ProjectFolder) : FilePath :=
  folder.path / "comments.log"

/-- Where the comments are by now. -/
def marks (folder : ProjectFolder) : FilePath :=
  folder.path / "marks"

def pdfs (folder : ProjectFolder) : FilePath :=
  folder.path / "pdfs"

def pdf (folder : ProjectFolder) (build : String) : FilePath :=
  folder.pdfs / s!"{build}.pdf"

/-- Where everything in that PDF was read. -/
def sources (folder : ProjectFolder) (build : String) : FilePath :=
  folder.pdfs / s!"{build}.sources"

/-- Has pages with newer text than the PDF that they belong to, as long as someone has the project open. -/
def pages (folder : ProjectFolder) : FilePath :=
  folder.path / "pages"

/-- Holds the last change that is not an edit, such as a new name for a file. -/
def changed (folder : ProjectFolder) : FilePath :=
  folder.path / "changed"

/-- The folders in it that are always there. -/
def folders (folder : ProjectFolder) : Array FilePath :=
  #["documents", "uploads", "pdfs"].map fun (name : String) => folder.path / name

def create (folder : ProjectFolder) : IO Unit := do
  for inner in folder.folders do IO.FS.createDirAll inner
  Disk.syncPath folder.path
  if let some parent := folder.path.parent then Disk.syncPath parent

private def notText : String := "That file is not text."

/-- A text as it is kept here, or the reason why it cannot be edited. -/
private def kept (text : String) : Except String String := do
  if text.contains '\x00' then throw notText
  if longestText < text.length then
    throw s!"That file has more than {longestText} characters, so it cannot be edited here."
  return text.replace "\r\n" "\n"

/-- The text in a file, or the reason why it cannot be edited. -/
def textOf (content : ByteArray) : Except String String := do
  if (content.findIdx? (· == 0)).isSome then throw notText
  let some text := String.fromUTF8? content
    | throw "That file is not in UTF-8. TeX can read it, but to edit it here, save it in UTF-8 and upload it again."
  kept text

/-- The text in a file that is to replace another text, so it is most likely one too. If it is not in UTF-8, this also returns what it was
read as. A mark at the start that only names the encoding is no part of the text. -/
def successorOf (content : ByteArray) : Except String (String × Option String) := do
  if let some text := Encoding.utf16? content then return (← kept text, some "UTF-16")
  if (content.findIdx? (· == 0)).isSome then throw notText
  if let some text := String.fromUTF8? content then return (← kept (text.dropPrefix "\uFEFF").copy, none)
  -- In PostScript, only the fonts know which letters the bytes stand for.
  if content.extract 0 4 == "%!PS".toUTF8 then throw notText
  return (← kept (Encoding.windows1252 content), some "Windows-1252")

/--
Adds a new file. A text can then be edited, and anything else is kept as it is. Returns where it is, which
is not synced yet. An empty text needs no file.
-/
def write (folder : ProjectFolder) (doc : DocId) (origin : Origin) (content : ByteArray) :
    IO (Option FilePath) := do
  match textOf content with
  | .ok "" => return none
  | .ok text => DocumentFile.create (folder.document doc) [{ origin, op := [.insert text] }]
  | .error _ =>
    Disk.write (folder.upload doc) content
    return folder.upload doc

/-- Finishes a new project whose files are `written` already. -/
def complete (folder : ProjectFolder) (origin : Origin) (changes : List TreeChange) (root : Option DocId)
    (written : Array FilePath) : IO Unit := do
  let made := some (origin.author, origin.time)
  Log.create folder.tree (changes.map fun change => encode ({ change, made } : TreeEntry))
  root.forM (Disk.write folder.root ·.toUTF8)
  Disk.syncAll (written ++ root.toArray.map (fun _ => folder.root) ++ folder.folders ++ #[folder.tree, folder.path])

/-- Whether a project can learn a word. The page looks for words in texts, so it never asks for others. -/
def wordAllowed (word : String) : Bool :=
  !word.isEmpty && word.length ≤ 100 && !word.any fun c => c.isWhitespace || c.val < 32

/-- How many words a project can learn. Everyone in it hears all of them whenever they change. -/
def mostWords : Nat := 10000

def readWords (folder : ProjectFolder) : IO (List String) := do
  unless ← folder.words.pathExists do return []
  return (← IO.FS.lines folder.words).toList

def writeWords (folder : ProjectFolder) (words : List String) : IO Unit :=
  Disk.replace folder.words ("\n".intercalate words).toUTF8

/-- Makes a new project out of the files and folders of another one, without their history, and of the words that it has
learned. -/
def fill (folder : ProjectFolder) (tree : FileTree) (root : Option DocId) (contents : Array (DocId × IO ByteArray))
    (words : List String) (origin : Origin) : IO Unit := do
  folder.create
  unless words.isEmpty do folder.writeWords words
  let written ← contents.filterMapM fun (doc, content) => do folder.write doc origin (← content)
  -- The path of a folder comes before those of everything in it.
  let nodes := tree.nodes.toList.filterMap fun (doc, node) => (tree.path doc).map (·, TreeChange.create doc node)
  folder.complete origin ((nodes.mergeSort fun (path, _) (other, _) => path ≤ other).map (·.2)) root written

/-- This does not wait for the disk. If the power fails, no more than a date is lost. -/
def writeLastChange (folder : ProjectFolder) (change : LastChange) : IO Unit :=
  Disk.write folder.changed (encode change)

/-- The last change of the project, if it is known. Edits are only in the logs of their documents, and the last of them is in the
log that was written last. -/
def readLastChange (folder : ProjectFolder) : IO (Option LastChange) := do
  let noted : Option LastChange ←
    if ← folder.changed.pathExists then decode <$> IO.FS.readBinFile folder.changed else pure none
  let logs := (← (folder.path / "documents").readDir).filter (·.path.extension == some "log")
  let logs ← logs.mapM fun log => return (log.path, (← log.path.metadata).modified)
  let latest := logs.getMax? fun (_, time) (_, other) => time < other
  let edit := (← latest.bindM fun (log, _) => DocumentFile.readLastOrigin log).map fun { author, time, .. } =>
    { user := author, time : LastChange }
  return (noted.toArray ++ edit.toArray).getMax? fun change other => change.time < other.time

/-- The main file that someone chose. It may have been deleted since. -/
def readRoot (folder : ProjectFolder) : IO (Option DocId) := do
  unless ← folder.root.pathExists do return none
  return String.fromUTF8? (← IO.FS.readBinFile folder.root)

def writeRoot (folder : ProjectFolder) (doc : DocId) : IO Unit :=
  Disk.replace folder.root doc.toUTF8

/-- A name for the contents of a list of commands. -/
def nameOfCommands (list : ByteArray) : String :=
  toHex ((sha256 list).extract 0 8)

def readCommands (folder : ProjectFolder) : IO (Option ByteArray) := do
  unless ← folder.commands.pathExists do return none
  return some (← IO.FS.readBinFile folder.commands)

def writeCommands (folder : ProjectFolder) (list : ByteArray) : IO Unit :=
  Disk.replace folder.commands list

end ProjectFolder

end Store
