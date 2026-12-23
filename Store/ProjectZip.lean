import Biber.Unicode
import Latex.Latexmkrc
import Latex.MainFile
import Store.ProjectFolder
import Store.Zip

/-!
Whole projects from files that are there already, such as those of a zip. In these paths, that of a folder ends in a slash.
-/

namespace Store.ProjectZip

open System (FilePath)
open Collab
open Latex (Latexmkrc)

/-- The folder that everything is in, if there is one. -/
private def enclosing (paths : Array String) : Option String := do
  let folder := ((← paths[0]?).splitOn "/").headD "" ++ "/"
  if paths.all (·.startsWith folder) then some folder else none

/--
The folder to put a project into, so that it comes back from its zip as it was. That takes one only if the
project is in a single folder already, because `unpack` drops the outermost one.
-/
def wrapping (paths : Array String) (project : String) : String :=
  if (enclosing (paths.filter (!isClutter ·))).isNone then ""
  else
    let name := project.map fun c => if c == '/' then '-' else c
    (if nameAllowed name && !isClutter s!"{name}/" then name else "project") ++ "/"

/-- The most files and folders that a project can get from a zip. -/
def mostFiles : Nat := 5000

/-- The largest file that a project can get, in megabytes. -/
def largestFile : Nat := 64

/-- How large all files of a zip can be together, in megabytes. -/
def largestProject : Nat := 512

private def megabytes (count : Nat) : Nat := count * 1024 * 1024

/-- A project that is being made. -/
private structure Draft where
  tree : FileTree := ∅
  /-- The changes that led to `tree`. -/
  changes : Array TreeChange := #[]
  folders : Std.HashMap String DocId := ∅
  /-- Everything that is not synced yet. -/
  written : Array FilePath := #[]
  /-- What the TeX files say about which of them is the main one. -/
  sources : Latex.Sources := {}

private def Draft.add (draft : Draft) (doc : DocId) (node : Node) (path : String) :
    Except String Draft := do
  if mostFiles ≤ draft.changes.size then throw s!"The zip has more than {mostFiles} files and folders."
  if let some problem := nameProblem? node.name <|> pathProblem? (path.dropSuffix '/').copy then
    throw s!"The zip has a file or folder called {path.quote}. {problem}"
  let change := .create doc node
  let some tree := draft.tree.change change | throw s!"The zip has two files with the same name: {path}"
  return { draft with tree, changes := draft.changes.push change }

/-- Adds the folders on the way to `path` that are not there yet. Returns the last of them. -/
private def Draft.addFolders (draft : Draft) (path : String) : ExceptT String IO (Draft × Option DocId) := do
  let mut draft := draft
  let mut parent : Option DocId := none
  let mut above := ""
  for name in (path.splitOn "/").dropLast do
    above := s!"{above}{name}/"
    unless draft.folders.contains above do
      let folder ← randomHex 16
      draft ← draft.add folder { parent, name, kind := .folder } above
      draft := { draft with folders := draft.folders.insert above folder }
    parent := draft.folders[above]?
  return (draft, parent)

/-- The file to compile, if there is one. The `settings?` are the text of the project's `latexmkrc`, which can name that file. -/
def mainOf (files : Array (String × DocId)) (sources : Latex.Sources) (settings? : Option String) : Option DocId := do
  let named := settings?.elim [] fun text => (Latexmkrc.read text "main.tex" (files.toList.map (·.1))).mainFiles
  let starts (path : String) : Bool := sources.files.any fun source => source.path == path && (source.hasClass || source.hasText)
  let main ← named.find? starts <|> named.head? <|> sources.main? <|> some "main.tex"
  (files.find? (·.1 == main)).map (·.2)

/-- Puts the file that a link leads to in its place. Projects have no links. -/
private def followLinks (zip : ByteArray) (items : Array Zip.Item) : Except String (Array Zip.Item) := do
  let files := items.foldl (init := (∅ : Std.HashMap String Zip.Item)) fun files item => files.insert item.path item
  let next? (link : Zip.Item) : Option Zip.Item := do
    guard (link.size < 1000)
    let target ← String.fromUTF8? (← (link.content zip).toOption)
    guard (!target.startsWith "/")
    files[← pathFrom? ("/".intercalate (link.path.splitOn "/").dropLast) target]?
  items.mapM fun item => do
    let mut found := item
    -- Links can lead to others, and also in a circle.
    for _ in [0:10] do
      if found.isLink then found := (next? found).getD found
    if found.isLink then throw s!"The zip has a link instead of a file: {item.path}. Put a copy of the file there."
    return { found with path := item.path }

/-- Makes a project in a new folder from files and folders with these paths. If it is not known which one is the `main` file, this looks
for it. -/
def make (items : Array (String × ExceptT String IO ByteArray)) (main : Option String) (folder : ProjectFolder)
    (origin : Origin) : ExceptT String IO Unit := do
  folder.create
  let mut draft : Draft := {}
  for (path, read) in items do
    let (next, parent) ← draft.addFolders path
    draft := next
    let name := (path.splitOn "/").getLastD ""
    unless name.isEmpty do
      let content ← read
      let doc ← randomHex 16
      draft ← draft.add doc { parent, name, kind := .file } path
      let written ← folder.write doc origin content
      draft := { draft with written := draft.written ++ written.toArray, sources := draft.sources.add path content }
  let files := draft.tree.files.toArray.map fun (doc, path) => (path, doc)
  let settings? := Latexmkrc.names.findSome? fun name => items.find? (·.1 == name)
  let settings? ← settings?.mapM fun (_, read) => String.fromUTF8Lossy <$> read
  let root := main.elim (mainOf files draft.sources settings?) fun main => (files.find? (·.1 == main)).map (·.2)
  folder.complete origin draft.changes.toList root draft.written

/-- Makes a project from a zip in a new folder, or says what is wrong with the zip. -/
def unpack (zip : ByteArray) (folder : ProjectFolder) (origin : Origin) : ExceptT String IO Unit := do
  let items ← followLinks zip ((← Zip.items zip mostFiles).filter (!isClutter ·.path))
  if let some item := items.find? (megabytes largestFile < ·.size) then
    throw s!"The zip has a file that is larger than {largestFile} MB: {item.path}"
  if megabytes largestProject < items.foldl (· + ·.size) 0 then
    throw s!"The files in the zip are larger than {largestProject} MB together."
  let outermost := (enclosing (items.map (·.path))).getD ""
  let files := items.map fun item =>
    -- All of them together could take a lot of memory.
    (Biber.Unicode.nfc (item.path.drop outermost.length).copy, .mk (IO.lazyPure fun _ => item.content zip))
  make files none folder origin

end Store.ProjectZip
