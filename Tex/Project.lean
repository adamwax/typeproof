import Std.Data.HashSet
import Biber.Unicode
import Tex.Dealings
import Tex.Files
import Tex.Tree

/-!
# Where a job finds its files

A job reads the files of a project, what programs wrote for it before, and what comes with TeX. It writes to one folder
only, and in a process that stays, not even there: what such a job writes is only in memory until the pass is done.
-/

namespace Tex

open System (FilePath)

/-- The folders of a job. -/
structure Project where
  /-- The folder with the files of the project. -/
  input : String
  /-- The folder for everything that is written. -/
  output : String
  /-- The path of the root file in the input folder. Its extension does not matter. -/
  root : String
  /-- More folders of the project to look for files in, by their paths in the input folder. With `//` at its end, one stands for
  all folders in it, too. -/
  search : List String := []
  trees : Trees
  /-- Collects what the job does with files, if someone wants to know. -/
  knowledge? : Option Knowledge := none

namespace Project

/-- Resolves `.` and `..` in a path, and returns `none` if it is absolute or leaves the folder that it starts from. -/
def normalize (path : String) : Option (List String) := do
  guard (!path.startsWith "/")
  let mut parts := []
  for part in path.splitOn "/" do
    if part == ".." then
      let _ :: outer := parts | none
      parts := outer
    else if part != "." && !part.isEmpty then parts := part :: parts
  return parts.reverse

/-- The path of a file that is named from a folder, unless the name is absolute or leads out of the folder. -/
def inside? (folder name : String) : Option String := do
  let parts ← normalize name
  guard !parts.isEmpty
  return "/".intercalate (folder :: parts)

/-- The names for a file of the project from its top, the best one first: next to the root file, and at the top. There are
none for an absolute name. -/
private def usualNames (project : Project) (name : String) : List String :=
  if name.startsWith "/" then [] else
  ((FilePath.mk project.root).parent.map fun folder => s!"{folder}/{name}").toList ++ [name]

/-- The same with those in the folders to search. TeX does not search for a file if its name says that it is right here. -/
private def names (project : Project) (name : String) : List String :=
  project.usualNames name ++ if ["/", "./", "../"].any (name.startsWith ·) then [] else
    project.search.map fun folder => if folder.endsWith "/" then folder ++ name else s!"{folder}/{name}"

/-- The paths in the folders of the job at which a file may be, the best one first: in the output folder and in the input
folder. -/
def ownPaths (project : Project) (name : String) : List String :=
  let written := if name.startsWith "/" then none else inside? project.output name
  (written.toList ++ (project.names name).filterMap (inside? project.input ·)).eraseDups

/-- What the files of the job are called, apart from their extensions. -/
def job (project : Project) : String := (FilePath.mk project.root).fileStem.getD project.root

/-- Writes a list of all places in the project where the job has looked for files, in lower case and one to a line, as
`JOB.sought`. There, `//` stands for any folders between two names, and `*` for whatever comes before an ending. The job would do the
same again if nothing changed there. -/
def writeSought (project : Project) (files : FileAccess) : IO Unit := do
  let some knowledge := project.knowledge? | return
  let place? (name : String) : Option String := do
    let parts ← (name.splitOn "//").mapM normalize
    return ("//".intercalate (parts.map ("/".intercalate ·))).toLower
  let { places, endings, .. } ← knowledge.dealings.get
  let sought := places.fold (init := Std.HashSet.ofList (endings.map (s!"//*{·}"))) fun sought name _ =>
    sought.insertMany ((project.names name).filterMap place?)
  files.write s!"{project.job}.sought" ("\n".intercalate (sought.toArray.qsort (· < ·)).toList).toUTF8

/-- Whether a list from `writeSought` has a path. -/
def isSought (places : Std.HashSet String) (path : String) : Bool :=
  let names := path.toLower.splitOn "/"
  let place (before after : Nat) : String := s!"{"/".intercalate (names.take before)}//{"/".intercalate (names.drop after)}"
  let isOfKind := (FilePath.extension path.toLower).any fun ending => places.contains s!"//*.{ending}"
  places.contains path.toLower || isOfKind ||
    (List.range names.length).any fun after => (List.range (after + 1)).any fun before => places.contains (place before after)

/-- Whether a path leads into one of the two folders of the project. -/
private def isOwn (project : Project) (path : String) : Bool :=
  [project.output, project.input].any fun folder => path.startsWith s!"{folder}/"

/-- Whether a file of the project is from people, and not from a program. -/
private def isByAuthor (project : Project) (path : String) : Bool :=
  project.output == project.input || !path.startsWith s!"{project.output}/"

/-! ## Folders -/

/-- The folders in a folder of the project, at any depth and the outer ones first. What starts with a dot belongs to other
programs. -/
private partial def foldersIn (project : Project) (folder : String) : IO (List String) := do
  let path := if folder.isEmpty then project.input else s!"{project.input}/{folder}"
  let entries := (← (FilePath.mk path).readDir.toBaseIO).toOption.getD #[]
  let folders ← (entries.filter (!·.fileName.startsWith ".")).filterM (·.path.isDir)
  let names := (folders.map (·.fileName)).qsort (· < ·)
  names.toList.flatMapM fun name => do
    let folder := if folder.isEmpty then name else s!"{folder}/{name}"
    return folder :: (← project.foldersIn folder)

/-- The project with each folder to search by its own name. -/
private def withFolders (project : Project) : IO Project := do
  let search ← project.search.flatMapM fun folder => do
    let some folder := folder.dropSuffix? "//" | return [folder]
    return folder.copy :: (← project.foldersIn folder.copy)
  return { project with search := (search.filter (!·.isEmpty)).eraseDups }

/-- What is in a folder. -/
private structure Listing where
  names : Array String
  byKey : Std.HashMap String (List String)

/-- What is in each folder that a job has looked in. It looks for hundreds of files, and most of them are in the TeX trees. -/
private abbrev Listings := IO.Ref (Std.HashMap String Listing)

namespace Listings

/-- Names have the same key if they differ only in the case of letters, or in whether a letter and its mark are one character. -/
private def keyOf (name : String) : String :=
  (Biber.Unicode.nfc name).toLower

private def add (names : Std.HashMap String (List String)) (key name : String) : Std.HashMap String (List String) :=
  names.alter key fun same => some (name :: (same.getD []).filter (· != name))

/-- The path of a file, in its folder and its name there. -/
private def split (path : String) : String × String :=
  let path := FilePath.mk path
  ((path.parent.getD ".").toString, path.fileName.getD "")

private def namesIn (folder : String) : IO (Array String) := do
  let entries := (← (FilePath.mk folder).readDir.toBaseIO).toOption.getD #[]
  return (entries.map (·.fileName)).qsort (· < ·)

private def listingOf (names : Array String) : Listing :=
  { names, byKey := names.foldl (fun byKey name => add byKey (keyOf name) name) {} }

/-- The files with the same key as the one at a path in its folder. `dealings` says what the job has written there. -/
private def alike (listings : Listings) (dealings : Dealings) (path : String) : IO (List String) := do
  let (folder, name) := split path
  let key := keyOf name
  let { byKey, .. } ← match (← listings.get)[folder]? with
    | some listing => pure listing
    | none => do
      let listing := listingOf (← namesIn folder)
      listings.modify (·.insert folder listing)
      pure listing
  let names := (byKey.getD key [] ++ dealings.names.getD s!"{folder}/{key}" []).eraseDups
  return (names.mergeSort (· ≤ ·)).map fun other => s!"{folder}/{other}"

/-- Looks into all folders again, and returns whether they have the same names as before. -/
private def renew (listings : Listings) : IO Bool := do
  let mut isSame := true
  for (folder, listing) in ← listings.get do
    let names ← namesIn folder
    if names != listing.names then
      isSame := false
      listings.modify (·.insert folder (listingOf names))
  return isSame

end Listings

/-! ## Files -/

private def isFile (dealings : Dealings) (path : String) : IO Bool := do
  if let some file? := dealings.written[path]? then return file?.isSome
  return (← (FilePath.mk path).metadata.toBaseIO) matches .ok { type := .file, .. }

/-- The files with a name, the best one first: those of the job, and then those in the TeX trees. If the job has none, one with
a similar name will do, for documents that were written on a Mac or on Windows. -/
private def find (project : Project) (listings : Listings) (dealings : Dealings) (name : String) : IO (List String) := do
  let paths := project.ownPaths name
  let alike ← paths.flatMapM (listings.alike dealings)
  let own ← (paths.filter alike.contains).filterM (isFile dealings)
  let own ← if own.isEmpty then alike.filterM (isFile dealings) else pure own
  -- The lists of the trees name folders, too.
  return own ++ (← (project.trees.find name).toList.filterM (isFile dealings))

/-- Where a job has found a file, given what `find` has said. -/
private def placeOf (project : Project) (dealings : Dealings) (name : String) (found : List String) (isCertain : Bool) : Location :=
  match found with
  | path :: _ => if dealings.written.contains path then .own else .at path
  | [] => if (project.ownPaths name).any (dealings.written.contains ·) then .own else .missing isCertain

/-- Reads the file at a path, if there is one. -/
def readFile? (path : String) : IO (Option ByteArray) := do
  return (← (IO.FS.readBinFile path).toBaseIO).toOption

/-- The files in the input folder whose names have one of these endings, by their paths in it. What starts with a dot belongs to
other programs. -/
private def ownFiles (project : Project) (endings : List String) : IO (Array String) := do
  let isHidden (path : FilePath) : Bool := (path.fileName.getD "").startsWith "."
  let paths ← FilePath.walkDir project.input fun folder =>
    return !isHidden folder && (← folder.readDir.toBaseIO) matches .ok _
  let paths := paths.filter fun path => !isHidden path && endings.any (path.toString.toLower.endsWith ·)
  return (paths.filterMap fun path => (path.toString.dropPrefix? s!"{project.input}/").map (·.copy)).qsort (· < ·)

/-- What a process needs to find files. -/
private structure Finder where
  /-- It has each folder to search by its own name, and `search` is what stands for them. -/
  project : IO.Ref Project
  search : List String
  knowledge : Knowledge
  listings : Listings
  /-- Asks for a file that is missing, and returns whether it is in a TeX tree now, or `none` if the job ends before anyone can tell. -/
  ask? : Option (String → IO (Option Bool))
  /-- Reads the lists of the TeX trees again. -/
  load : IO Trees
  /-- The names that somebody has been asked for. -/
  asked : IO.Ref (Std.HashSet String)

namespace Finder

/-- Whether a file with this name could be in a TeX tree. Some kinds of files belong to a single document, and virtual fonts
come along with their metrics. -/
private def canBeInTree (name : String) : Bool :=
  let name := name.dropSuffix ".tex"
  ![".aux", ".bbl", ".commands", ".ind", ".lof", ".lot", ".mst", ".nav", ".out", ".snm", ".toc", ".vf"].any
    (name.endsWith ·)

/-- Where each name leads now, without regard to what the job has written. -/
private def lookAgain (finder : Finder) : IO Unit := do
  let { project, knowledge, listings, .. } := finder
  let project ← project.get
  for (name, place) in ← knowledge.places.get do
    let now := project.placeOf {} name (← project.find listings {} name) true
    knowledge.moved.modify fun moved => if now != place || moved.contains name then moved.insert name now else moved

/-- Asks for a file, until there is an answer. If the file comes, the lists of the trees have to be read again. -/
private def obtain (finder : Finder) (name : String) : IO (Option Bool) := do
  let some isInstalled ← finder.ask?.bindM (· name) | return none
  finder.asked.modify (·.insert name)
  if isInstalled then
    let trees ← finder.load
    finder.project.modify ({ · with trees })
    finder.lookAgain
  return some isInstalled

/-- Finds a file, and notes where. -/
private def find (finder : Finder) (name : String) : IO (List String) := do
  let { knowledge, listings, .. } := finder
  let search (name : String) : IO (List String) := do
    (← finder.project.get).find listings (← knowledge.dealings.get) name
  let note (found : List String) (isCertain : Bool) : IO (List String) := do
    knowledge.notePlace name ((← finder.project.get).placeOf (← knowledge.dealings.get) name found isCertain)
    return found
  let found ← search name
  if !found.isEmpty || finder.ask?.isNone || !canBeInTree name || (← finder.asked.get).contains name then return ← note found true
  -- TeX looks for `article.cls.tex` before `article.cls`. TeX Live never has both.
  if let some other := name.dropSuffix? ".tex" then
    unless (← search other.copy).isEmpty do return ← note [] true
  if ← knowledge.isQuick.get then return ← note [] false
  match ← finder.obtain name with
  | some true => note (← search name) true
  | some false => note [] true
  | none => note [] false

/-- Reads the file at a path that `find` has found. -/
private def read (finder : Finder) (path : String) : IO (Option ByteArray) := do
  let { knowledge, .. } := finder
  if !knowledge.stays then return ← readFile? path
  match (← knowledge.dealings.get).written[path]? with
  | some file? =>
    knowledge.noteOther
    return file?
  | none =>
    let project ← finder.project.get
    if project.isOwn path then knowledge.read path (project.isByAuthor path)
    else
      knowledge.noteOther
      readFile? path

/-- What `about` says about the file that a name leads to. In a process that stays, `mine` says it if the job has written that. -/
private def tell {α : Type} [ToString α] (finder : Finder) (name question : String) (mine : ByteArray → IO α)
    (about : IO.FS.Metadata → α) : IO (Option α) := do
  let { project, knowledge, .. } := finder
  let some path := (← finder.find name).head? | return none
  if knowledge.stays then
    if let some file? := (← knowledge.dealings.get).written[path]? then return ← file?.mapM mine
  let find : IO α := return about (← (FilePath.mk path).metadata)
  some <$> if (← project.get).isOwn path then knowledge.answer s!"{question} of {path}" toString find else find

/-- Reads the files that `find` finds, and writes to the output folder only. -/
private def access (finder : Finder) : IO FileAccess := do
  let { knowledge, listings, .. } := finder
  let project ← finder.project.get
  let written (name : String) : IO String := do
    let some path := inside? project.output name | throw (.userError s!"{name} is not in the output folder")
    return path
  let noteWritten (path : String) (file? : Option ByteArray) : IO Unit := do
    let (folder, name) := Listings.split path
    knowledge.dealings.modify fun dealings => { dealings with
      written := dealings.written.insert path (if knowledge.stays then file? else file?.map fun _ => .empty)
      names := Listings.add dealings.names s!"{folder}/{Listings.keyOf name}" name }
  let describe (names : Array String) : String := "\n".intercalate names.toList
  return {
    read := fun name => do (← finder.find name).findSomeM? finder.read
    readAll := fun name => do (← finder.find name).toArray.filterMapM finder.read
    write := fun name bytes => do
      let path ← written name
      unless knowledge.stays do
        if let some folder := (FilePath.mk path).parent then IO.FS.createDirAll folder
        IO.FS.writeBinFile path bytes
      noteWritten path (some bytes)
    modified := fun name => finder.tell name "The date" (fun _ => return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val) (·.modified.sec)
    size := fun name => finder.tell name "The size" (fun bytes => return bytes.size) (·.byteSize.toNat)
    path := fun name => do
      let some path := (← finder.find name).head? | return name
      let { input, output, .. } := project
      let isWritten := output != input && path.startsWith s!"{output}/"
      if let some own := path.dropPrefix? s!"{input}/" then unless isWritten do return own.copy
      if path.startsWith "/" then return path
      return s!"{← IO.currentDir}/{path}"
    pathInTexLive := fun name => do
      let some path := (← finder.find name).head? | return pathInFolder name
      let some own := [project.output, project.input].findSome? fun folder => path.dropPrefix? s!"{folder}/" | return path
      -- A file that was searched for is called by its path, and any other as the document calls it.
      let isUsual := (project.usualNames name).any fun name => (normalize name).any fun parts =>
        Listings.keyOf ("/".intercalate parts) == Listings.keyOf own.copy
      return pathInFolder (if isUsual then nameOnDisk name path else own.copy)
    ownFiles := fun endings => do
      knowledge.noteEndings endings
      knowledge.answer s!"The files of the project that end in {endings}" describe (project.ownFiles endings)
    treeFiles := fun endings => return (← finder.project.get).trees.flatMap (·.filesEnding endings)
    remove := fun name => do
      let path ← written name
      if ← isFile (← knowledge.dealings.get) path then
        unless knowledge.stays do IO.FS.removeFile path
        noteWritten path none
    rename := fun source target => do
      let (source, target) := (← written source, ← written target)
      if !(← isFile (← knowledge.dealings.get) source) then return
      let file? ← if knowledge.stays then finder.read source else do
        if let some folder := (FilePath.mk target).parent then IO.FS.createDirAll folder
        IO.FS.rename source target
        pure (some .empty)
      noteWritten source none
      noteWritten target file?
    list := fun folder => do
      let some path := inside? project.output folder | return #[]
      let onDisk ← knowledge.answer s!"The files in {path}" describe (Listings.namesIn path)
      let dealings ← knowledge.dealings.get
      let own := dealings.written.keysArray.filterMap fun file => (file.dropPrefix? s!"{path}/").map (·.copy)
      let names := (onDisk ++ own.filter (!·.contains '/')).toList.eraseDups.toArray
      return (← names.filterM fun name => isFile dealings s!"{path}/{name}").qsort (· < ·)
    renew := do
      knowledge.lookAgain
      let hasSameNames ← listings.renew
      let project ← finder.project.get
      let now ← { project with search := finder.search }.withFolders
      finder.project.set now
      if !hasSameNames || now.search != project.search then finder.lookAgain }

end Finder

private def finder (project : Project) (ask? : Option (String → IO (Option Bool))) (load : IO Trees) : IO Finder := do
  return {
    project := ← IO.mkRef (← project.withFolders), search := project.search, listings := ← IO.mkRef {}
    knowledge := ← project.knowledge?.getDM (Knowledge.new false), ask?, load, asked := ← IO.mkRef {} }

def access (project : Project) : IO FileAccess := do (← project.finder none (return project.trees)).access

/-! ## Asking for files -/

/-- What starts a line on the standard error of a program that asks for a file. The name of the file is the rest. -/
def question : String := "missing: "

/-- The line on the standard input of the program that says that the file is in the TeX trees now. -/
def installed : String := "installed"

/-- What starts a line on the standard error of a program that tells how many pages are done. The number is the rest. -/
def progress : String := "page: "

/-- Asks whoever runs this program for a file, and waits for the answer. -/
def ask (name : String) : IO (Option Bool) := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"{question}{name}"
  stderr.flush
  return (← (← IO.getStdin).getLine) == s!"{installed}\n"

/-- Like `access`, but asks for every file that is missing, once. `load` reads the lists of the TeX trees again when they
have more files. -/
def accessAsking (project : Project) (load : IO Trees) (ask : String → IO (Option Bool) := ask) : IO FileAccess := do
  let ask (name : String) : IO (Option Bool) := do
    if name.any fun (c : Char) => c < ' ' then return some false
    ask name
  (← project.finder (some ask) load).access

end Project

end Tex
