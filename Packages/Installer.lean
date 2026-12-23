import Packages.Index
import Std.Async.System
import Std.Time
import Store.Notes

/-!
# Installing packages while a document is compiled

The TeX Live on someone's computer often has few packages. An `Installer` gets the others from CTAN into a TeX tree of
its own when a program misses a file, so that documents find the same as in all of TeX Live.

What a document asks for is only looked up. All that is downloaded has its name and its hash from TeX Live's database.
-/

namespace Packages

open System (FilePath)

/-- What came of the search for a file that a program misses. -/
inductive Answer where
  /-- The file is in the tree now. -/
  | installed
  /-- No package of TeX Live has it. -/
  | unknown
  /-- It could not be found out whether TeX Live has it, or its package could not be installed. -/
  | failed (reason : String)
deriving Repr, BEq, Inhabited

/-- The files that programs have asked for in vain, each with the last answer. -/
abbrev Missed := Array (String × Answer)

def Missed.note (missed : Missed) (name : String) (answer : Answer) : Missed :=
  let others := missed.filter (·.1 != name)
  if answer == .installed then others else others.push (name, answer)

/-- Whether nothing takes the place of a file when it is missing. TeX also looks for many files that need not exist. -/
def isEssential (name : String) : Bool :=
  ["sty", "cls", "bst", "ist", "tfm", "otf", "ttf", "ttc"].any ((name : FilePath).extension == some ·)

/-- Where the packages of the current TeX Live are. CTAN sends us on to a mirror. -/
def ctan : String := "https://mirror.ctan.org/systems/texlive/tlnet"

/-- The TeX Live that this version of Typeproof was tried with. A computer that has none gets this one, even if there is a later one
by then. -/
def usualRelease : Nat := 2026

/-- Where the packages of an earlier TeX Live are, as they were when the next one came out. Later versions may need a later
LaTeX. -/
private def archivesOf (release : Nat) : List String :=
  ["https://ftp.math.utah.edu/pub/tex/historic", "https://ftp.tu-chemnitz.de/pub/tug/historic", "https://texlive.info/historic",
    "https://mirrors.tuna.tsinghua.edu.cn/tex-historic-archive", "https://mirror.nju.edu.cn/tex-historic"].map
      (s!"{·}/systems/texlive/{release}/tlnet-final")

structure Installer where
  private mk ::
  /-- The TeX tree that packages go to. What the installer needs for itself is in its folder `tlpkg`. -/
  tree : FilePath
  /-- The URL that packages come from. -/
  repository : String
  /-- The year of the TeX Live that this computer has, if it has one. -/
  release : Option Nat
  /-- The packages there are, once someone has asked for a file. -/
  private index : IO.Ref (Option Index)
  /-- When the list of packages could not be had, or someone waited for the network in vain, in milliseconds, and what went wrong. -/
  private failure : IO.Ref (Nat × String)
  /-- What is on its way for someone now. Whoever needs something else has to wait for it as well. -/
  private current : IO.Ref (Option String)
  /-- How many packages it has installed so far. -/
  count : IO.Ref Nat
  /-- What gets the same answer again, without another try. -/
  private missed : Option (IO.Ref Missed)

namespace Installer

def openAt (tree : FilePath) (repository : String) (release : Option Nat) : IO Installer := do
  IO.FS.createDirAll (tree / "tlpkg")
  let repository := (repository.dropEndWhile '/').copy
  return {
    tree, repository, release, missed := none
    index := ← IO.mkRef none, failure := ← IO.mkRef (0, ""), current := ← IO.mkRef none, count := ← IO.mkRef 0 }

/-- The same installer for one compile. It does not try again to get what is in `missed`, and adds to that what else it cannot get. -/
def remembering (installer : Installer) (missed : IO.Ref Missed) : Installer := { installer with missed }

/-- The name for the list of all packages where people read what is being installed. -/
def listName : String := "TeX Live's list of packages"

private def indexFile (installer : Installer) : FilePath := installer.tree / "tlpkg" / "index"

/-- The folder for what is being installed. It is on the same disk as the tree, so files can be moved from one to the
other at once. -/
private def workFolder (installer : Installer) : FilePath := installer.tree / "tlpkg" / "work"

private def removeWork (installer : Installer) : IO Unit := do
  if ← installer.workFolder.pathExists then IO.FS.removeDirAll installer.workFolder

/-- Starts with an empty work folder. There may be something left from a try that failed, or from a server that was stopped
in the middle of its work. -/
private def beginWork (installer : Installer) : IO Unit := do
  installer.removeWork
  IO.FS.createDir installer.workFolder

private def readable : IO.Process.StdioConfig := { stdin := .null, stdout := .piped, stderr := .piped }

/-- Starts a program of the system. -/
private def start (program : String) (arguments : Array String) (cwd : Option FilePath := none) : IO (IO.Process.Child readable) :=
  try IO.Process.spawn { readable with cmd := program, args := arguments, cwd } catch
    | .noFileOrDirectory .. => throw <| .userError s!"this server has no program `{program}`"
    | error => throw error

/-- Waits for a program and returns what it printed. -/
private def outputOf (child : IO.Process.Child readable) : IO String := do
  let stdout ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  unless (← child.wait) == 0 do
    throw <| .userError (((stderr.splitOn "\n").find? (!·.trimAscii.isEmpty)).getD "a program failed")
  IO.ofExcept stdout.get

/-- Runs a program of the system and returns what it printed. -/
private def run (program : String) (arguments : Array String) (cwd : Option FilePath := none) : IO String := do
  outputOf (← start program arguments cwd)

/-- What `curl` has to know for a download from some URL. It gives up on a connection that is dead, but not on a slow one, which can take a
quarter of an hour for a package of Chinese fonts. -/
private def curlOptions (url : String) : Array String :=
  -- Whoever chooses a repository without encryption may have it on their own network.
  let protocols := if url.startsWith "http:" then "=http,https" else "=https"
  #["--fail", "--silent", "--show-error", "--location", "--proto", protocols,
    "--connect-timeout", "10", "--speed-limit", "1000", "--speed-time", "10"]

private def startDownload (url : String) (file : FilePath) (isText := false) : IO (IO.Process.Child readable) :=
  start "curl" (curlOptions url ++ (if isText then #["--compressed"] else #[])
    ++ #["--output", file.toString, "--write-out", "%{url_effective}", url])

/-- Downloads a file. Returns the URL that it came from in the end. Text can come compressed. -/
def download (url : String) (file : FilePath) (isText := false) : IO String := do
  outputOf (← startDownload url file isText)

/-- Downloads a file from several URLs at once, until one of them has sent all of it. Returns the URL that it came from in the end. -/
private partial def downloadFirst (urls : List String) (file : FilePath) : IO String := do
  let downloads ← urls.mapIdxM fun i url => do
    let part := file.addExtension (toString i)
    return (← startDownload url part, part)
  let tasks ← downloads.mapM fun (child, part) => IO.asTask (prio := .dedicated) (return (← outputOf child, part))
  let rec first : List (Task (Except IO.Error (String × FilePath))) → IO String
    | [] => throw <| .userError "there is nowhere to download it from"
    | task :: others => do
      match ← IO.waitAny' (task :: others) with
      | (.ok (url, part), _) => IO.FS.rename part file; return url
      | (.error error, []) => throw error
      | (.error _, left) => first left
  try first tasks finally for (child, _) in downloads do child.kill

/-- The SHA-512 hashes of some files in hexadecimal digits. -/
private def hashesOf (files : Array FilePath) : IO (Array String) := do
  if files.isEmpty then return #[]
  let (program, arguments) := if System.Platform.isOSX then ("shasum", #["-a", "512"]) else ("sha512sum", #[])
  let lines := (← run program (arguments ++ files.map (·.toString))).splitOn "\n"
  -- A line starts with a backslash if the name of the file has one.
  return (lines.toArray.take files.size).map fun line => ((line.dropPrefix "\\").takeWhile (· != ' ')).copy

private def notListed {α : Type} (name : String) : IO α :=
  throw <| .userError s!"what came from the mirror is not the {name} that TeX Live lists"

private def checkHash (file : FilePath) (hash : String) : IO Unit := do
  unless (← hashesOf #[file]) == #[hash] do notListed (file.fileName.getD "")

/-- Unpacks an `.xz` file beside itself. -/
private def unpack (file : FilePath) : IO FilePath := do
  let unpacked := file.withExtension ""
  -- macOS has no `xz`.
  if System.Platform.isOSX then
    discard <| run "compression_tool" #["-decode", "-a", "lzma", "-i", file.toString, "-o", unpacked.toString]
  else
    discard <| run "xz" #["--decompress", file.toString]
  return unpacked

/-- Downloads the list of all packages from the repository that has it here first. -/
private def downloadIndex (installer : Installer) (repositories : List String) : IO Index := do
  installer.beginWork
  let name := "/tlpkg/texlive.tlpdb"
  let file := installer.workFolder / "texlive.tlpdb.xz"
  let url ← downloadFirst (repositories.map (s!"{·}{name}.xz")) file
  -- Mirrors differ by up to a day, so everything else has to come from the same one.
  let some source := url.dropSuffix? s!"{name}.xz" | throw <| .userError s!"{url} is no repository of TeX Live"
  let hashFile := installer.workFolder / "hash"
  discard <| download s!"{source}{name}.sha512" hashFile
  let database ← unpack file
  checkHash database ((← IO.FS.readFile hashFile).takeWhile (· != ' ')).copy
  return .ofDatabase (← IO.FS.readFile database) source.copy

/-- Gets the list of all packages and keeps it. -/
private def renewIndex (installer : Installer) : IO Index := do
  try
    -- CTAN chooses another mirror each time. Some are slow, and some are out of order.
    let repositories := List.replicate (if installer.repository == ctan then 3 else 1) installer.repository
    let mut index ← try installer.downloadIndex repositories catch _ => installer.downloadIndex repositories
    if let some release := installer.release then
      if release < index.release && installer.repository == ctan then index ← installer.downloadIndex (archivesOf release)
    let file := installer.workFolder / "index"
    IO.FS.writeFile file ("\n".intercalate index.lines.toList)
    IO.FS.rename file installer.indexFile
    installer.index.set (some index)
    return index
  catch error =>
    -- A document can miss many files. Without a program that unpacks the list, it would be downloaded for each of them.
    installer.failure.set (← IO.monoMsNow, toString error)
    throw error

/-- The list that was downloaded last, if it is for our TeX Live and for this version of our programs. -/
private def savedIndex? (installer : Installer) : IO (Option Index) := do
  if let some index ← installer.index.get then return index
  unless ← installer.indexFile.pathExists do return none
  let index : Index := { lines := ← IO.FS.lines installer.indexFile }
  if installer.release.any (· != index.release) || !index.isComplete then return none
  installer.index.set (some index)
  return index

/-- Whether the last list is so old that a file which is not in it could be new. -/
private def isOld (installer : Installer) : IO Bool := do
  let .ok { modified, .. } ← installer.indexFile.metadata.toBaseIO | return true
  return modified.sec + 30 * 24 * 60 * 60 < (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt

/-- The map of the fonts that every PostScript printer has. TeX Live turns it on without a package saying so. -/
private def printerFonts : String := "ps2pk35.map"

/-- Adds font maps to the one that programs read. -/
private def addMaps (installer : Installer) (maps : Array (String × FilePath)) : IO Unit := do
  if maps.isEmpty then return
  let folder := installer.tree / "fonts" / "map" / "pdftex" / "updmap"
  let file := folder / "pdftex.map"
  let mut content ← if ← file.pathExists then IO.FS.readBinFile file else pure .empty
  let titles := (String.fromUTF8Lossy content).splitOn "\n"
  for (name, map) in maps do
    let title := s!"% {name}"
    unless titles.contains title do
      content := content ++ s!"{title}\n".toUTF8 ++ (← IO.FS.readBinFile map) ++ "\n".toUTF8
  IO.FS.createDirAll folder
  let changed := installer.workFolder / "pdftex.map"
  IO.FS.writeBinFile changed content
  IO.FS.rename changed file

/-- The files in a folder and in those within it, each with its path from there. -/
def filesIn (folder : FilePath) : IO (Array (FilePath × String)) := do
  let files ← (← folder.walkDir).filterM fun path => return !(← path.isDir)
  return files.map fun file => (file, (file.toString.drop (folder.toString.length + 1)).copy)

/-- Moves the files of a package into the tree. -/
private def addFiles (installer : Installer) (package : Package) (folder : FilePath) : IO Unit := do
  let files := (← filesIn folder).filterMap fun (file, path) => (pathInTree? path).map (file, ·)
  -- If this is cut short, fonts without a map would stay so, because their files are not missed any more.
  addMaps installer <| files.filterMap fun (file, path) => do
    let name := (path.splitOn "/").getLastD ""
    guard ((printerFonts :: package.maps).contains name && path.startsWith "fonts/map/")
    return (name, file)
  for (file, path) in files do
    let target := installer.tree / path
    if let some parent := target.parent then IO.FS.createDirAll parent
    IO.FS.rename file target

/-- Unpacks the archive of a package into a new folder. Links are left out, because one could lead elsewhere. -/
private def unpackArchive (archive folder : FilePath) : IO Unit := do
  IO.FS.createDir folder
  discard <| run "tar" #["-xof", archive.toString, "-C", folder.toString]
  let is (kinds : List IO.FS.FileType) (path : FilePath) : IO Bool := return kinds.contains (← path.symlinkMetadata).type
  for path in ← folder.walkDir (is [.dir]) do
    unless ← is [.dir, .file] path do IO.FS.removeFile path

/-- Downloads a package, and unpacks it into a folder that this returns. -/
private def fetch (installer : Installer) (index : Index) (package : Package) : IO FilePath := do
  installer.beginWork
  let archive := installer.workFolder / package.archive
  discard <| download s!"{index.source}/archive/{package.archive}" archive
  checkHash archive package.hash
  let folder := installer.workFolder / "files"
  unpackArchive archive folder
  return folder

private def install (installer : Installer) (index : Index) (package : Package) : IO Unit := do
  installer.addFiles package (← installer.fetch index package)
  installer.count.modify (· + 1)
  Store.note s!"installed the package {package.name} of TeX Live {index.release} in {installer.tree}"

/-- Works on the tree while nobody else does, not even another server. -/
private def exclusively {α : Type} (installer : Installer) (work : IO α) : IO α := do
  -- Someone may have deleted the tree to start over.
  IO.FS.createDirAll (installer.tree / "tlpkg")
  let lock ← IO.FS.Handle.mk (installer.tree / "tlpkg" / "lock") .write
  lock.lock
  try work
  finally
    installer.removeWork
    lock.unlock

/-- Does something that needs the network for a compile that began at this time. `tell` hears when it is over. -/
private def online {α : Type} (installer : Installer) (began : Nat) (tell : Option String → BaseIO Unit) (work : IO α) :
    IO α := do
  let (failed, reason) ← installer.failure.get
  if began < failed then throw (.userError reason)
  let started ← IO.monoMsNow
  try work catch error =>
    let ended ← IO.monoMsNow
    -- Nobody should wait for a dead connection once for each file either.
    if started + 5000 < ended then installer.failure.set (ended, toString error)
    throw error
  finally tell none

/-- Finds the package with a file, and the path of the file. Gets the list of packages if there is none yet, or if it is
too old to say that there is no such file. -/
private def find? (installer : Installer) (name : String) (began : Nat) (tell : Option String → BaseIO Unit) :
    IO (Option (Index × Package × String)) := do
  let saved? ← installer.savedIndex?
  if let some index := saved? then
    if let some found := index.find? name then return (index, found)
    unless isEssential name && (← installer.isOld) do return none
  let renewed ← (installer.online began tell do tell listName; installer.renewIndex).toBaseIO
  match renewed, saved? with
  | .ok index, _ => return (index.find? name).map (index, ·)
  -- An old list is better than none.
  | .error _, some _ => return none
  | .error error, none => throw <| .userError s!"{listName} could not be downloaded, so this server cannot tell \
    whether a package has it: {error}"

/-- Installs a package for one of its files. If that fails, the mirror may have a later version by now, or be at fault
itself. So this tries once more with the latest list, which may also come from another mirror. -/
private def installFor (installer : Installer) (name : String) (index : Index) (package : Package) (path : String)
    (tell : Option String → BaseIO Unit) : IO Unit := do
  let install (index : Index) (package : Package) (path : String) : IO Unit := do
    tell package.name
    installer.install index package
    unless ← (installer.tree / path).pathExists do throw <| .userError s!"its archive has no file {path}"
  try install index package path
  catch _ =>
    tell listName
    let index ← installer.renewIndex
    let (package, path) := (index.find? name).getD (package, path)
    install index package path

/-- Finds the package with a file that a program misses and installs it. This can take a while. `tell` hears what is being
installed, and `none` when the program can go on. `began` is when the compile began, in milliseconds. -/
def provide (installer : Installer) (name : String) (began : Nat) (tell : Option String → BaseIO Unit) :
    BaseIO Answer := do
  if let some (_, answer) := (← installer.missed.elim (pure #[]) (·.get)).find? (·.1 == name) then return answer
  let tellAll (current : Option String) : BaseIO Unit := do
    installer.current.set current
    tell current
  let search : IO Answer := do
    -- Most files that TeX looks for do not exist anywhere. Nobody has to wait for others to hear that.
    if let some index ← installer.index.get then
      if (index.find? name).isNone && !(isEssential name && (← installer.isOld)) then return .unknown
    let awaited ← installer.current.get
    if awaited.isSome then tell awaited
    installer.exclusively do
      if awaited.isSome then tell none
      let some (index, package, path) ← installer.find? name began tellAll | return .unknown
      if ← (installer.tree / path).pathExists then return .installed
      try installer.online began tellAll (installer.installFor name index package path tellAll)
      catch error =>
        throw <| .userError s!"The package {package.name} of TeX Live has it, but could not be installed: {error}"
      return .installed
  let answer := match ← search.toBaseIO with
    | .ok answer => answer
    | .error error => .failed (toString error)
  installer.missed.forM (·.modify (·.note name answer))
  return answer

/-! ## Documentation -/

/-- Where the documentation of a package goes that an installer has downloaded into a tree. The folder is like a tree of its own, and TeX
does not look there. -/
def documentationIn (tree : FilePath) (package : String) : FilePath := tree / "tlpkg" / "doc" / package

/-- Downloads the documentation of a package, unless it is there. As for the package itself, the list may be too old, or the mirror at
fault. -/
def provideDocumentation (installer : Installer) (package : String) : IO Unit := installer.exclusively do
  let place := documentationIn installer.tree package
  if ← place.pathExists then return
  let get (index : Index) : IO Unit := do
    let some archive := index.documentation? package
      | throw <| .userError s!"TeX Live {index.release} has none for {package}"
    let folder ← installer.fetch index archive
    if let some parent := place.parent then IO.FS.createDirAll parent
    IO.FS.rename folder place
    Store.note s!"downloaded the documentation of {package} in TeX Live {index.release} to {place}"
  installer.online (← IO.monoMsNow) (fun _ => pure ()) do
    match ← installer.savedIndex? with
    | some index => try get index catch _ => get (← installer.renewIndex)
    | none => get (← installer.renewIndex)

/-! ## A computer without TeX Live -/

/-- What is happening while a computer gets its first packages. -/
inductive Step where
  /-- The list of all packages is on its way. -/
  | list
  /-- Of `size` bytes of packages, `done` are here. -/
  | packages (release size done : Nat)
  /-- Of `count` packages, `done` are unpacked. -/
  | unpacking (count done : Nat)

/-- The packages whose archives are not in a folder yet, or not as a whole. -/
private def missing (packages : List Package) (folder : FilePath) : IO (List Package) := do
  let (begun, others) ← packages.partitionM fun package => (folder / package.archive).pathExists
  let hashes ← hashesOf (begun.map (folder / ·.archive)).toArray
  return others ++ ((begun.zip hashes.toList).filter fun (package, hash) => package.hash != hash).map (·.1)

/-- How many connections share the downloads. Most archives are small, and some mirrors take a second to answer for each. -/
private def connections : Nat := 6

/-- Downloads the archives of some packages into a folder. If it `goesOn`, then after what is there of an archive already.
`tell` hears how many bytes the folder has meanwhile. -/
private def downloadArchives (source : String) (packages : List Package) (folder : FilePath) (goesOn : Bool)
    (tell : Nat → IO Unit) : IO Unit := do
  let options := curlOptions source ++ #["--fail-early", "--remote-name-all"]
  let options := if goesOn then options ++ #["--continue-at", "-"] else options
  let urls := packages.toArray.map fun package => s!"{source}/archive/{package.archive}"
  let works ← (List.range (min connections urls.size)).mapM fun first =>
    let share := (Array.range urls.size).filterMap fun i => if i % connections = first then urls[i]? else none
    IO.asTask (prio := .dedicated) (run "curl" (options ++ share) (cwd := folder))
  while !(← works.allM (IO.hasFinished ·)) do
    let sizes ← (← folder.readDir).mapM fun entry => return (← entry.path.metadata).byteSize.toNat
    tell sizes.sum
    IO.sleep 100
  for work in works do discard <| IO.ofExcept work.get

/-- Unpacks the archives of some packages, each into a folder of its own, as many at the same time as there are processors. `tell` hears
how many are unpacked meanwhile. -/
private def unpackArchives (packages : List Package) (archives folder : FilePath) (tell : Nat → IO Unit) : IO Unit := do
  let waiting ← IO.mkRef packages
  let done ← IO.mkRef 0
  let work : IO Unit := do
    repeat
      let some package ← waiting.modifyGet fun packages => (packages.head?, packages.tail) | break
      unpackArchive (archives / package.archive) (folder / package.name)
      done.modify (· + 1)
  let workers ← (← Std.Async.System.getCPUInfo).mapM fun _ => IO.asTask (prio := .dedicated) work
  while !(← workers.allM (IO.hasFinished ·)) do
    tell (← done.get)
    IO.sleep 100
  for worker in workers do IO.ofExcept worker.get
  tell (← done.get)

/--
Gets what a computer without TeX Live needs of it, into a folder with a tree for each release, as TeX Live's own installer
arranges them. Returns the tree.

The tree gets its place once it is complete. Until then, what has been downloaded is kept in the folder `unfinished`, so that
the next try goes on from there.
-/
def provideBasic (installer : Installer) (folder : FilePath) (tell : Step → IO Unit) : IO FilePath :=
  installer.exclusively do
    let unfinished := folder / "unfinished"
    let archives := unfinished / "archives"
    if let some release := installer.release then
      let place := folder / toString release
      if ← place.pathExists then
        if ← unfinished.pathExists then IO.FS.removeDirAll unfinished
        return place
    IO.FS.createDirAll archives
    let get (goesOn : Bool) : IO Index := do
      tell .list
      let index ← installer.renewIndex
      let packages ← missing (index.basic.map (·.1)) archives
      unless packages.isEmpty do
        let size := (index.basic.map (·.2)).sum
        downloadArchives index.source packages archives goesOn (tell <| .packages index.release size ·)
        if let package :: _ := ← missing packages archives then notListed package.archive
      return index
    -- As for a single package, the mirror may be at fault. It may also have another version by now of an archive that is there in part.
    let index ← try get (goesOn := true) catch _ => get (goesOn := false)
    let root := unfinished / "tree"
    if ← root.pathExists then IO.FS.removeDirAll root
    let tree := root / "texmf-dist"
    let new ← openAt tree installer.repository index.release
    let packages := index.basic.map (·.1)
    new.beginWork
    unpackArchives packages archives new.workFolder (tell <| .unpacking packages.length ·)
    for package in packages do new.addFiles package (new.workFolder / package.name)
    IO.FS.removeDirAll (tree / "tlpkg")
    IO.FS.writeBinFile (tree / "ls-R") (← Tex.Tree.listFiles tree.toString)
    IO.FS.writeFile (root / "release-texlive.txt") s!"TeX Live (https://tug.org/texlive) version {index.release}\n"
    -- Should the power fail, a tree in its place still has everything.
    discard <| run "sync" #[]
    let place := folder / toString index.release
    IO.FS.rename root place
    IO.FS.removeDirAll unfinished
    return place

end Installer

end Packages
