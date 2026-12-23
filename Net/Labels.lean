import Net.Compiler

/-!
Documents that refer to others of their project, as the packages `xr` and `zref-xr` let them do. A paper and its supplement often
refer to each other. LaTeX reads the labels of another document from its auxiliary file, so the server compiles that one as well, in
a folder of its own.
-/

namespace Net.Compiler

open System (FilePath)

/-- How many others are compiled for a document. Most refer to one. -/
private def mostOthers : Nat := 20

/-- How often a document gets new labels in one compile. Two documents that refer to each other can move each other's labels. -/
private def mostRounds : Nat := 3

/-- The auxiliary files of a document, each with its path in the project and a copy of it as it is now. -/
private abbrev Labels := Array (String × FilePath)

/-- What is known of the last compile of another document. -/
private structure Memo where
  /-- What the files were like that LaTeX has looked for. -/
  state : UInt64
  sought : Option (Std.HashSet String)

namespace Memo

private def stateOf (sources : Array Source) (sought : Option (Std.HashSet String)) : UInt64 :=
  (sources.filter (isRead sought ·.path)).foldl (init := 0) fun state { path, content, .. } => mixHash state (hash (path, content))

private def read? (file : FilePath) : IO (Option Memo) := do
  unless ← file.pathExists do return none
  let state :: sought := (← IO.FS.lines file).toList | return none
  return state.toNat?.map fun state => { state := state.toUInt64, sought := if sought.isEmpty then none else some (.ofList sought) }

private def write (memo : Memo) (file : FilePath) : IO Unit :=
  Store.Disk.write file ("\n".intercalate (toString memo.state :: memo.sought.elim [] (·.toList))).toUTF8

end Memo

/-- How a look at the others has ended. -/
private inductive Standing where
  /-- The labels of all are up to date. -/
  | done
  /-- There was no time for one of them. -/
  | late (root : String)
  /-- Nobody wants to know any more. -/
  | stopped

/-- The documents that another one asks for labels. -/
private structure Asked where
  /-- The files that they start in. -/
  roots : Array String := #[]
  /-- Where the auxiliary files of each are looked for, as seen from the folder of its root file: beside that, and maybe in a folder
  such as `build`, where some people have LaTeX put them. -/
  places : Array String := #[""]

/-- A document that can refer to others, and the files of its project. -/
private structure Group where
  sources : Array Source
  root : String
  folder : FilePath

namespace Group

/-- The folder for everything about the others. -/
private def others (group : Group) : FilePath := group.folder / "others"

/-- The folder that a document is compiled in. A path can be too long for a name. -/
private def folderOf (group : Group) (root : String) : FilePath :=
  if root == group.root then group.folder else group.others / Store.toHex (Store.sha256 root.toUTF8)

private def memoOf (group : Group) (root : String) : FilePath := group.folderOf root / "memo"

/-- The path of a file that the document of a root file writes, if people have it in one of the `Asked.places`. -/
private def pathOf (root place name : String) : String :=
  ((FilePath.mk root).withFileName (if place.isEmpty then name else s!"{place}/{name}")).toString

/-- The name of a document's own auxiliary file. -/
private def auxiliaryOf (root : String) : String := s!"{(FilePath.mk root).fileStem.getD root}.aux"

/-- The labels that a document has left in its folder, in all places where others may look for them. -/
private def labelsOf (group : Group) (places : Array String) (root : String) : IO Labels := do
  let output := group.folderOf root / "output"
  unless ← output.pathExists do return #[]
  -- The last compile may have ended together with the server.
  Sandbox.cleanUp output
  let files ← (← output.walkDir).filterM fun file => return file.extension == some "aux" && !(← file.isDir)
  let copies := group.others / "labels"
  let labels ← files.flatMapM fun file => do
    let bytes ← IO.FS.readBinFile file
    let copy := copies / Store.toHex (Store.sha256 bytes)
    unless ← copy.pathExists do
      IO.FS.createDirAll copies
      Store.Disk.write (copies / "next") bytes
      IO.FS.rename (copies / "next") copy
    let name := (file.toString.drop (output.toString.length + 1)).copy
    return places.map (pathOf root · name, copy)
  return labels.qsort (·.1 < ·.1)

/-- The files of the project, with some labels among them. -/
private def sourcesWith (group : Group) (labels : Labels) : Array Source :=
  group.sources.filter (fun { path, .. } => !labels.any (·.1 == path)) ++
    labels.map fun (path, copy) => { path, content := .file copy, version := { name := "" } }

/-! ## Which others there are -/

private def textOf (source : Source) : IO String :=
  match source.content with
  | .text text => return text
  | .file path => String.fromUTF8Lossy <$> IO.FS.readBinFile path

/-- Whether a document starts in a file. Its class can also be in another file that it reads first. -/
private def startsDocument (text : String) : Bool :=
  (text.split '\n').any fun line =>
    (line.split '%').first?.any fun code => ["\\documentclass", "\\documentstyle", "\\begin{document}"].any (code.contains ·)

/-- The files that the document consists of, by its log. TeX writes the name of each when it opens it, as seen from the folder of
the root file or from the top. It does not do so if a document only looks whether there is a file. -/
private def partsIn (group : Group) (log : String) : Std.HashSet String :=
  let paths := Std.HashSet.ofArray (group.sources.map (·.path))
  let folder := (FilePath.mk group.root).parent.elim "" (s!"{·}/")
  (log.splitOn "(./").tail.foldl (init := ∅) fun parts opened =>
    let name := s!"{(opened.splitOn ".tex").headD ""}.tex"
    let path? := [folder ++ name, name].findSome? fun name => do
      let path := "/".intercalate (← Tex.Project.normalize name)
      if paths.contains path then some path else none
    path?.elim parts parts.insert

/-- Where it is written down which others the document has asked for the last time. -/
private def note (group : Group) : FilePath := group.others / "asked"

private def remember (group : Group) (asked : Asked) : IO Unit := do
  IO.FS.createDirAll group.others
  Store.Disk.write group.note ("\n".intercalate ((asked.places.map (s!"in {·}")) ++ asked.roots).toList).toUTF8

private def known (group : Group) : IO Asked := do
  unless ← group.note.pathExists do return {}
  let (places, roots) := (← IO.FS.lines group.note).partition (·.startsWith "in ")
  return { places := places.map (·.drop 3 |>.copy), roots := roots.filter fun root => group.sources.any (·.path == root) }

/-- The nearest file around each place of an auxiliary file that LaTeX has looked for, if there is none with its name in that place,
and how the place is seen from there. Both are in lower case, as in `sought`. -/
private def around (group : Group) (sought : Std.HashSet String) : Std.HashMap String String :=
  let paths := Std.HashSet.ofArray (group.sources.map (·.path.toLower))
  sought.fold (init := ∅) fun found place =>
    let folders := (place.splitOn "/").dropLast
    if !place.endsWith ".aux" || folders.contains "" || paths.contains s!"{place.dropSuffix ".aux"}.tex" then found
    else
      let name := s!"{(FilePath.mk place).fileStem.getD ""}.tex"
      let nearest? := (List.range folders.length).reverse.findSome? fun depth =>
        let path := "/".intercalate (folders.take depth ++ [name])
        if paths.contains path then some (path, "/".intercalate (folders.drop depth)) else none
      nearest?.elim found fun (path, place) => found.insert path place

/-- Those that the document asks for labels. `result` is what came of its last compile. -/
private def asked (group : Group) (result : Result) : IO Asked := do
  let { sources, root, folder } := group
  let some sought := result.sought | group.known
  let around := group.around sought
  let candidates := sources.filterMap fun source => do
    guard (source.path != root && source.path.endsWith ".tex")
    let place? := if Tex.Project.isSought sought (pathOf source.path "" (auxiliaryOf source.path)) then some "" else none
    return (source, ← place? <|> around[source.path.toLower]?)
  let some own := sources.find? (·.path == root) | return {}
  if candidates.isEmpty then return {}
  let log := unbroken result.log
  -- A document has the labels of its parts itself. But if it is a part, it reads the start of the whole one.
  let parts := if (← textOf own).contains "]{subfiles}" then ∅ else group.partsIn log
  let found ← candidates.filterM fun (source, place) => do
    let labels := pathOf source.path place (auxiliaryOf source.path)
    -- What the document has written under that name comes first, except for a name that leads out of its folder.
    let beside := (FilePath.mk root).parent.bind fun folder => labels.dropPrefix? s!"{folder}/"
    let isHidden ← (labels :: (beside.map (·.copy)).toList).anyM fun (name : String) => (folder / "output" / name).pathExists
    if parts.contains source.path || isHidden && !log.contains s!"../{labels}" then return false
    return startsDocument (← textOf source)
  return { roots := found.map (·.1.path), places := (#[""] ++ found.map (·.2)).toList.eraseDups.toArray }

/-! ## Compiling them -/

/-- Compiles those documents again for which something has changed. Each gets the labels of all the others. Returns all labels that
the first one can get. -/
private def renew (group : Group) (asked : Asked) (compile : String → Array Source → ExceptT Standing IO Result) :
    IO (Labels × Standing) := do
  let { roots, places } := asked
  let own ← group.labelsOf places group.root
  let mut all ← roots.mapM (group.labelsOf places)
  for root in roots, index in [0:roots.size] do
    let sources := group.sourcesWith (own ++ (all.set! index #[]).flatten)
    let memo := group.memoOf root
    if (← Memo.read? memo).any fun { state, sought } => Memo.stateOf sources sought == state then continue
    Store.Disk.remove memo
    match ← compile root sources with
    | .error standing => return (all.flatten, standing)
    | .ok { sought, lacks, .. } =>
      all := all.set! index (← group.labelsOf places root)
      unless lacks do Memo.write { state := Memo.stateOf sources sought, sought } memo
  return (all.flatten, .done)

/-- Removes what is left of others that the document does not refer to any more, and the copies of all labels. -/
private def clear (group : Group) (asked : Asked := {}) : IO Unit := do
  unless ← group.others.pathExists do return
  Sandbox.cleanUp group.others
  let kept := if asked.roots.isEmpty then #[] else (asked.roots.map group.folderOf).push group.note
  for entry in ← group.others.readDir do
    unless kept.contains entry.path do
      if ← entry.path.isDir then IO.FS.removeDirAll entry.path else IO.FS.removeFile entry.path

end Group

/--
Compiles `root`, the path of one of `sources`. `folder` belongs to this root alone and is kept, so the next compile can
start from the auxiliary files of this one, unless it `startsOver`. `keep` takes the PDF of each pass, and where everything in
it was read, as `Pdf.Sources` with the paths of the files. It returns where that PDF is from then on. `see` gets the pages that
still had to change with others in the last PDF when a pass began. `utcOffset` is how many minutes the clock of whoever asks for
this is ahead of UTC, if that is known. Once there is no `need` for it, it ends soon, and nothing comes of it.

If the document refers to others of the project, those are compiled after it, and then it is compiled again with their labels. While
someone changes the text, the labels from before will do.

This blocks, so it belongs on a thread of its own.
-/
def compile (compiler : Compiler) (folder : FilePath) (sources : Array Source) (root : String)
    (keep : FilePath → Option ByteArray → IO FilePath) (tell : News → BaseIO Unit := fun _ => return)
    (see : Engine.Page → BaseIO Unit := fun _ => return) (utcOffset : Option Int := none)
    (need : BaseIO Need := return .everything) (startsOver : Bool := false) : IO Result := do
  -- Some projects are older than the longest length of names, and no disk can hold a file with a longer one.
  let sources := sources.filter fun { path, .. } => (path.splitOn "/").all (·.utf8ByteSize ≤ Collab.longestName)
  let group : Group := { sources, root, folder }
  if startsOver then group.clear
  let time ← IO.mkRef 0
  let compileOwn (labels : Labels) (startsOver : Bool) : IO Result := do
    let result ← compiler.compileAlone folder (group.sourcesWith labels) root keep tell see utcOffset need startsOver
    time.modify (· + result.time)
    return result
  -- One after the other starts until they have had as much time as the document itself can have. Each may finish.
  let left ← IO.mkRef (compiler.limits.seconds * 1000)
  let compileOther (other : String) (sources : Array Source) : ExceptT Standing IO Result := do
    if (← need) != .everything then throw .stopped
    if (← left.get) == 0 then throw (.late other)
    let discard (made : FilePath) (_ : Option ByteArray) : IO FilePath := do
      IO.FS.removeFile made
      return made
    let tell : News → BaseIO Unit := fun
      | .pages .. => return
      | .progress progress => tell (.progress { progress with making := some .labels })
      | news => tell news
    let need : BaseIO Need := return if (← need) == .everything then .everything else .nothing
    let alone := { compiler with engines := none }
    let result ← alone.compileAlone (group.folderOf other) sources other discard tell (fun _ => return) utcOffset need
    time.modify (· + result.time)
    left.modify (· - result.time)
    if (← need) == .nothing then throw .stopped
    return result
  let mut others ← group.known
  let mut labels := (← others.roots.mapM (group.labelsOf others.places)).flatten
  let mut result ← compileOwn labels startsOver
  let mut warnings := #[]
  let mut standing := .done
  for _ in [0:mostRounds] do
    unless result.pdf.isSome do break
    let asked ← group.asked result
    others := { asked with roots := asked.roots.extract 0 mostOthers }
    unless others.roots.isEmpty do group.remember others
    warnings := if asked.roots.size ≤ mostOthers then #[] else
      #[s!"This document refers to {asked.roots.size} others. This server compiles only {mostOthers} of them for it."]
    let (now, ended) ← group.renew others compileOther
    standing := ended
    if standing matches .stopped || now.all labels.contains then break
    labels := now
    result ← compileOwn labels false
  if let .late other := standing then
    warnings := warnings.push <|
      s!"There was no time left for {other}, so what refers to it may be wrong. The next compile goes on with it."
  else if standing matches .done then
    for other in others.roots do
      let paths := others.places.map (Group.pathOf other · (Group.auxiliaryOf other))
      unless labels.any (paths.contains ·.1) || sources.any (paths.contains ·.path) do
        warnings := warnings.push s!"{other} has no labels for this document, because it does not compile. Make it the main file to see why."
  group.clear others
  let memos ← others.roots.filterMapM fun other => Memo.read? (group.memoOf other)
  return { result with
    log := String.join (warnings.toList.map (s!"leantex Warning: {·}\n\n")) ++ result.log
    soughtByOthers := memos.foldl (init := some ∅) fun sought memo => return (← sought).insertMany (← memo.sought)
    isSettled := result.isSettled && !(standing matches .stopped), time := ← time.get }

end Net.Compiler
