import Git.Shelf
import Store.DocumentFile
import Store.TreeLog

/-!
Commits for what people did in a project.

Every version of a text that the history lists becomes a commit, and so does every change of the files and folders. They
come in the order in which they happened, whichever files they are about. Nothing here changes a commit that is there.
-/

namespace Git.History

open Collab
open Store (DocumentFile TreeEntry)

/-- Whom something is by if nobody knows, or if this program did it. No user's name has a capital letter. -/
def nobody : UserId := "Typeproof"

private def signature (user : UserId) (seconds : Nat) : Signature :=
  { name := user, email := s!"{user.toLower}@typeproof", time := seconds }

/-! ## What is different -/

/-- The most files that a message lists. -/
private def longestList : Nat := 100

/-- Says what is different, for the message of a commit. `was` and `is` are the paths of the files. -/
private def describe (before after : Files) (was is : Std.HashMap DocId String) (isRestored : Bool) : String :=
  let renamed := is.toArray.filterMap fun (doc, path) => do
    let old ← was[doc]?
    if old == path then none else some (old, path)
  let renamed := renamed.qsort fun (_, one) (_, other) => one < other
  let left := Std.HashSet.ofArray (renamed.map (·.1))
  let came := Std.HashSet.ofArray (renamed.map (·.2))
  let added := after.keysArray.filter fun path => !before.contains path && !came.contains path
  let gone := before.keysArray.filter fun path => !after.contains path && !left.contains path
  let edited := after.toArray.filterMap fun (path, file) =>
    if before[path]?.any (· != file) && !came.contains path then some path else none
  let lines := added.map (s!"Add {·}") ++ gone.map (s!"Delete {·}") ++
    renamed.map (fun (old, path) => s!"Rename {old} to {path}") ++ edited.map (s!"Edit {·}")
  match lines, edited with
  | #[_], #[path] => if isRestored then s!"Restore an earlier version of {path}" else s!"Edit {path}"
  | #[line], _ => line
  | _, _ =>
    let deed :=
      if added.size == lines.size then "Add"
      else if gone.size == lines.size then "Delete"
      else if renamed.size == lines.size then "Rename"
      else if edited.size == lines.size then "Edit" else "Change"
    let list := lines.extract 0 longestList
    let more := if lines.size ≤ longestList then #[] else #[s!"and {lines.size - longestList} more"]
    s!"{deed} {lines.size} files\n\n" ++ "\n".intercalate (list ++ more).toList

/-! ## The project as it was -/

/-- The project at one moment, and the last commit. -/
private structure Draft where
  tree : FileTree
  /-- What each file holds. One that is not here comes into a commit with its first version. -/
  contents : Std.HashMap DocId File
  /-- Whoever changed files or folders last, and when, if that is in no commit yet. -/
  changing : Option (UserId × Time) := none
  head : Option Id
  /-- When the last commit was made, in seconds. None is made before the one that it follows. -/
  time : Nat
  /-- The files of the last commit. -/
  files : Files
  paths : Std.HashMap DocId String
  /-- The folders that they are in. -/
  folders : Std.HashMap String Id

private abbrev Making := StateRefT Draft Shelving

private def Draft.now (draft : Draft) : Files × Std.HashMap DocId String :=
  draft.tree.files.foldl (init := (∅, ∅)) fun (files, paths) (doc, path) =>
    match draft.contents[doc]? with
    | some file =>
      if (path.splitOn "/").any isOwnFolder then (files, paths)
      else (files.insert path file, paths.insert doc path)
    | none => (files, paths)

/-- Makes a commit with these files, unless the last one has them. -/
private def commit (authors : List UserId) (time : Time) (files : Files) (paths : Std.HashMap DocId String)
    (isRestored : Bool := false) (note : Option String := none) : Making Unit := do
  let draft ← get
  unless files.toList == draft.files.toList do
    let (top, folders) ← Shelf.putFolders files draft.folders
    let author := authors.headD nobody
    let made := max draft.time (time / 1000)
    let others := authors.tail.map fun user => s!"Co-authored-by: {user} <{(signature user 0).email}>"
    let message := [describe draft.files files draft.paths paths isRestored] ++ note.toList ++
      if others.isEmpty then [] else ["\n".intercalate others]
    let id ← Shelf.put .commit <| writeCommit {
      tree := top, parents := draft.head.toList
      author := signature author (time / 1000), committer := signature author made
      message := "\n\n".intercalate message }
    modify ({ · with head := some id, time := made, files, folders })
  modify ({ · with paths })

/-- Makes a commit for changes of files and folders that are in none yet. -/
private def settle : Making Unit := do
  let draft ← get
  if let some (user, time) := draft.changing then
    let (files, paths) := draft.now
    commit [user] time files paths
    modify ({ · with changing := none })

/-! ## What happened -/

private inductive Deed where
  /-- A file holds something else from then on. -/
  | write (doc : DocId) (blob : Id) (isRestored : Bool)
  | change (change : TreeChange)

private structure Event where
  authors : List UserId
  time : Time
  deed : Deed

/-- Whoever changes files or folders again within this time does that in the same commit. -/
private def pause : Time := 60000

private def follow (event : Event) : Making Unit := do
  let { authors, time, deed } := event
  match deed with
  | .change change =>
    let author := authors.headD nobody
    unless (← get).changing.any fun (user, last) => user == author && time ≤ last + pause do settle
    let some tree := (← get).tree.change change | throw <| .userError "a change of the files does not apply"
    modify ({ · with tree, changing := some (author, time) })
  | .write doc blob isRestored =>
    let write (draft : Draft) : Draft :=
      let isProgram := draft.contents[doc]?.any (·.isProgram)
      { draft with contents := draft.contents.insert doc { blob, isProgram } }
    let some path := (← get).tree.path doc | modify write
    settle
    modify write
    let { files, paths, contents, .. } ← get
    if (path.splitOn "/").any isOwnFolder then return
    let some file := contents[doc]? | return
    commit authors time (files.insert path file) (paths.insert doc path) isRestored

/-- The versions of a text since a revision, and its last revision. -/
private def versionsOf (doc : DocId) (covered : Option Covered) : Shelving (Array Event × Revision) := do
  let path := (← get).folder.document doc
  let start := (covered.map (·.revision)).getD 0
  let blob := covered.map (·.blob)
  let base ← match blob with
    | some blob => pure (String.fromUTF8Lossy (← Shelf.read blob))
    | none => pure ""
  let entries? ← DocumentFile.readSince path start
  if entries?.any (·.isEmpty) then return (#[], start)
  match entries?.bind fun entries => Document.load { text := .ofString base } entries start with
  | some document => events document document.versions blob
  | none =>
    -- The log is not the one that it was. What stands in it now is all that matters.
    let some document := (← DocumentFile.readSince path 0).bind (Document.load default ·)
      | throw <| .userError s!"{path} holds an edit that does not apply"
    events document (document.versions.reverse.take 1) blob
where
  events (document : Document) (versions : List Version) (blob : Option Id) : Shelving (Array Event × Revision) := do
    let mut like := blob
    let mut events := #[]
    let mut last := 0
    for { revision, authors, time } in versions do
      let some text := document.textAt revision | continue
      let content := text.toString.toUTF8
      -- What someone uploads belongs to no session either, but only a restore brings back a text that has been there.
      let isWhole := document.log[revision - document.start - 1]?.any (·.isWhole)
      let isRestored := isWhole && 1 < revision && (← get).objects.contains (idOf .blob content)
      let blob ← Shelf.put .blob content like
      like := some blob
      -- A clock that was set back changes no order.
      last := max last time
      events := events.push { authors, time := last, deed := .write doc blob isRestored }
    return (events, document.revision)

/-! ## All of it -/

/-- What the changes of the tree led to by some time. -/
private def replay (changes : Array TreeEntry) : IO FileTree := do
  let some tree := changes.foldlM (fun tree entry => tree.change entry.change) (∅ : FileTree)
    | throw <| .userError "a change of the files does not apply"
  return tree

/-- Every commit with files is within this limit, which only a damaged repository could reach. -/
private def manyFiles : Nat := 2 ^ 20

private def adapted : String :=
  "Typeproof writes the ends of lines in one way, and puts letters and their marks together in names."

/--
Makes commits for everything that happened since the last one. `changes` are all changes of the tree that there have ever
been. Returns what is to be kept, or `none` if nothing is new.
-/
def catchUp (repository : Repository) (changes : Array TreeEntry) (now : Time) : Shelving (Option Addition) := do
  -- Nobody knows who made the first changes in an old project, or when. Its files have always had the names of today.
  let isFirst := repository.head.isNone && repository.changes == 0
  let first := if isFirst then (changes.findIdx? (·.made.isSome)).getD changes.size else min repository.changes changes.size
  let tree ← replay (changes.extract 0 first)
  let mut last := 0
  let mut events : Array Event := #[]
  let mut created := #[]
  for { change, made } in changes.extract first do
    let (user, time) := made.getD (nobody, last)
    last := max last time
    events := events.push { authors := [user], time := last, deed := .change change }
    match change with
    | .create doc { kind := .file, .. } | .replace _ doc => created := created.push doc
    | _ => pure ()
  -- What each file holds, and what happened to it.
  let mut contents : Std.HashMap DocId File := ∅
  let mut revisions : Std.HashMap DocId Revision := ∅
  let mut writes : Array Event := #[]
  for doc in (tree.files.map (·.1)).toArray ++ created do
    let covered := repository.files[doc]?
    if let some { blob, isProgram, .. } := covered then contents := contents.insert doc { blob, isProgram }
    let upload := (← get).folder.upload doc
    if ← upload.pathExists then
      if covered.isNone then
        let blob ← Shelf.putUpload doc
        if isFirst && tree.nodes.contains doc then
          let time := (← upload.metadata).modified.sec.toNat * 1000
          writes := writes.push { authors := [nobody], time, deed := .write doc blob false }
        else contents := contents.insert doc { blob }
    else
      let (versions, revision) ← versionsOf doc covered
      revisions := revisions.insert doc revision
      writes := writes ++ versions
      if covered.isNone && versions.isEmpty then
        contents := contents.insert doc { blob := ← Shelf.put .blob .empty }
  let inOrder := (writes ++ events).toList.mergeSort fun one other => one.time ≤ other.time
  let (files, time) ← match repository.head with
    | none => pure (∅, 0)
    | some head =>
      match ← Shelf.filesOf head manyFiles with
      | .ok files => pure (files, (← Shelf.linksOf head).time)
      | .error problem => throw <| .userError problem
  let (_, folders) ← Shelf.putFolders files ∅
  let paths := repository.files.filterMap fun _ covered => covered.path
  let work : Making Unit := do
    let owed := repository.files.toArray.filterMap fun (doc, covered) => return (doc, ← covered.path, covered, ← covered.owed)
    for (doc, path, { blob, isProgram, .. }, { authors, time }) in owed.qsort fun one other => one.2.2.2.time < other.2.2.2.time do
      let { files, paths, .. } ← get
      commit authors time (files.insert path { blob, isProgram }) (paths.insert doc path)
    if let some { authors, time } := repository.owed then
      let (files, paths) := (← get).now
      commit authors time files paths
    if repository.head.isSome then
      let (files, paths) := (← get).now
      commit [nobody] (1000 * (← get).time) files paths (note := adapted)
    for event in inOrder do follow event
    settle
    let (files, paths) := (← get).now
    let time := (← get).time
    commit [nobody] (if time == 0 then now else 1000 * time) files paths
  let ((), draft) ← work.run { tree, contents, head := repository.head, time, files, paths, folders }
  let some head := draft.head | return none
  let covered := draft.tree.files.filterMap fun (doc, _) => do
    let { blob, isProgram } ← draft.contents[doc]?
    let covered : Covered := { path := draft.paths[doc]?, blob, isProgram, revision := revisions[doc]?.getD 0 }
    if repository.files[doc]? == some covered then none else some (doc, some covered)
  let gone := repository.files.keys.filter (!draft.tree.nodes.contains ·) |>.map (·, none)
  if repository.head == some head && repository.changes == changes.size && covered.isEmpty && gone.isEmpty then return none
  let shelf ← get
  return some {
    branch := repository.branch, head, size := shelf.size, objects := shelf.new.toList
    changes := changes.size, files := covered ++ gone, owed := none }

end Git.History
