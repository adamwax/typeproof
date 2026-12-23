import Biber.Unicode
import Git.Merge
import Git.Repository
import Store.Notes
import Store.TreeLog

/-!
What a push does to a project.

Others go on working while someone has a copy of the last commit. What they changed since is in no commit yet, and usually it
does not stand against a push: two people can change different files, and different places of one text. A push that changes
what others changed too has to wait until whoever makes it has pulled.
-/

namespace Git

open Collab
open Store (TreeEntry)

/-- A file that a push brings. What it holds is on the disk already. -/
structure Fresh where
  doc : DocId
  /-- What it holds here, which can differ from what the commit has in the ends of lines. -/
  blob : Id
  revision : Revision
  isProgram : Bool
deriving Inhabited

/-- What someone did to one file. The paths are those in the commits. -/
inductive Deed where
  /-- `old` is the text that the file had, if it had one. -/
  | delete (path : String) (old : Option String)
  | move (path target : String)
  | edit (path old new : String)
  | setProgram (path : String) (isProgram : Bool)
  /-- The file is no text, or was none. -/
  | replace (path : String) (old : Option String) (file : Fresh)
  | add (path : String) (file : Fresh)
deriving Inhabited

/-- Something that is to be done to the project. -/
structure Push where
  user : UserId
  /-- What the repository was when the push began. -/
  repository : Repository
  /-- In an order in which each can be done after those before it. -/
  deeds : Array Deed
  /-- Names what the push creates besides files. -/
  seed : String
  /-- The file to compile, if this is the first push. -/
  main : Option DocId := none
deriving Inhabited

/-- A file that people have in the project now. -/
inductive Current where
  /-- `changed` says who changed it since a revision, and when. -/
  | text (text : String) (revision : Revision) (changed : Option Owed)
  | upload

/-- What has to happen in the project for a push. -/
structure Plan where
  tree : FileTree
  /-- Every file and folder, by its path. -/
  places : Std.HashMap String DocId
  /-- The files of the last commit, by their paths there. -/
  docs : Std.HashMap String DocId
  covered : Std.HashMap DocId Covered
  /-- Folders that a file has left. -/
  left : List DocId := []
  changes : Array TreeChange := #[]
  /-- Edits of the texts as they are now. -/
  edits : Array (DocId × Op) := #[]
  /-- What the edited texts are then, each with what the commit has instead. -/
  texts : Array (String × Id) := #[]
  /-- What stands against the push. -/
  problems : Array String := #[]

/-- Why something is refused, in a few words and in some sentences. -/
structure Refusal where
  reason : String
  sentences : List String
deriving Inhabited

/-- Refuses something with some sentences. The first is the reason too, because that stands in the last line that Git prints, and many
programs show no other one. -/
def Refusal.because (sentences : List String) : Refusal where
  reason := ((sentences.headD "refused").dropSuffix ".").copy
  sentences

/-- Refuses a push into the project in a folder, because the disk is full or broken, and logs what is wrong. -/
def Refusal.unsaved (folder : System.FilePath) (error : IO.Error) : IO Refusal := do
  Store.note s!"a push into {folder} could not be saved: {error}"
  return .because ["The server could not save this push, so nothing of it is in the project."]

/-- What came of a push. -/
structure Pushed where
  /-- How many changes of the tree need no commit any more. -/
  changes : Nat
  covered : Std.HashMap DocId Covered
  texts : Array (String × Id)
  owed : Option Owed
deriving Inhabited

def Owed.join (one other : Option Owed) : Option Owed :=
  match one, other with
  | some one, some other =>
    some { authors := one.authors ++ other.authors.filter (!one.authors.contains ·), time := max one.time other.time }
  | some one, none => some one
  | none, other => other

namespace Push

/-- Names as they are written here. -/
def spelled (path : String) : String := Biber.Unicode.nfc path

variable {m : Type → Type} [Monad m]

/-- The project at the beginning of a push. -/
private structure Scene (m : Type → Type) where
  push : Push
  /-- The tree that the last commit covers, and how it has changed since. -/
  before : FileTree
  entries : Array TreeEntry
  /-- Reads a file of the project. The revision is the last one that its commit covers. -/
  read : DocId → Revision → m Current

private abbrev Planning (m : Type → Type) := ReaderT (Scene m) (StateT Plan m)

private def refuse (problem : String) : Planning m Unit :=
  modify fun plan => { plan with problems := plan.problems.push problem }

/-! ### Who is in the way -/

/-- Says who did something, at the beginning of a sentence. The program calls whoever pushes "you". -/
private def people (user : UserId) (others : List UserId) : String :=
  let names := others.filter (· != user) ++ if others.contains user then ["you"] else []
  match names.reverse with
  | [] => "Someone"
  | ["you"] => "You"
  | [name] => name
  | last :: rest => s!"{", ".intercalate rest.reverse} and {last}"

/-- Whoever made the change after which something was no longer so. -/
private def culprit (isSo : FileTree → Bool) : Planning m String := do
  let { push, before, entries, .. } ← read
  let mut tree := before
  for { change, made } in entries do
    let next := (tree.change change).getD tree
    if isSo tree && !isSo next then return people push.user (made.map (·.1)).toList
    tree := next
  return people push.user []

private def nodeAt? (tree : FileTree) (path : String) : Option (DocId × Node) :=
  tree.nodes.toList.find? fun (doc, _) => tree.path doc == some path

/-! ### Files of the last commit -/

/-- The file at `path` in the last commit, unless someone has moved or deleted it since. `deed` is what the push does to it. -/
private def find (path deed : String) : Planning m (Option (DocId × Covered)) := do
  let { docs, covered, tree, places, .. } ← get
  let some doc := docs[path]? | refuse s!"The project has lost track of {path}."; return none
  let some cover := covered[doc]? | refuse s!"The project has lost track of {path}."; return none
  let here := tree.path doc
  if here == some (spelled path) then return some (doc, cover)
  let who ← culprit fun tree => tree.path doc == some (spelled path)
  refuse <| match here with
    | none =>
      let did := if places.contains (spelled path) then "replaced" else "deleted"
      s!"{who} {did} {path}, and this push {deed} it."
    | some other => s!"{who} renamed {path} to {other}, and this push {deed} it."
  return none

/-- Whether a file still holds what the last commit has. If not, that stands against the push. -/
private def isUntouched (path deed : String) (doc : DocId) (covered : Covered) (old : Option String) : Planning m Bool := do
  match ← (← read).read doc covered.revision with
  | .upload => return true
  | .text text _ changed =>
    if some text == old then return true
    let authors := ((Owed.join covered.owed changed).map (·.authors)).getD []
    refuse s!"{people (← read).push.user authors} changed {path}, and this push {deed} it."
    return false

private def cover (doc : DocId) (covered : Covered) : Planning m Unit :=
  modify fun plan => { plan with covered := plan.covered.insert doc covered }

/-! ### Files and folders -/

/-- Makes the first of these lists of changes that is possible. -/
private def change (ways : List (List TreeChange)) : Planning m Bool := do
  let tree := (← get).tree
  let some (changes, tree) := ways.findSome? fun changes => (changes.foldlM FileTree.change tree).map (changes, ·)
    | return false
  modify fun plan => { plan with tree, changes := plan.changes ++ changes.toArray }
  return true

/-- Deletes a folder if nothing is in it, then the one that it was in, and so on. -/
private def clear (folder : DocId) : (fuel : Nat) → Planning m Unit
  | 0 => return
  | fuel + 1 => do
    let { tree, .. } ← get
    let some node := tree.nodes[folder]? | return
    unless (tree.children (some folder)).isEmpty do return
    if ← change [[.delete folder]] then
      modify fun plan => { plan with places := plan.places.filter fun _ doc => doc != folder }
      if let some above := node.parent then clear above fuel

private def deepest : Nat := 500

/-- The folder that `path` is in, and its own name. Folders that are missing are made. -/
private def makeWay (path : String) : Planning m (Option (Option DocId × String)) := do
  let parts := (spelled path).splitOn "/"
  let mut parent : Option DocId := none
  let mut above := ""
  for name in parts.dropLast do
    let here := above ++ name
    match (← get).places[here]? with
    | some folder =>
      if ((← get).tree.nodes[folder]?).any (·.kind == .file) then
        let who ← culprit fun tree => (nodeAt? tree here).all (·.2.kind != .file)
        refuse s!"{who} added a file called {here}, and this push needs a folder of that name for {path}."
        return none
      parent := some folder
    | none =>
      let folder := s!"{(← read).push.seed}-{(← get).changes.size}"
      unless ← change [[.create folder { parent, name, kind := .folder }]] do
        refuse s!"There can be no folder called {here}."
        return none
      modify fun plan => { plan with places := plan.places.insert here folder }
      parent := some folder
    above := here ++ "/"
  let path := spelled path
  -- A folder that has become empty gives way to a file.
  if let some doc := (← get).places[path]? then clear doc 1
  if ((← get).places[path]?).isSome then
    let who ← culprit fun tree => (nodeAt? tree path).isNone
    refuse s!"{who} added {path}, and this push adds it too."
    return none
  return some (parent, parts.getLastD "")

private def remove (doc : DocId) (path : String) : Planning m Unit := do
  let parent := ((← get).tree.nodes[doc]?).bind (·.parent)
  if ← change [[.delete doc]] then
    modify fun plan => { plan with
      places := plan.places.erase (spelled path), covered := plan.covered.erase doc, left := parent.toList ++ plan.left }

private def create (path : String) (file : Fresh) : Planning m Unit := do
  let some (parent, name) ← makeWay path | return
  let { doc, blob, revision, isProgram } := file
  if ← change [[.create doc { parent, name, kind := .file }]] then
    modify fun plan => { plan with places := plan.places.insert (spelled path) doc }
    cover doc { path := some path, blob, revision, isProgram }
  else refuse s!"There can be no file called {path}."

/-! ### All of it -/

private def carryOut (deed : Deed) : Planning m Unit := do
  match deed with
  | .delete path old =>
    let some (doc, covered) ← find path "deletes" | return
    if ← isUntouched path "deletes" doc covered old then remove doc path
  | .move path target =>
    -- What others write in it meanwhile goes along.
    let some (doc, covered) ← find path "renames" | return
    let some node := (← get).tree.nodes[doc]? | return
    let some (parent, name) ← makeWay target | return
    let ways :=
      if node.parent == parent then [[.rename doc name]]
      else if node.name == name then [[.move doc parent]]
      else [[.move doc parent, .rename doc name], [.rename doc doc, .move doc parent, .rename doc name]]
    unless ← change ways do refuse s!"There can be no file called {target}."; return
    modify fun plan => { plan with
      places := (plan.places.erase (spelled path)).insert (spelled target) doc
      docs := (plan.docs.erase path).insert target doc
      left := node.parent.toList ++ plan.left }
    cover doc { covered with path := some target }
  | .edit path old new =>
    let some (doc, covered) ← find path "changes" | return
    let .text now revision changed ← (← read).read doc covered.revision
      | refuse s!"The project has lost track of {path}."
    let others := Owed.join covered.owed changed
    match Merge.merge old new now with
    | .error line =>
      let who := people (← read).push.user ((others.map (·.authors)).getD [])
      refuse s!"{who} changed {path} near line {line}, and this push changes that place too."
    | .ok op =>
      let some text := (op.apply (.ofString now)).map (·.toString) | refuse s!"The project has lost track of {path}."
      let isEdited := !op.isNothing
      modify fun plan => { plan with
        edits := if isEdited then plan.edits.push (doc, op) else plan.edits, texts := plan.texts.push (text, covered.blob) }
      cover doc { covered with
        blob := idOf .blob text.toUTF8, revision := if isEdited then revision + 1 else revision
        owed := if text == new then none else some (others.getD { authors := [], time := 0 }) }
  | .setProgram path isProgram =>
    let { docs, covered, .. } ← get
    let some (doc, known) := docs[path]?.bind fun doc => covered[doc]?.map (doc, ·) | return
    cover doc { known with isProgram }
  | .replace path old file =>
    let some (doc, covered) ← find path "changes" | return
    if ← isUntouched path "changes" doc covered old then
      let { doc := other, blob, revision, isProgram } := file
      if ← change [[.replace doc other]] then
        modify fun plan => { plan with
          places := plan.places.insert (spelled path) other, covered := plan.covered.erase doc }
        cover other { path := some path, blob, revision, isProgram }
  | .add path file => create path file

private def carryOutAll : Planning m Unit := do
  let { push, .. } ← read
  if push.repository.head.isNone && !(← get).tree.files.isEmpty then
    refuse "This project has files already, and this push does not know them."
    return
  push.deeds.forM carryOut
  for folder in (← get).left do clear folder deepest

/--
Finds out what has to happen in a project for a push. `tree` is what it is now, `entries` are all changes that led there, and
`read` reads a file and says who has changed it after a revision.
-/
def plan (push : Push) (tree : FileTree) (entries : Array TreeEntry) (read : DocId → Revision → m Current) : m Plan := do
  let { files, changes, .. } := push.repository
  let before := (entries.extract 0 changes).foldl (init := (∅ : FileTree)) fun tree { change, .. } => (tree.change change).getD tree
  let start : Plan := {
    tree, covered := files
    places := .ofList (tree.nodes.toList.filterMap fun (doc, _) => (tree.path doc).map (·, doc))
    docs := .ofList (files.toList.filterMap fun (doc, covered) => covered.path.map (·, doc)) }
  let ((), plan) ← (carryOutAll.run { push, before, entries := entries.extract changes, read }).run start
  return plan

/-- What whoever pushes hears if something stands against that. -/
def refusal (push : Push) (problems : Array String) : Refusal where
  reason := "fetch first"
  sentences := problems.toList ++ [
    if push.repository.head.isSome then "Run `git pull`, and then push again."
    else s!"Push into an empty project, or run `git pull --allow-unrelated-histories origin {push.repository.branch}` first."]

/-- What the repository has to know once a plan is carried out. `entries` are all changes of the tree before that. -/
def outcome (push : Push) (plan : Plan) (entries : Array TreeEntry) : Pushed :=
  let { changes, owed, .. } := push.repository
  if plan.changes.isEmpty then { changes, covered := plan.covered, texts := plan.texts, owed }
  else
    -- The commit has none of what others did to the files and folders before the push.
    let others := (entries.extract changes).foldl (init := owed) fun owed { made, .. } =>
      Owed.join owed (made.map fun (user, time) => { authors := [user], time })
    { changes := entries.size + plan.changes.size, owed := others, texts := plan.texts
      covered := plan.covered.filter fun doc _ => plan.tree.nodes.contains doc }

end Push

end Git
