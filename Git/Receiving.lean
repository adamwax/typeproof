import Git.Push
import Git.Shelf
import Git.Wire
import Store.ProjectZip

/-! Taking what someone pushes. -/

namespace Git

open Collab
open Store (ProjectFolder ProjectZip.largestFile ProjectZip.largestProject ProjectZip.mainOf ProjectZip.mostFiles randomHex)
open System (FilePath)

/-! ## Requests -/

/-- What a push wants to do to a branch or to something else that has a name. -/
structure Command where
  old : Id
  new : Id
  name : String
deriving Repr, Inhabited

structure PushRequest where
  commands : List Command := []
  /-- What the client can do. -/
  abilities : List String := []
  /-- Where the pack begins. -/
  pack : Nat := 0
deriving Repr, Inhabited

/-- Reads a request. One without commands comes from a client that only tries whether it is let in. -/
def PushRequest.parse? (body : ByteArray) : Option PushRequest := do
  let (lines, pack) ← Wire.readList? body 0
  let mut request : PushRequest := { pack }
  for line in lines do
    -- What the client itself does not have of its history does not matter if it is here.
    unless line.startsWith "shallow " do
      let (command, abilities) := match line.splitOn "\x00" with
        | [command, abilities] => (command, abilities.splitOn " ")
        | _ => (line, [])
      let old :: new :: name := command.splitOn " " | none
      let command := { old := ← Id.ofHex? old, new := ← Id.ofHex? new, name := " ".intercalate name }
      request := { request with
        commands := request.commands ++ [command], abilities := request.abilities ++ abilities }
  return request

/-- Whether something can be the name of a branch. Everyone who clones the project gets to see it. -/
private def isBranch (name : String) : Bool :=
  !name.isEmpty && !name.contains ".." && !name.endsWith "/" && !name.startsWith "/" &&
    name.all fun c => ' ' < c && c.toNat != 127 && !"~^:?*[\\\uFFFD".contains c

/--
Finds the command that is about the branch of the project, and says why the others are refused. There is only one branch, and
the first push into an empty project gives it its name.
-/
def choose (repository : Repository) (commands : List Command) : Option (Command × String) × List (Command × String) :=
  let branchOf (command : Command) : Option String := (command.name.dropPrefix? "refs/heads/").map (·.copy)
  let branches := commands.filterMap fun command => (branchOf command).filter isBranch
  let branch := match repository.head, branches with
    | some _, _ => some repository.branch
    | none, [branch] => some branch
    | none, _ => ["main", "master"].find? branches.contains
  let isChosen (command : Command) : Bool := (branchOf command).isSome && branchOf command == branch
  let others := (commands.filter (!isChosen ·)).map fun command =>
    (command, match branchOf command, branch with
      | none, _ => "a project has one branch and nothing else"
      | some _, some branch => s!"a project has one branch, and here it is {branch}"
      | some _, none => "a project has one branch, so push only one")
  ((commands.find? isChosen).bind fun command => branch.map (command, ·), others)

/-- Tells the client what came of its push. Each name has the reason why it was refused, if it was. -/
def PushRequest.report (request : PushRequest) (results : List (String × Option String)) (sentences : List String) :
    ByteArray :=
  let lines := results.map fun (name, reason) => match reason with
    | none => s!"ok {name}"
    | some reason => s!"ng {name} {reason}"
  let report := ("unpack ok" :: lines).foldl (init := .empty) (· ++ Wire.textLine ·) ++ Wire.flush
  let report := if request.abilities.any (·.startsWith "report-status") then report else .empty
  if request.abilities.contains "side-band-64k" then
    let words := sentences.foldl (init := .empty) fun out sentence => out ++ Wire.banded .words s!"{sentence}\n".toUTF8
    words ++ Wire.banded .data report ++ Wire.flush
  else report

/-! ## What a push brings -/

/-- How large a push can be, in bytes. -/
def largestPush : Nat := 256 * 1024 * 1024

/-- Answers a push that is larger, by how it begins. Returns `none` if that is no push. -/
def refuseLarge (start : ByteArray) : Option ByteArray := do
  let request ← PushRequest.parse? start
  let { reason, sentences } := Refusal.because
    [s!"This push is larger than {Unpack.megabytes largestPush}.", "Push an older commit first, and then the rest."]
  return request.report (request.commands.map fun { name, .. } => (name, some reason)) sentences

private def limits : Limits where
  largest := largestObject
  whole := 2 * 1024 * 1024 * 1024

/-- What a file in a commit holds. -/
private structure Content where
  path : String
  file : File
  bytes : ByteArray
  /-- The text in it, if people can edit it here. -/
  text : Option String
deriving Inhabited

/-- A push that is ready to be carried out. -/
structure Prepared where
  push : Push
  /-- Files of the project that were written for it. Nobody knows of them yet. -/
  written : Array FilePath
  /-- What some new files hold here, each with what the commit has instead. -/
  texts : Array (String × Id)
  /-- Files in the pack that are in the project now. -/
  uploads : Std.HashMap Id DocId
  /-- Files whose lines end in another way in the project than in the commit. -/
  relined : Array String
  /-- Files whose names are written in another way there. -/
  respelled : Array String

private abbrev Receiving := ExceptT Refusal Shelving

private def refuse {α : Type} (sentences : List String) (reason : String := (Refusal.because sentences).reason) : Receiving α :=
  throw { reason, sentences }

/-- Whether a commit leads to one that was the last here until now. Those before that one do not. -/
private def descends (new head : Id) : Shelving Bool := do
  let mut seen : Std.HashSet Id := ∅
  let mut waiting := [new]
  repeat
    let id :: rest := waiting | break
    waiting := rest
    if id == head then return true
    unless seen.contains id || (← get).objects.contains id do
      seen := seen.insert id
      waiting := (← Shelf.linksOf id).parents ++ waiting
  return false

/-- A path that two files or folders of a commit would have here, because names are written in one way. -/
private def clash? (files : Files) : Option String := Id.run do
  let mut known : Std.HashMap String String := ∅
  for path in files.keysArray do
    let mut above := ""
    for name in path.splitOn "/" do
      above := if above.isEmpty then name else s!"{above}/{name}"
      let here := Push.spelled above
      if known[here]?.any (· != above) then return some here
      known := known.insert here above
  return none

/-- What to do with a repository that needs Git LFS. Without `--everything`, commits that another server has are left out. -/
def withoutLfs : String :=
  "`git lfs migrate export --everything --include=\"*\"` puts the files themselves into the commits."

/-- Git LFS keeps large files elsewhere, and puts such a text into the commits instead. -/
private def isPointer (content : ByteArray) : Bool :=
  let start := "version https://git-lfs.github.com/spec/".toUTF8
  content.size < 1024 && content.extract 0 start.size == start

private def contentOf (path : String) (file : File) : Shelving Content := do
  let bytes ← Shelf.read file.blob
  return { path, file, bytes, text := (ProjectFolder.textOf bytes).toOption }

/-! ### Files that were renamed -/

/-- How much of two texts is the same, out of a hundred. -/
private def likeness (one other : String) : Nat := Id.run do
  let mut lines : Std.HashMap String Nat := ∅
  for line in Merge.linesOf one do lines := lines.alter line fun count => some (count.getD 0 + 1)
  let mut shared := 0
  for line in Merge.linesOf other do
    let count := lines[line]?.getD 0
    if 0 < count then
      lines := lines.insert line (count - 1)
      shared := shared + line.length
  return 100 * shared / max 1 (max one.length other.length)

/-- How alike two texts have to be for one to count as the other with another name. Git does it like this too. -/
private def leastLikeness : Nat := 50

/-- The most pairs of texts to compare for this. -/
private def mostPairs : Nat := 2000

/-- Pairs files that are gone with new ones that hold the same, or almost the same. -/
private def pairsOf (gone added : Array Content) : Array (Content × Content) := Id.run do
  let nameOf (content : Content) : Option String := (content.path.splitOn "/").getLast?
  let mut pairs := #[]
  let mut gone := gone
  let mut added := added
  for isAlike in [fun one other => one.file.blob == other.file.blob && nameOf one == nameOf other,
      fun (one other : Content) => one.file.blob == other.file.blob] do
    let mut left := #[]
    for one in gone do
      match added.findIdx? (isAlike one) with
      | some index =>
        pairs := pairs.push (one, added[index]!)
        added := added.eraseIdx! index
      | none => left := left.push one
    gone := left
  let texts := gone.filter (·.text.isSome)
  let news := added.filter (·.text.isSome)
  if texts.size * news.size ≤ mostPairs then
    let found := texts.flatMap fun one => news.filterMap fun other =>
      let likeness := likeness (one.text.getD "") (other.text.getD "")
      if likeness < leastLikeness then none else some (likeness, one, other)
    let mut taken : Std.HashSet String := ∅
    for (_, one, other) in found.toList.mergeSort (fun one other => other.1 ≤ one.1) do
      unless taken.contains one.path || taken.contains other.path do
        taken := (taken.insert one.path).insert other.path
        pairs := pairs.push (one, other)
  return pairs

/-- Whether there was a file on the way to `path`, or a folder in its place. -/
private def isBlocked (files : Files) (path : String) : Bool :=
  let parts := path.splitOn "/"
  (List.range parts.length).any (fun count => files.contains ("/".intercalate (parts.take count))) ||
    files.keysArray.any (·.startsWith s!"{path}/")

/-! ### Getting ready -/

/-- Writes what some new files hold, and waits until that is on the disk. If it fails, nothing of them is left. -/
private def writeFiles (folder : ProjectFolder) (origin : Origin) (files : Array (DocId × ByteArray)) : IO (Array FilePath) := do
  let written ← IO.mkRef #[]
  try
    for (doc, bytes) in files do
      if let some path ← folder.write doc origin bytes then written.modify (·.push path)
    unless (← written.get).isEmpty do Store.Disk.syncAll ((← written.get) ++ folder.folders)
    written.get
  catch error =>
    for path in ← written.get do Store.Disk.remove path
    throw error

/--
Checks the pack in `body` and works out what the push of `new` does to the files. New files are written to the disk, where
nobody knows of them until the push is carried out.
-/
def prepare (repository : Repository) (body : ByteArray) (start : Nat) (command : Command) (user : UserId) (time : Time) :
    ExceptT Refusal Shelving Prepared := do
  let shelf ← get
  let { old, new, .. } := command
  if new == .zero then refuse ["The branch of a project cannot be deleted."]
  unless old == repository.head.getD .zero do
    refuse ["The project has a new commit. Run `git pull`, and then push again."] "fetch first"
  let known (id : Id) : ExceptT String IO (Kind × ByteArray × Nat) := do
    let some (kind, depth) := shelf.find? id | throw "What arrived is damaged."
    return (kind, ← (Shelf.read id).run' shelf, depth)
  let arrivals ← match ← (unpack body start limits shelf.objects.size shelf.kindOf? known).run with
    | .ok arrivals => pure arrivals
    | .error problem => refuse [problem]
  modify ({ · with pack := body, arrivals := .ofList (arrivals.toList.map fun arrival => (arrival.id, arrival)) })
  unless (← get).kindOf? new == some .commit do refuse ["A branch has to be a commit."]
  if let some head := repository.head then
    unless ← descends new head do
      refuse ["This push would drop commits that others may have. Run `git pull`, and then push again."] "non-fast-forward"
  let filesOf (commit : Id) : Receiving Files := do
    match ← Shelf.filesOf commit ProjectZip.mostFiles with
    | .ok files => return files
    | .error problem => refuse [problem]
  let before ← repository.head.elim (pure ∅) filesOf
  let after ← filesOf new
  for path in after.keysArray do
    unless before.contains path do
      let spelled := Push.spelled path
      if let some problem := pathProblem? spelled <|> (spelled.splitOn "/").findSome? nameProblem? then
        refuse [s!"There is a file called {path.quote}. {problem}"]
  if let some path := clash? after then
    refuse [s!"There are two files or folders called {path}, and only the way in which that is written tells them apart."]
  -- What differs, and what is in it.
  let docs : Std.HashMap String DocId :=
    .ofList (repository.files.toList.filterMap fun (doc, covered) => covered.path.map (·, doc))
  let changed := after.toArray.filter fun (path, file) => before[path]? != some file
  let sizes := changed.map fun (_, { blob, .. }) => (arrivals.find? (·.id == blob)).elim 0 (·.size)
  if ProjectZip.largestProject * 1024 * 1024 < sizes.sum then
    refuse [s!"The files are larger than {ProjectZip.largestProject} MB together."]
  let news ← changed.mapM fun (path, file) => contentOf path file
  if let some content := news.find? (isPointer ·.bytes) then
    refuse [s!"{content.path} is kept with Git LFS, which this server does not have.", withoutLfs]
  let olds ← (before.toArray.filter fun (path, file) => after[path]? != some file).mapM fun (path, file) => contentOf path file
  let gone := olds.filter (!after.contains ·.path)
  let added := news.filter (!before.contains ·.path)
  let pairs := (pairsOf gone added).filter fun (_, other) => !isBlocked before other.path
  let deletes := (gone.filter fun one => !pairs.any (·.1.path == one.path)).map fun { path, text, .. } => Deed.delete path text
  let moves := pairs.map fun (one, other) => Deed.move one.path other.path
  let { folder, .. } := shelf
  let mut files := #[]
  let mut texts := #[]
  let mut uploads := ∅
  let mut deeds := deletes ++ moves
  let mut adds := #[]
  let mut created := #[]
  for { path, file := { blob, isProgram }, bytes, text } in news do
    let old := (pairs.find? (·.2.path == path)).map (·.1) |>.orElse fun _ => olds.find? (·.path == path)
    if let some old := old then
      if old.file.isProgram != isProgram then deeds := deeds.push (.setProgram path isProgram)
      if old.file.blob == blob then continue
      if let (some one, some other) := (old.text, text) then
        unless ← docs[old.path]?.elim (pure false) fun doc => (folder.upload doc).pathExists do
          deeds := deeds.push (.edit path one other)
          continue
    let doc ← randomHex 16
    files := files.push (doc, bytes)
    let file : Fresh := match text with
      | some text => { doc, blob := idOf .blob text.toUTF8, revision := if text.isEmpty then 0 else 1, isProgram }
      | none => { doc, blob, revision := 0, isProgram }
    match text with
      | some text => if file.blob != blob then texts := texts.push (text, blob)
      | none => uploads := uploads.insert blob doc
    created := created.push (path, doc)
    match old with
      | some old => deeds := deeds.push (.replace path old.text file)
      | none => adds := adds.push (.add path file)
  -- New files are written now, because the project has to wait while the push is carried out.
  let written ← match ← (writeFiles folder { author := user, session := "", time } files).toBaseIO with
    | .ok written => pure written
    | .error error => throw (← Refusal.unsaved folder.path error)
  let main? : Unit → Option DocId := fun _ =>
    let settings? := Latex.Latexmkrc.names.findSome? fun name => (news.find? (·.path == name)).bind (·.text)
    ProjectZip.mainOf created (news.foldl (init := {}) fun sources { path, bytes, .. } => sources.add path bytes) settings?
  return {
    written, texts, uploads
    relined := (news.filter fun { bytes, text, .. } => text.any (·.utf8ByteSize != bytes.size)).map (·.path)
    respelled := (news.filter fun { path, .. } => Push.spelled path != path).map (Push.spelled ·.path)
    push := {
      user, repository, seed := ← randomHex 16, deeds := deeds ++ adds
      main := if repository.head.isNone then main? () else none } }

/-! ## Keeping it -/

/-- Keeps what leads to a commit out of the pack. A file that the project has as an upload stays where it is. -/
private def adopt (head : Id) (uploads : Std.HashMap Id DocId) : Shelving Unit := do
  let mut found := #[]
  let mut seen : Std.HashSet Id := ∅
  let mut waiting := [head]
  repeat
    let id :: rest := waiting | break
    waiting := rest
    let shelf ← get
    if seen.contains id || shelf.objects.contains id then continue
    let some arrival := shelf.arrivals[id]? | throw <| .userError s!"the object {id} is missing"
    seen := seen.insert id
    found := found.push arrival
    match arrival.kind with
    | .commit =>
      let { tree, parents, .. } ← Shelf.linksOf id
      waiting := tree :: parents ++ waiting
    | .tree =>
      let items := (readTree? (← Shelf.read id)).getD #[]
      waiting := (items.toList.filterMap fun { mode, id, .. } => if mode == .repository then none else some id) ++ waiting
    | .blob | .tag => pure ()
  for arrival in found do Shelf.adopt arrival uploads[arrival.id]? seen.contains

/-- Keeps what a push has brought, as far as that does not depend on what others do in the project. -/
def Prepared.shelve (prepared : Prepared) (head : Id) : Shelving Unit := do
  adopt head prepared.uploads
  for (text, like) in prepared.texts do discard <| Shelf.put .blob text.toUTF8 like

/-- What is to be kept of a push that is on the shelf, together with what comes of it in the project. -/
def complete (repository : Repository) (pushed : Pushed) (head : Id) (branch : String) : Shelving Addition := do
  for (text, like) in pushed.texts do discard <| Shelf.put .blob text.toUTF8 like
  let shelf ← get
  let covered := pushed.covered.toList.filterMap fun (doc, covered) =>
    if repository.files[doc]? == some covered then none else some (doc, some covered)
  let gone := repository.files.keys.filter (!pushed.covered.contains ·)
  return {
    branch, head, size := shelf.size, objects := shelf.new.toList
    changes := pushed.changes, files := covered ++ gone.map (·, none), owed := pushed.owed }

end Git
