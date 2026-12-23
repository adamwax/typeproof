import Latex.MainFile
import Web.Controls
import Web.Effect
import Web.Listing
import Web.Reel

/-! The list of files. -/

namespace Web

open Collab

/-- A name that is being typed in the list. -/
structure Naming where
  /-- The file or folder that gets the name, or `none` when it is for a new one. -/
  doc : Option DocId := none
  parent : Option DocId := none
  kind : NodeKind := .file
  text : String := ""
  /-- Whether the name is final and only waits for the connection. -/
  isFinal : Bool := false
  /-- Whether the person has gone somewhere else than to the field. -/
  isLeft : Bool := false
deriving Repr, Inhabited

structure Files where
  listing : Listing := .of ∅
  /-- Where the arrow keys have gone in the list. -/
  focused : Option DocId := none
  reel : Reel := {}
  naming : Option Naming := none
  /-- The file or folder whose menu is open, and the point it opened at. -/
  menu : Option (DocId × Float × Float) := none
  /-- What to ask about before it is deleted. -/
  deleting : Option DocId := none
  /-- The files that were picked for a folder where their names are taken. -/
  clashing : Option (Option DocId × Array File) := none
  dragged : Option DocId := none
  /-- The folder that something is being dragged over. -/
  target : Option (Option DocId) := none
  /-- The file that someone chose as the main one. -/
  chosenRoot : Option DocId := none
  /-- What the files that were looked into say about which one is the main file. -/
  sources : List (DocId × Latex.Source) := []
  /-- The main file according to them. -/
  likely : Thunk (Option DocId) := .pure none
  /-- Names what this session makes, together with a count of how many it made. -/
  session : SessionId := ""
  made : Nat := 0
  /-- Counts the uploads. The file chooser is made anew after each, so that it takes the same file again. -/
  uploads : Nat := 0
deriving Inhabited

namespace Files

def tree (files : Files) : FileTree := files.listing.tree

def openFolders (files : Files) : List DocId := files.listing.openFolders

def leaves (files : Files) : Array Leaf := files.listing.leaves

/-- Finds out again which file is the main one, as soon as someone needs to know. -/
private def weigh (files : Files) : Files :=
  { files with likely := .mk fun _ => do
      let top := files.listing.atTop
      let sources := top.filterMap fun (doc, node) => (files.sources.lookup doc).map ({ · with path := node.name })
      let main ← Latex.Sources.main? { files := sources.toArray }
      (·.1) <$> top.find? (·.2.name == main) }

/-- Takes over another tree. A name, a menu and a question go if they are about something that is gone. -/
def withTree (files : Files) (tree : FileTree) : Files :=
  let isHere := tree.nodes.contains
  weigh { files with
    listing := .of tree files.openFolders
    naming := files.naming.filter fun { doc, parent, .. } => doc.all isHere && parent.all isHere
    menu := files.menu.filter (isHere ·.1)
    deleting := files.deleting.filter isHere }

/-- Where something called `name` is that goes into a folder. -/
def pathIn (files : Files) (folder : Option DocId) (name : String) : String :=
  (folder.bind files.tree.path).elim name (s!"{·}/{name}")

/-- The file at a path. -/
def at? (files : Files) (path : String) : Option DocId := (files.tree.files.find? (·.2 == path)).map (·.1)

/-- Takes note of what is in a file, or that nobody can read it. -/
def learn (files : Files) (doc : DocId) (text? : Option String) : Files :=
  weigh { files with sources := (doc, .of "" (text?.getD "")) :: files.sources.filter (·.1 != doc) }

/-- Takes in that a new file has the place of an old one. What was chosen as the main one still is. -/
def succeed (files : Files) (old new : DocId) : Files :=
  { files with chosenRoot := files.chosenRoot.map fun root => if root == old then new else root }

inductive Msg where
  | choose (doc : DocId)
  | toggle (folder : DocId)
  | press (doc : DocId) (key : Key)
  | openMenu (doc : DocId) (x y : Float)
  /-- Goes to another choice of the menu. -/
  | toChoice (index : Nat)
  | closeMenu
  | startNew (kind : NodeKind) (parent : Option DocId)
  | startRename (doc : DocId)
  | type (text : String)
  /-- `isLeft` tells that the person did so by going somewhere else. -/
  | finishNaming (isLeft : Bool)
  | stopNaming
  | askToDelete (doc : DocId)
  | askToReplace (parent : Option DocId) (files : Array File)
  | keep
  | delete
  | replace
  | makeRoot (doc : DocId)
  | upload (parent : Option DocId) (files : Array File)
  | drag (doc : DocId)
  | hover (folder : Option DocId)
  | leave
  | drop (folder : Option DocId) (files : Array File)
  | scroll (view : View)
deriving Repr, Inhabited

/-- The file that someone chose as the main one, unless it is gone. -/
def chosen (files : Files) : Option DocId :=
  files.chosenRoot.filter fun doc => (files.tree.nodes[doc]?).any (·.kind == .file)

/-- The file to compile: the chosen one, or else `main.tex`, or else the most likely one of those at the top, or else the first. -/
def root (files : Files) : Option DocId :=
  let top := files.listing.atTop
  files.chosen <|> (top.find? fun (_, node) => node.name == "main.tex").map (·.1) <|> files.likely.get <|> top.head?.map (·.1)

/-- The files that could each be the main one, if only their text can tell. -/
def rivals (files : Files) : List DocId :=
  let top := files.listing.atTop
  if files.chosen.isSome || top.any (·.2.name == "main.tex") || top.length < 2 then [] else top.map (·.1)

/-- Every file by its path. -/
def byPath (files : Files) : Std.HashMap String DocId :=
  files.listing.paths.get.foldl (fun all (doc, path) => all.insert path doc) ∅

/-- Whether TeX's log can mean the file at `path` by `name`. -/
def isAt (path name : String) : Bool := name == path || name ++ ".tex" == path

/-- The file that TeX's log names. -/
def atPath (files : Files) (name : String) : Option DocId :=
  (files.tree.files.find? fun (_, path) => isAt path name).map (·.1)

/-- Whether a document can mean one of the files by a name. LaTeX can also look for pictures in other folders than its own. -/
def hasPicture (files : Files) (name : String) : Bool :=
  (pathFrom? "" name).any fun name => files.tree.files.any fun (_, path) => path == name || path.endsWith s!"/{name}"

/-- Opens a folder, if one is given. -/
def opening (files : Files) (folder : Option DocId) : Files :=
  match folder with
  | some folder => { files with listing := files.listing.withOpen (files.openFolders.insert folder) }
  | none => files

def closing (files : Files) (folder : DocId) : Files :=
  { files with listing := files.listing.withOpen (files.openFolders.erase folder) }

/-- Opens every folder on the way to a file. -/
def unfold (files : Files) (doc : DocId) : Files :=
  let above := go ((files.tree.nodes[doc]?).bind (·.parent)) (files.tree.nodes.size + 1)
  { files with listing := files.listing.withOpen (above.foldl (fun all folder => all.insert folder) files.openFolders) }
where
  go (folder : Option DocId) : Nat → List DocId
    | 0 => []
    | fuel + 1 =>
      match folder with
      | none => []
      | some folder => folder :: go ((files.tree.nodes[folder]?).bind (·.parent)) fuel

/-- The folder at the start of a path, if there is one, and the name at its end. -/
def splitPath (path : String) : String × String :=
  let name := (path.splitOn "/").getLastD ""
  ((path.dropEnd (name.length + 1)).copy, name)

def leafName (doc : DocId) : String := s!"leaf {doc}"

/-- The largest file that the server takes. -/
def largestFile : Nat := 64 * 1024 * 1024

/-- The row to go to once `doc` and everything in it are gone: the next one, or else the one before. -/
def heir (files : Files) (doc : DocId) : Option DocId := do
  let leaves := files.leaves
  let index ← leaves.findIdx? (·.doc == doc)
  let depth := leaves[index]!.depth
  let next := (leaves.extract (index + 1)).find? (·.depth ≤ depth)
  let before := if index = 0 then none else leaves[index - 1]?
  (next <|> before).map (·.doc)

/-- What effects call the field for a name. -/
def fieldName : String := "file name"

/-- What effects call a choice of the menu. -/
def choiceName (index : Nat) : String := s!"choice {index}"

def send (change : TreeChange) : Act Files Unit := cause (.send (.changeTree change))

/-- Moves the focus to a row of the list. -/
def goTo (doc : DocId) : Act Files Unit := do
  modify ({ · with focused := some doc })
  cause (.focus (leafName doc))
  cause (.reveal (leafName doc))

def startNaming (naming : Naming) : Act Files Unit := do
  modify fun files => { files.opening naming.parent with naming := some naming, menu := none }
  cause (.focus fieldName)
  cause (.reveal fieldName)
  let base := (naming.text.splitOn ".").headD ""
  cause (.select fieldName 0 base.length)

/-- Reacts to the arrow keys in the list. -/
def press (doc : DocId) (key : Key) : Act Files Unit := do
  let files ← get
  let leaves := files.leaves
  let some index := leaves.findIdx? (·.doc == doc) | return
  let node := leaves[index]!.node
  let isOpen := files.openFolders.contains doc
  let go (leaf : Option Leaf) : Act Files Unit := do
    cause .preventDefault
    if let some leaf := leaf then goTo leaf.doc
  match key.key with
  | "ArrowDown" => go leaves[index + 1]?
  | "ArrowUp" => go (if index = 0 then none else leaves[index - 1]?)
  | "ArrowRight" =>
    if node.kind == .folder && !isOpen then
      cause .preventDefault
      set (files.opening doc)
    else go (if node.kind == .folder then leaves[index + 1]? else none)
  | "ArrowLeft" =>
    if node.kind == .folder && isOpen then
      cause .preventDefault
      set (files.closing doc)
    else go (node.parent.bind fun parent => leaves.find? (·.doc == parent))
  | "F2" => startNaming { doc := some doc, parent := node.parent, kind := node.kind, text := node.name }
  | "Delete" => do
    set { files with deleting := some doc }
    cause (.focus "answer")
  | _ => return

/-- Closes the menu, and goes back to what it was for. -/
def closeMenu : Act Files Unit := do
  if let some (doc, _) := (← get).menu then goTo doc
  modify ({ · with menu := none })

/-- `choose`, the uploads themselves, and `replace` are left to the page around the list. -/
def update : Msg → Act Files Unit
  | .choose _ => pure ()
  | .upload parent _ => do
    closeMenu
    modify fun files => { files.opening parent with uploads := files.uploads + 1 }
  | .toggle folder => modify fun files =>
      let files := { files with focused := some folder }
      if files.openFolders.contains folder then files.closing folder else files.opening folder
  | .press doc key => press doc key
  | .openMenu doc x y => do
    cause .preventDefault
    modify ({ · with menu := some (doc, x, y) })
    cause (.focus (choiceName 0))
  | .toChoice index => do
    cause .preventDefault
    cause (.focus (choiceName index))
  | .closeMenu => closeMenu
  | .startNew kind parent => startNaming { parent, kind }
  | .startRename doc => do
    if let some node := (← get).tree.nodes[doc]? then
      startNaming { doc := some doc, parent := node.parent, kind := node.kind, text := node.name }
  | .type text => modify fun files => { files with
      naming := files.naming.map ({ · with text, isFinal := false, isLeft := false }) }
  | .finishNaming _ => do
    cause .preventDefault
    let files ← get
    if let some naming := files.naming then
      let name := naming.text.trimAscii.copy
      set { files with naming := none }
      if name.isEmpty || (naming.doc.bind (files.tree.nodes[·]?)).any (·.name == name) then return
      if let some problem := nameProblem? name then
        cause (.notify problem)
      else if files.tree.nodes.taken (naming.doc.getD "") naming.parent name then
        cause (.notify s!"There is already something called “{name}” here.")
      else match naming.doc with
        | some doc => send (.rename doc name)
        | none =>
          let made := files.made + 1
          set { files with naming := none, made }
          send (.create s!"{files.session}-{made}" { parent := naming.parent, name, kind := naming.kind })
  | .stopNaming => modify ({ · with naming := none })
  | .askToDelete doc => do
    modify ({ · with deleting := some doc, menu := none })
    cause (.focus "answer")
  | .askToReplace parent clashing => do
    modify ({ · with clashing := some (parent, clashing) })
    cause (.focus "answer")
  | .keep => do
    let files ← get
    if let some doc := files.deleting then goTo doc
    if let some (_, clashing) := files.clashing then
      for file in clashing do cause (.forgetFile file.id)
      cause (.focusUnlessTouch "input")
    modify ({ · with deleting := none, clashing := none })
  | .replace => do
    modify ({ · with clashing := none })
    cause (.focusUnlessTouch "input")
  | .delete => do
    let files ← get
    set { files with deleting := none }
    if let some doc := files.deleting then
      send (.delete doc)
      if let some heir := files.heir doc then goTo heir
  | .makeRoot doc => do
    closeMenu
    cause (.send (.setRoot doc))
  | .drag doc => modify ({ · with dragged := some doc })
  | .hover folder => do
    cause .preventDefault
    cause .stopPropagation
    modify ({ · with target := some folder })
    cause (.setAlarm .endDrag Alarm.dragPause)
  | .leave => modify ({ · with target := none, dragged := none })
  | .drop folder _ => do
    cause .preventDefault
    cause .stopPropagation
    let files ← get
    if let some doc := files.dragged then
      if (files.tree.nodes[doc]?).any (·.parent != folder) && folder != some doc then
        send (.move doc folder)
    set { files with target := none, dragged := none }
  | .scroll view => modify ({ · with reel := .ofView view })

variable {μ : Type}

open Html Attribute Controls

def nameField (naming : Naming) (rowHeight row : Nat) (tell : Msg → μ) : Html μ :=
  (div #[cls "leaf naming", Reel.place rowHeight row] #[
    if naming.kind == .folder then Icon.folder else Icon.file,
    field fieldName "Name" naming.text (if naming.kind == .folder then "Folder name" else "chapter.tex")
      (tell ∘ .type)
      (fun key => if key.key == "Enter" then some (tell (.finishNaming false)) else none)
      #[.onEvent .blur (tell (.finishNaming true))]]).keyed "naming"

def isImage (name : String) : Bool :=
  let name := name.toLower
  [".png", ".jpg", ".jpeg", ".gif", ".svg", ".webp", ".pdf", ".eps"].any (name.endsWith ·)

/-- `isEntry` is set for the row that the Tab key goes to. The arrow keys go on from there. -/
def leaf (files : Files) (leaf : Leaf) (rowHeight row : Nat) (current root : Option DocId) (isEntry canEdit : Bool)
    (tell : Msg → μ) : Html μ :=
  let { doc, node, depth, place, siblings } := leaf
  let isFolder := node.kind == .folder
  let isOpen := files.openFolders.contains doc
  let isRoot := root == some doc
  let more := if canEdit then
      #[button #[classes [("action", true), ("only", true), ("more", true),
          ("on", files.menu.any (·.1 == doc))], label s!"More for {node.name}", tabIndex (-1),
          .on .click fun
            | .pointer pointer => some (tell (.openMenu doc pointer.x pointer.y))
            | _ => none] #[Icon.more]]
    else #[]
  let landing := if isFolder then some doc else node.parent
  (div (#[classes [("leaf", true), ("open", current == some doc),
      ("target", isFolder && files.target == some (some doc))],
      .style "--depth" (toString depth), Reel.place rowHeight row, .known (leafName doc), role "treeitem",
      tabIndex (if isEntry then 0 else -1), aria "selected" (toString (current == some doc)),
      aria "level" (toString (depth + 1)), aria "posinset" (toString place), aria "setsize" (toString siblings),
      onKey fun key => match key.key with
        | "Enter" | " " | "ArrowDown" | "ArrowUp" | "ArrowLeft" | "ArrowRight" =>
          if key.modifiers == {} then some (tell (.press doc key)) else none
        | "F2" | "Delete" => if canEdit then some (tell (.press doc key)) else none
        | _ => none] ++
      (if isFolder then #[aria "expanded" (toString isOpen)] else #[]) ++
      if canEdit then #[.attribute "draggable" "true",
        onPointer .contextMenu fun pointer => tell (.openMenu doc pointer.x pointer.y),
        .onEvent .dragStart (tell (.drag doc)), .onEvent .dragOver (tell (.hover landing)),
        .onEvent .dragEnd (tell .leave),
        .on .drop fun
          | .transfer _ _ files => some (tell (.drop landing files))
          | _ => none]
      else #[]) (#[
    button #[cls "leaf-name", tabIndex (-1), title node.name,
        onClick (tell (if isFolder then .toggle doc else .choose doc))] (#[
      if isFolder then div #[classes [("turn", true), ("down", isOpen)]] #[Icon.turn]
      else if isImage node.name then Icon.image else Icon.file,
      fileName node.name "grow"] ++
      if isRoot then #[textIn "span" #[cls "root-mark"] "main"] else #[])] ++ more)).keyed doc

/-- The choice that a key leads to from another one, of `count` in all. -/
def nextChoice (count index : Nat) (key : Key) : Option Nat :=
  match key.key with
  | "ArrowDown" => some ((index + 1) % count)
  | "ArrowUp" => some ((index + count - 1) % count)
  | "Home" => some 0
  | "End" => some (count - 1)
  | _ => none

/-- The menu for a file or a folder. -/
def menuFor (files : Files) (doc : DocId) (node : Node) (x y : Float) (tell : Msg → μ) : Html μ :=
  let choice (words : String) (icon : Html μ) (message : Msg) (more : Array (Attribute μ)) : Html μ :=
    button (#[cls "choice", onClick (tell message)] ++ more) #[icon, .text words]
  let inside := if node.kind == .folder then #[
      choice "New file here" Icon.newFile (.startNew .file (some doc)),
      choice "New folder here" Icon.newFolder (.startNew .folder (some doc)),
      filePicker "choice" "Upload files here" #[Icon.upload, .text "Upload files here"]
        (tell ∘ .upload (some doc))]
    else if node.name.toLower.endsWith ".tex" && files.root != some doc then
      #[choice "Make this the main file" Icon.check (.makeRoot doc)]
    else #[]
  let all := inside ++ #[
    choice "Rename" Icon.pencil (.startRename doc),
    choice "Delete" Icon.trash (.askToDelete doc)]
  let rows := all.mapIdx fun index choice => choice #[role "menuitem", .known (choiceName index),
    onKey fun key => (nextChoice all.size index key).map (tell ∘ .toChoice)]
  (div #[cls "menu-place"] #[
    div #[cls "behind", .onEvent .mouseDown (tell .closeMenu)] #[],
    div #[cls "menu", role "menu", label s!"{node.name}", .style "--x" s!"{x}px", .style "--y" s!"{y}px",
      .style "--rows" (toString all.size)] rows]).keyed "menu"

def rowOf (files : Files) (doc : DocId) : Option Nat := files.leaves.findIdx? (·.doc == doc)

/-- The row of the field for a name, which is new or takes the place of the one that it renames. -/
def fieldRow (files : Files) (naming : Naming) : Option Nat :=
  match naming.doc, naming.parent with
  | some doc, _ => files.rowOf doc
  | none, some folder => (files.rowOf folder).map (· + 1)
  | none, none => some 0

/-- The rows that are on the page, and how many there are in all. -/
def rows (files : Files) (rowHeight : Nat) (current : Option DocId) (canEdit : Bool) (tell : Msg → μ) :
    Array (Html μ) × Nat :=
  let leaves := files.leaves
  let root := files.root
  let entry := (files.focused.bind files.rowOf <|> current.bind files.rowOf).getD 0
  let field := files.naming.bind fun naming => (files.fieldRow naming).map (naming, ·)
  -- The field of a new file pushes everything below it down.
  let pushes := field.any (·.1.doc.isNone)
  let isBelow (leaf : Nat) : Bool := pushes && field.any (·.2 ≤ leaf)
  let count := leaves.size + (if pushes then 1 else 0)
  let kept := entry :: [files.dragged, files.menu.map (·.1)].filterMap (·.bind files.rowOf)
  let always := kept.map (fun leaf => if isBelow leaf then leaf + 1 else leaf) ++ (field.map (·.2)).toList
  let shown := (files.reel.rows rowHeight count always).filterMap fun row =>
    match field with
    | some (naming, place) =>
      if row = place then some (nameField naming rowHeight row tell)
      else leafAt (if pushes && place < row then row - 1 else row) row root entry
    | none => leafAt row row root entry
  (shown, count)
where
  leafAt (index row : Nat) (root : Option DocId) (entry : Nat) : Option (Html μ) :=
    files.leaves[index]?.map fun leaf => files.leaf leaf rowHeight row current root (index = entry) canEdit tell

/-- `zip` is where all files can be had at once, and `useGit` says how to have them with `git`. A finger would have too little
room for a button about that, and few phones have a terminal. -/
def view (files : Files) (current : Option DocId) (canEdit isTouch : Bool) (zip : String) (useGit : μ) (tell : Msg → μ) :
    Html μ :=
  let rowHeight := Reel.rowHeight 28 isTouch
  let (rows, count) := files.rows rowHeight current canEdit tell
  let tools := if canEdit then #[
      iconButton "New file" Icon.newFile (tell (.startNew .file none)),
      iconButton "New folder" Icon.newFolder (tell (.startNew .folder none)),
      (filePicker "action only" "Upload files" #[Icon.upload] (tell ∘ .upload none) #[]).keyed
        s!"upload {files.uploads}"]
    else #[]
  let tools := tools ++ (if files.leaves.isEmpty then #[] else #[downloadButton "Download as zip" zip]) ++
    if isTouch || files.leaves.isEmpty && !canEdit then #[] else #[iconButton "Use Git" Icon.branch useGit]
  let landing : Array (Attribute μ) := if canEdit then #[
      .onEvent .dragOver (tell (.hover none)),
      .on .drop fun
        | .transfer _ _ files => some (tell (.drop none files))
        | _ => none]
    else #[]
  div #[cls "side-files"] #[
    div #[cls "heading"] (#[textIn "h2" #[cls "title grow"] "Files"] ++ tools),
    div (#[classes [("side-part", true), ("files", true), ("target", files.target == some none)],
      role "tree", label "Files"] ++ landing ++ Reel.watch (tell ∘ .scroll)) #[Reel.holder rowHeight count rows]]

/-- What floats over the page: the menu, or the question before something is deleted. -/
def overlay (files : Files) (tell : Msg → μ) : Array (Html μ) :=
  let menu := match files.menu with
    | some (doc, x, y) => ((files.tree.nodes[doc]?).map fun node => files.menuFor doc node x y tell).toArray
    | none => #[]
  let doubt := match files.deleting.bind fun doc => files.tree.nodes[doc]? with
    | some node =>
      let what := if node.kind == .folder then "The folder and everything in it are" else "The file is"
      #[(question s!"Delete “{node.name}”?" s!"{what} deleted for everyone."
        ("Keep it", tell .keep) ("Delete", tell .delete)).keyed "question"]
    | none => #[]
  let clash := match files.clashing with
    | some (_, clashing) =>
      let (what, outcome) := match clashing with
        | #[file] => (s!"“{file.name}”", "Everyone gets the new file in its place. A text keeps its earlier versions and its comments.")
        | _ => (s!"{clashing.size} files",
          "Everyone gets the new files in their place. Texts keep their earlier versions and their comments.")
      #[(question s!"Replace {what}?" outcome
        ("Keep what is here", tell .keep) ("Replace", tell .replace)).keyed "clash"]
    | none => #[]
  menu ++ doubt ++ clash

end Files

end Web
