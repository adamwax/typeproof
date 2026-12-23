import Web.Chooser
import Web.Dates
import Web.Letters

/-! The list of projects, set like a table of contents. -/

namespace Web

open Collab

/-- What someone types a name for. -/
inductive Purpose where
  /-- A project that starts with the files of a template, or with none. -/
  | new (template : Option Template)
  /-- A project whose files come from a zip. -/
  | unpack (zip : File)
  | copy (project : ProjectInfo)
  | rename (project : ProjectInfo)
deriving Repr, Inhabited

/-- The project in the list that a name is for, or for a copy of it. -/
def Purpose.project? : Purpose → Option ProjectInfo
  | .copy project | .rename project => some project
  | .new _ | .unpack _ => none

/-- A name that a project is about to get. -/
structure Draft where
  name : String := ""
  purpose : Purpose
  /-- Whether the server is at it. -/
  waiting : Bool := false
  complaint : Option String := none
deriving Repr, Inhabited

structure Projects where
  /-- The name that is being typed, while the form for it is open. -/
  draft : Option Draft := none
  /-- What the server has for a new project to start with. -/
  templates : List Template := [.article]
  /-- The palette with those, while it is open. -/
  chooser : Option (Chooser (Option Template)) := none
  /-- What the names of the projects on screen have in them. -/
  query : String := ""
  /-- When they were changed. -/
  dates : Dates := {}
  /-- The project to ask about before it is deleted. -/
  deleting : Option ProjectInfo := none
  /-- Whether something is being dragged over the page. -/
  isTarget : Bool := false
  /-- Counts the zips. The file chooser is made anew after each, so that it takes the same file again. -/
  picked : Nat := 0
deriving Repr, Inhabited

/-- What someone may do with a project, in words. -/
def roleName : Role → String
  | .viewer => "can read"
  | .commenter => "can comment"
  | .editor => "can edit"
  | .owner => "owner"

namespace Projects

inductive Msg where
  | open_ (project : ProjectInfo)
  | search (query : String)
  | startNew
  | startCopy (project : ProjectInfo)
  | startRename (project : ProjectInfo)
  | typeName (text : String)
  /-- Shows everything that a new project can start with. -/
  | openChooser
  | chooser (message : Chooser.Msg)
  /-- A file was picked or dropped to make a project from. -/
  | useZip (files : Array File)
  | hover
  | leave
  | stopNaming
  | name
  | askToDelete (project : ProjectInfo)
  | keep
  | delete
deriving Repr, Inhabited

/-- The name of a zip without its ending, or nothing if a file is not a zip. -/
def zipName (file : File) : Option String :=
  if file.name.toLower.endsWith ".zip" then some (file.name.dropEnd 4).copy else none

/-- The largest zip that the server takes. -/
def largestZip : Nat := 256 * 1024 * 1024

/-- A size as people read it. -/
def sizeInWords (bytes : Nat) : String :=
  if bytes < 1000 then s!"{bytes} bytes"
  else if bytes < 999500 then s!"{(bytes + 500) / 1000} KB"
  else
    let tenths := (bytes + 50000) / 100000
    if tenths < 100 then s!"{tenths / 10}.{tenths % 10} MB" else s!"{(tenths + 5) / 10} MB"

/-- Whether all words of a query are in a text. -/
def hasWords (query text : String) : Bool :=
  let text := Letters.folded text
  ((Letters.folded query).split Char.isWhitespace).all (text.contains ·)

/-- Whether each word of a query starts one in a text, so that `acl` does not find `mlacls`. Nobody has to type an apostrophe. -/
def startsWords (query text : String) : Bool :=
  let words (text : String) := (((Letters.folded text).replace "'" "").split fun c => c.toNat < 0x80 && !c.isAlphanum).toList
  let found := words text
  (words query).all fun word => found.any (·.startsWith word)

/-- What a project is called that starts with no files. -/
def empty : String := "Empty project"

/-- What a new project can start with, if a query finds it by its name, by what is said about it, or by its group. What it finds by the
name comes first in each group, and so do the groups with such names. -/
def choices (projects : Projects) (query : String) : Array (Choice (Option Template)) :=
  let choice (template : Template) : Choice (Option Template) :=
    { name := template.name, folder := template.about, group := template.group, message := some template }
  let empty := { name := empty, folder := "Blank, for files that you have already", message := none }
  let all := match projects.templates with
    | first :: others => choice first :: empty :: others.map choice
    | [] => [empty]
  let found := all.filterMap fun choice =>
    let { name, folder, group, .. } := choice
    ([name, s!"{name} {folder}", s!"{name} {folder} {group}"].findIdx? (startsWords query)).map (·, choice)
  let groups := (found.splitBy (·.2.group == ·.2.group)).map (·.mergeSort (·.1 ≤ ·.1))
  let first (group : List (Nat × Choice (Option Template))) : Nat := group.head?.elim 0 (·.1)
  ((groups.mergeSort (first · ≤ first ·)).flatten.map (·.2)).toArray

/-- What the palette says when a query finds nothing. -/
def nothing : String := "There is no template for that here. Conferences such as NeurIPS and ICML, and many publishers, give out a zip of \
  their own. “Upload a zip” makes a project from it."

/-- Takes in what the server has for a new project to start with. -/
def takeTemplates (templates : List Template) : Act Projects Unit :=
  modify fun projects =>
    let projects := { projects with templates }
    { projects with chooser := projects.chooser.map fun chooser =>
        { chooser with found := projects.choices chooser.query } }

/-- Closes the form, unless the server is at work on what is in it. -/
def stopNaming : Act Projects Unit := do
  if let some draft := (← get).draft then
    unless draft.waiting do
      modify ({ · with draft := none, chooser := none })
      if let .unpack zip := draft.purpose then cause (.forgetFile zip.id)

/-- Opens the form with a name to start from, unless the server is still at work on another one. -/
def startNaming (purpose : Purpose) (name : String := "") : Act Projects Unit := do
  stopNaming
  if (← get).draft.isNone then
    modify ({ · with draft := some { name, purpose } })
    cause (.focus "project name")
    cause (.reveal "naming")
    unless name.isEmpty do cause (.select "project name" 0 name.length)

/-- What the server is asked for once there is a name. -/
def request (name : String) : Purpose → Request
  | .new template => .createProject name template
  | .unpack zip => .importZip name zip
  | .copy project => .copyProject project.id name
  | .rename project => .renameProject project.id name

/-- Opening a project is left to the page around the list. -/
def update : Msg → Act Projects Unit
  | .open_ _ => pure ()
  | .search query => modify ({ · with query })
  | .startNew => do
    startNaming (.new (some .article))
    cause (.ask .readTemplates)
  | .startCopy project => startNaming (.copy project) (s!"Copy of {project.name}".take ProjectInfo.longestName).copy
  | .startRename project => startNaming (.rename project) project.name
  | .typeName text =>
    modify fun projects => { projects with
      draft := projects.draft.map ({ · with name := text, complaint := none }) }
  | .openChooser => do
    let projects ← get
    if let some { purpose := .new template, waiting := false, .. } := projects.draft then
      let found := projects.choices ""
      let index := (found.findIdx? (·.message == template)).getD 0
      set { projects with chooser := some {
        prompt := "Search the templates", nothing := nothing, index, found } }
      cause (.focus "palette")
      cause (.reveal "chosen")
  | .chooser message => do
    unless message matches .type _ do cause .preventDefault
    let projects ← get
    if let some chooser := projects.chooser then
      let (chooser, accepted) := chooser.update projects.choices message
      let draft := match accepted with
        | some template => projects.draft.map ({ · with purpose := .new template, complaint := none })
        | none => projects.draft
      set { projects with chooser, draft }
      cause (if chooser.isSome then .reveal "chosen" else .focus "project name")
  | .useZip files => do
    cause .preventDefault
    stopNaming
    modify fun projects => { projects with isTarget := false, picked := projects.picked + 1 }
    match files, (← get).draft with
    | #[], _ => pure ()
    | #[file], none =>
      let turnDown (reason : String) : Act Projects Unit := do
        cause (.forgetFile file.id)
        cause (.notify reason)
      match zipName file with
      | none => turnDown s!"“{file.name}” is not a zip."
      | some name =>
        if largestZip < file.size then
          turnDown s!"“{file.name}” has {sizeInWords file.size}, and a zip can have up to 256 MB."
        else startNaming (.unpack file) name
    | _, draft =>
      for file in files do cause (.forgetFile file.id)
      cause (.notify (if draft.isSome then "One project is still being made." else "A project is made from one zip."))
  | .hover => do
    cause .preventDefault
    modify ({ · with isTarget := true })
    cause (.setAlarm .endDrag Alarm.dragPause)
  | .leave => modify ({ · with isTarget := false })
  | .stopNaming => stopNaming
  | .name => do
    cause .preventDefault
    if let some draft := (← get).draft then
      let name := draft.name.trimAscii.copy
      unless draft.waiting || name.isEmpty do
        let isSame := match draft.purpose with
          | .rename project => name == project.name
          | _ => false
        if isSame then stopNaming
        else
          modify ({ · with draft := some { draft with waiting := true, complaint := none } })
          cause (.ask (request name draft.purpose))
  | .askToDelete project => do
    modify ({ · with deleting := some project })
    cause (.focus "answer")
  | .keep => modify ({ · with deleting := none })
  | .delete => do
    if let some project := (← get).deleting then
      cause (.ask (.deleteProject project.id))
    modify ({ · with deleting := none })

/-- Shows why the server did not do what the name was for. -/
def refuse (reason : String) : Act Projects Unit := do
  modify fun projects => { projects with
    draft := projects.draft.map ({ · with waiting := false, complaint := some reason }) }
  cause (.focus "project name")

def inDates (action : Act Dates Unit) : Act Projects Unit :=
  within (·.dates) (fun projects dates => { projects with dates }) action

/-- Asks the clock when these projects were last changed. -/
def askWhen (all : List ProjectInfo) : Act Projects Unit :=
  inDates (Dates.ask (all.filterMap (·.changed.map (·.time))))

/-- Takes in what the clock says. -/
def date (now : Moment) (moments : Array (Time × Moment)) (american : Bool) : Act Projects Unit :=
  inDates (Dates.answer moments (·.inWords now american))

/-- Escape takes back whatever was begun last. -/
def press (key : Key) : Act Projects Unit := do
  if key.key == "Escape" then
    let { deleting, draft, chooser, .. } ← get
    if chooser.isSome then update (.chooser .close)
    else if deleting.isSome then modify ({ · with deleting := none })
    else if draft.isSome then stopNaming
    else modify ({ · with query := "" })

variable {μ : Type}

open Html Attribute Controls

/-- `change` says when the project was last changed, and by whom. -/
def entry (project : ProjectInfo) (change : Option String) (tell : Msg → μ) : Html μ :=
  let act (name : String) (icon : Html μ) (message : ProjectInfo → Msg) : Html μ :=
    iconButton s!"{name} {project.name}" icon (tell (message project))
  let copy := act "Copy" Icon.copy .startCopy
  (node "li" #[cls "entry"] #[
    button #[cls "open-it", title project.name, onClick (tell (.open_ project))] (#[
      textIn "span" #[cls "cut"] project.name,
      textIn "span" #[cls "leader"] "",
      textIn "span" #[cls "role"] (roleName project.role)] ++
      change.toArray.map (textIn "span" #[cls "changed cut"])),
    div #[cls "tools"] (if project.role != .owner then #[copy]
      else #[act "Rename" Icon.pencil .startRename, copy, act "Delete" Icon.trash .askToDelete])]).keyed project.id

/-- What the button of the form says, what it says while the server is at it, and what to know before pressing it. -/
def words : Purpose → String × String × Option String
  | .new template => ("Create", if template.all (·.isHere) then "Creating…" else "Downloading…", none)
  | .unpack zip => ("Create", "Uploading…", s!"Its files come from {zip.name}, {sizeInWords zip.size}.")
  | .copy project => ("Copy", "Copying…",
    s!"The copy has the files as they are now. Their history and the people stay with “{project.name}”.")
  | .rename _ => ("Rename", "Renaming…", none)

def form (draft : Draft) (tell : Msg → μ) : Html μ :=
  let (name, busy, note) := words draft.purpose
  let field := match draft.purpose with
    | .rename project => field "project name" s!"New name for {project.name}" draft.name "New name" (tell ∘ .typeName)
    | _ => field "project name" "Name of the new project" draft.name "Name of the project" (tell ∘ .typeName)
  let start := match draft.purpose with
    | .new template =>
      let name := template.elim empty (·.name)
      #[button #[cls "action plain start", title "What to start with", label s!"What to start with: {name}",
          aria "haspopup" "dialog", disabled draft.waiting, onClick (tell .openChooser)]
        #[textIn "span" #[cls "words cut"] name, Icon.unfold]]
    | _ => #[]
  (node "form" #[cls "naming", .known "naming", onEvent .submit (tell .name)] (#[
    div #[cls "line"] (#[field] ++ start ++ #[
      textButton "main" (if draft.waiting then busy else name) (tell .name) (enabled := !draft.waiting && !draft.name.isEmpty),
      textButton "" "Cancel" (tell .stopNaming) (enabled := !draft.waiting)])] ++
    note.toArray.map (textIn "p" #[cls "muted"]) ++
    draft.complaint.toArray.map (textIn "p" #[cls "complaint", role "alert"]))).keyed "naming"

/-- How many projects fit into a window of this height, about. -/
def room (height : Float) : Nat := ((height * 0.91 - 115) / 62).toUInt32.toNat

/-- The list as `user` sees it. It can be searched if it is longer than the window is high. -/
def view (projects : Projects) (user : UserId) (all : List ProjectInfo) (height : Float) (tell : Msg → μ) : Array (Html μ) :=
  let form := (projects.draft.map (form · tell)).toArray
  let purpose := projects.draft.elim (.new none) (·.purpose)
  let named? := purpose.project?.map (·.id)
  let found := all.filter (hasWords projects.query ·.name)
  let shown := all.toArray.filter fun project => hasWords projects.query project.name || named? == some project.id
  let rows := shown.flatMap fun project =>
    let change := project.changed.map fun { user := someone, time } =>
      match projects.dates.words[time]? with
      | some date => s!"Changed {date} by {if someone == user then "you" else someone}"
      | none => ""
    let entry := entry project change tell
    if named? != some project.id then #[entry]
    else (if purpose matches .rename _ then #[] else #[entry]) ++ #[(node "li" #[] form).keyed "named"]
  let search := if projects.query.isEmpty && all.length ≤ room height then #[] else
    #[(field "search" "Search the projects" projects.query "Search" (tell ∘ .search)
      (fun key => if key.key == "Enter" then found.head?.map (tell ∘ .open_) else none) #[.attribute "type" "search"]).keyed "search"]
  let fromZip := (filePicker "action plain" "Upload a zip"
    #[Icon.upload, textIn "span" #[cls "words"] "Upload a zip"] (tell ∘ .useZip)
    #[.attribute "accept" ".zip"] (several := false)).keyed s!"zip {projects.picked}"
  let ways := if all.isEmpty && projects.draft.isNone then #[]
    else #[div #[cls "ways"] #[fromZip, textButton "main" "New project" (tell .startNew) (icon := some Icon.add)]]
  let list := if all.isEmpty && projects.draft.isNone then
      div #[cls "empty"] #[
        textIn "p" #[cls "lead"] "Nothing here yet",
        textIn "p" #[] "A project holds your source files and the PDF they make. To bring one from somewhere else, upload or drop a zip of it.",
        div #[cls "ways"] #[textButton "main" "Start a project" (tell .startNew), fromZip]]
    else if rows.isEmpty && !all.isEmpty then textIn "p" #[cls "muted"] "No project has that in its name."
    else node "ol" #[cls "entries"] rows
  let doubt := match projects.deleting with
    | some project => #[(question s!"Delete “{project.name}”?"
        "Its files and their history are deleted for everyone who can open it."
        ("Keep it", tell .keep) ("Delete project", tell .delete)).keyed "question"]
    | none => #[]
  let progress := if projects.draft.any (·.waiting) then #[(div #[cls "progress"] #[]).keyed "progress"] else #[]
  let hint := if projects.isTarget then
      #[(textIn "div" #[cls "notice"] "Drop a zip to make a project from it").keyed "hint"]
    else #[]
  progress ++ hint ++ #[
    (node "main" #[classes [("front", true), ("target", projects.isTarget)], .onEvent .dragOver (tell .hover),
        .on .drop fun
          | .transfer _ _ files => some (tell (.useZip files))
          | _ => none] (#[
      div #[cls "contents"] (#[div #[cls "above"] (#[textIn "h1" #[cls "grow"] "Projects"] ++ ways)] ++
        (if named?.isSome then #[] else form) ++ search ++ #[list]), foot] ++ doubt)).keyed "projects"] ++
    projects.chooser.toArray.map fun chooser => (chooser.view (tell ∘ .chooser)).keyed "chooser"

end Projects

end Web
