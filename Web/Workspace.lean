import Web.Chooser
import Web.Commenting
import Web.Count
import Web.Dictionary
import Web.Files
import Web.Folders
import Web.Fresh
import Web.Cloning
import Web.Members
import Web.Others
import Web.Parts
import Web.Report
import Web.Source
import Web.Starter
import Web.Style
import Web.Versions
import Web.Viewer

/-! An open project: its files, the source on screen, the PDF, and the connection that keeps everyone's
copy the same. -/

namespace Web

open Collab

inductive Connection where
  | connecting
  | online
  /-- `tries` counts the attempts to connect since the connection was lost. -/
  | offline (tries : Nat)
deriving BEq, Repr, Inhabited

/-- What a narrow window shows. A wide one shows everything at once. -/
inductive Tab where
  | files
  | source
  | pdf
deriving BEq, Repr, Inhabited

/-- The line between two parts of the page that can be dragged. -/
inductive Divider where
  | side
  | middle
deriving BEq, Repr, Inhabited

/-- A place in a file to go to. -/
inductive Target where
  | problem (problem : Problem)
  /-- What the file had from `start` to `stop` at a revision. -/
  | text (revision : Revision) (start stop : Nat)
  /-- Where in a database a reference comes from, which is in one of the entries with these keys. If it is in none, this is about
  the command that shows the list, which another file had from `start` to `stop` at a revision. -/
  | reference (quote : Quote) (keys : Array String) (doc : DocId) (revision : Revision) (start stop : Nat)
  /-- Where somebody else is. -/
  | person (user : UserId)
deriving Inhabited

/-- From the source to the same place in the PDF, or back. -/
inductive Way where
  | toPdf
  | toSource
deriving BEq, Repr, Inhabited

/-- Something that can only be done once it is known how a file has changed. -/
inductive Deed where
  /-- Selects what the file had from `start` to `stop` at a revision. -/
  | goTo (revision : Revision) (start stop : Nat)
  /-- Shows in the PDF what the person is at in the source. The pages there can be from several revisions. -/
  | showInPdf
deriving Inhabited

/-- A file that is about to be on screen. -/
structure Arrival where
  doc : DocId
  /-- The place in it to go to. -/
  target : Option Target := none
  /-- Where it is going to be, if it still has to be made. -/
  newPath : Option String := none
  /-- Whether the page has chosen it on its own. Then the main file can still take its place. -/
  isGuess : Bool := false
  /-- The revision at which the person was last in it, while the server is still to say what has changed since. -/
  asked : Option Revision := none
  /-- What has. -/
  change : Option Op := none
deriving Inhabited

/-- A file that was on screen until it was deleted. -/
structure Gone where
  doc : DocId
  /-- Where it was. A page that has loaded itself again does not know that. -/
  path : Option String := none
  /-- Who has deleted it, if the server has told. -/
  user : Option UserId := none
deriving Inhabited

/-- A text that was closed while somebody was writing in it. What they type until they go somewhere else still belongs to it. -/
structure Rest where
  edits : Unsent
  /-- Where the caret was. -/
  position : Nat
  /-- Why the text was closed, unless the server has another one, which is in its place now. -/
  reason : Option String
deriving Inhabited

/-- What effects call the field that has the keys then. -/
def Rest.fieldName : String := "rest"

/-- What has happened, as `self` reads it. -/
def Gone.words (gone : Gone) (self : UserId) : String :=
  match gone.path, gone.user with
  | some path, some user => s!"{if user == self then "You have" else s!"{user} has"} deleted “{path}”."
  | some path, none => s!"“{path}” has been deleted."
  | none, _ => "The file that was open here is gone."

/-- A deed on the way: the server is asked how the file has changed. -/
structure Errand where
  deed : Deed
  doc : DocId
  /-- The revisions that it is asked about. -/
  asked : List Revision := []
  /-- How the file has changed since other ones, each with the revision that this has led to. -/
  changes : List (Revision × Revision × Op) := []
deriving Inhabited

inductive Workspace.Msg where
  | files (message : Files.Msg)
  | editor (event : EditorEvent)
  | find (message : Finder.Msg)
  | report (message : Report.Msg)
  | viewer (message : Viewer.Msg)
  | members (message : Members.Msg)
  | chooser (message : Chooser.Msg)
  | versions (message : Versions.Msg)
  | comments (message : Comments.Msg)
  /-- Lists the versions of the file on screen. -/
  | openVersions
  /-- Gives an empty project a document to start from. -/
  | start
  | compile
  | stop
  /-- Turns on or off whether the PDF follows the text. -/
  | toggleFollowing
  /-- Has what the person writes only suggested from now on, or has it change the text for good again. -/
  | suggest (suggests : Bool)
  /-- Turns on or off whether misspelled words are underlined. -/
  | toggleSpelling
  /-- Goes to the next misspelled word. -/
  | correctNext
  /-- Shows the words that the project has learned, or stops that. -/
  | showDictionary (shows : Bool)
  /-- Takes a word out of the project's dictionary. -/
  | unlearn (word : String)
  /-- Lists the languages that the document can be in. -/
  | openLanguages
  /-- Has the file that is to say something to editors do so. -/
  | declare (declaration : Declaration)
  | share
  /-- Shows how to use `git` with this project, or stops that. -/
  | showGit (shows : Bool)
  | copyGitCommand
  /-- Says why some changes are missing here. -/
  | explainMissing
  /-- This is all that was typed since a text was closed. -/
  | writeOn (text : String)
  /-- The keys have gone somewhere else after that. -/
  | endWriting
  | openChooser
  /-- Goes to where somebody else is. -/
  | visit (user : UserId)
  | toggleSide
  | toggleCount
  | goToLine (line : Nat)
  /-- Shows in the PDF what is selected in the source. -/
  | showInPdf
  /-- Shows in the source what is selected in the PDF. -/
  | showInSource
  | scrollOutline (view : View)
  /-- The pointer was pressed on a row of buttons. That does not take the focus from the text. -/
  | keepFocus
  | hold (divider : Divider) (pointer : Pointer)
  | drag (pointer : Pointer)
  | release
  | showTab (tab : Tab)
  | reconnect
  | key (key : Key)

structure Workspace where
  project : ProjectInfo
  user : UserId
  /-- How many minutes the clock here is ahead of UTC. -/
  utcOffset : Int := 0
  connection : Connection := .connecting
  /-- Whether the server was asked for a sign of life after it had been silent. -/
  isDoubted : Bool := false
  /-- How often in a row it was asked again to save something that it could not save. -/
  tries : Nat := 0
  files : Files := {}
  /-- Whether the list of files has arrived. -/
  isLoaded : Bool := false
  /-- Whether the first file of an empty project is being made. -/
  isStarting : Bool := false
  /-- The files that are on their way to the server, with the folders that they go to. -/
  arriving : List (Option DocId × File) := []
  /-- What there was to say about those that went along with them. -/
  remarks : List Remark := []
  /-- What someone has brought with folders in it, while the browser reads these. -/
  hauls : List Haul := []
  /-- The files, of this project or of others, that a newer page has left edits of which this one cannot read. -/
  unreadable : List DocId := []
  source : Source := {}
  /-- The file that comes next. The text before it stays on screen until then, but nobody can write in it any more. -/
  awaited : Option Arrival := none
  /-- The file that the person was in the last time, until one is on screen. -/
  lastDoc : Option DocId := none
  /-- Where they were in the PDF then, until they are there again. -/
  lastPoint : Option PagePoint := none
  /-- The file that was on screen until it was deleted. The page says so until the person goes to another one. -/
  gone : Option Gone := none
  /-- What the keys are meant for if somebody was writing in a text that is closed now. -/
  rest : Option Rest := none
  errand : Option Errand := none
  /-- Which way to go as soon as it is known where everything in the PDF comes from. -/
  way : Option Way := none
  /-- The files whose text will tell whether they are the main one. -/
  looking : List DocId := []
  /-- The files that the document is made of, in the order in which it reads them, with the dictionary for each if its language is
  not the main one. -/
  parts : Thunk (Array (DocId × Option String)) := .pure #[]
  /-- Whether the word count is on screen. -/
  showsCount : Bool := false
  /-- Whether the words that the project has learned are on screen. -/
  showsDictionary : Bool := false
  /-- Whether the list of choices is one of languages. -/
  choosesLanguage : Bool := false
  /-- A file that is to say something to editors, as soon as it is here. -/
  undeclared : Option (DocId × Declaration) := none
  /-- A file on screen that cannot be edited here. -/
  picture : Option DocId := none
  /-- The last file that the server could not open, and why. -/
  refusal : Option (DocId × String) := none
  /-- The versions of the file on screen. They take the place of its text and of the PDF. -/
  versions : Option Versions := none
  report : Report := {}
  /-- Whether to compile once the server has every edit and is done with the last compile. -/
  wantsCompile : Bool := false
  isCompiling : Bool := false
  /-- Whether the person asked for a compile, and not only the page on its own. -/
  isWaiting : Bool := false
  /-- What the server is installing, so that the compile can go on. -/
  installing : Option String := none
  /-- How far the compile is, if it takes more than a moment. -/
  progress : Option Progress := none
  /-- How many times this has asked to compile or to stop without the server having heard of it yet. What the server says
  about compiles until then belongs to an earlier one. -/
  unheard : Nat := 0
  /-- Whether the server is to compile by itself whenever something has changed. -/
  follows : Bool := true
  /-- The main file for which the server was last told to do that, if it does so now. -/
  followed : Option DocId := none
  /-- The PDF that is on its way, or is here but not yet where everything in it comes from, and the newest one that waits
  for both to arrive. -/
  coming : Option String := none
  next : Option String := none
  /-- The last PDF that is only a draft, by where it is. It can lack pages. -/
  draft : Option String := none
  /-- PDFs that are not on screen, by where they are, or `none` for one that is on its way. Newer pages can take data from them. -/
  stock : List (String × Option Book) := []
  fresh : Fresh := {}
  viewer : Viewer := {}
  others : Others := #[]
  /-- What says on the page which colour each member of the project has. -/
  colours : Array (String × String) := #[]
  /-- Where the server thinks that this person is, and whether it is about to hear something newer. -/
  told : Presence := {}
  isMoving : Bool := false
  members : Option Members := none
  /-- Whether it is on screen how to use `git` with this project. -/
  showsGit : Bool := false
  /-- What the addresses of this server start with. -/
  origin : String := ""
  chooser : Option (Chooser Workspace.Msg) := none
  showsSide : Bool := true
  sideWidth : Float := 232
  outlineReel : Reel := {}
  /-- How much of the room beside the list of files the source takes. -/
  share : Float := 0.5
  held : Option Divider := none
  tab : Tab := .source
deriving Inhabited

namespace Workspace

def canEdit (workspace : Workspace) : Bool := workspace.project.role.covers .editor

def canComment (workspace : Workspace) : Bool := workspace.project.role.covers .commenter

def current (workspace : Workspace) : Option DocId :=
  workspace.picture <|> workspace.source.current

/-- The file that the person has gone to, whether or not it is here yet. -/
def chosen (workspace : Workspace) : Option DocId := workspace.awaited.map (·.doc) <|> workspace.current

/-- Where that is. -/
def chosenPath (workspace : Workspace) : Option String :=
  workspace.awaited.bind (·.newPath) <|> workspace.chosen.bind workspace.files.tree.path

/-- Whether something that the person has brought is not in the project yet. -/
def isTakingIn (workspace : Workspace) : Bool := !workspace.arriving.isEmpty || !workspace.hauls.isEmpty

/-- Whether the text of a file is on screen. -/
def showsText (workspace : Workspace) : Bool :=
  workspace.source.shown?.isSome && workspace.picture.isNone && workspace.versions.isNone

/-- Whether the comments are listed beside it. -/
def listsComments (workspace : Workspace) : Bool :=
  workspace.showsText && workspace.canComment && workspace.source.comments.isOpen

def isEmpty (workspace : Workspace) : Bool :=
  !workspace.files.tree.nodes.any fun _ node => node.kind == .file

def gitCommand (workspace : Workspace) : String :=
  Cloning.command workspace.origin workspace.user workspace.project workspace.isEmpty

/-- What closes something that floats over the page or asks for a name. That has the keys as long as it is there. -/
def closing? (workspace : Workspace) : Option Msg :=
  let { files, source, .. } := workspace
  if workspace.chooser.isSome then some (.chooser .close)
  else if workspace.members.isSome then some (.members .close)
  else if workspace.showsGit then some (.showGit false)
  else if workspace.showsDictionary then some (.showDictionary false)
  else if source.comments.withdrawing.isSome then some (.comments .keep)
  else if files.deleting.isSome || files.clashing.isSome then some (.files .keep)
  else if files.menu.isSome then some (.files .closeMenu)
  else if files.naming.isSome then some (.files .stopNaming)
  else none

/-- Whether the person is still where they can ask for a place in the text or the PDF. A finger does not take the keys along. -/
def isAtHand (workspace : Workspace) : Bool :=
  workspace.source.isTouch || workspace.source.frame.focused || workspace.viewer.isFocused

def nameOf (workspace : Workspace) (doc : DocId) : String :=
  ((workspace.files.tree.nodes[doc]?).map (·.name)).getD ""

/-! ### Edits and comments that the server has not confirmed -/

def hasUnsaved (workspace : Workspace) : Bool := workspace.source.files.any (·.hasUnsaved)

/-- Whether some of them wait until the server can save them. -/
def isStalled (workspace : Workspace) : Bool := workspace.source.files.any (·.isStalled)

/-- Whether something is on its way to the server. -/
def isSaving (workspace : Workspace) : Bool :=
  workspace.connection == .online && !workspace.isStalled &&
    workspace.source.files.any fun file => file.hasUnsaved || !file.rulings.isEmpty

/-- Whether the server is about to do something that the person has decided about suggestions. -/
def isDeciding (workspace : Workspace) : Bool :=
  workspace.isSaving && workspace.source.files.any (!·.rulings.isEmpty)

/-- Whether everything that the person has written here outlasts the page. -/
def isKept (workspace : Workspace) : Bool :=
  workspace.source.files.all (·.isKept) && !workspace.source.comments.hasDrafts

/-- What it takes to send them for a file from another page. -/
def editsIn (workspace : Workspace) (file : OpenFile) : Unsent where
  user := workspace.user
  project := workspace.project.id
  projectName := workspace.project.name
  fileName := workspace.nameOf file.doc
  session := workspace.files.session
  client := file.client
  unsaid := file.comments.unsaid

def unsaved (workspace : Workspace) : List Unsent :=
  ((workspace.source.files.filter (·.hasUnsaved)).map workspace.editsIn).toList

/-- Brings the browser's storage up to date, so that nothing is lost if this page goes away before the server has confirmed it.
That can happen right after the `last` time. -/
def storeEdits (isLast : Bool := false) : Act Workspace Unit := do
  let workspace ← get
  let files ← workspace.source.files.mapM fun file => do
    let edits := workspace.editsIn file
    if !file.backup.isDue file.hasUnsaved isLast then return file
    else if file.hasUnsaved then
      cause (.store edits)
      return { file with backup := .writing false }
    else
      cause (.unstore edits.key)
      return { file with backup := .clearing }
  set { workspace with source := { workspace.source with files } }

/-- The browser's storage has done what it was asked for the edits with a key, or it could not. -/
def written (key : String) (succeeded : Bool) : Act Workspace Unit := do
  modify fun workspace => { workspace with source := { workspace.source with
    files := workspace.source.files.map fun file =>
      if (workspace.editsIn file).key == key then { file with backup := file.backup.written succeeded } else file } }
  -- Something may have happened meanwhile.
  if succeeded then storeEdits

/-- The server cannot save an edit of this file now, or without one, what was said in a comment. That goes out again later. -/
def putOff (doc : Option DocId) : Act Workspace Unit := do
  let workspace ← get
  let tries := if workspace.isStalled then workspace.tries else 0
  let files := workspace.source.files.map fun file => match doc with
    | some doc => if file.doc == doc then { file with client := file.client.postpone } else file
    | none => { file with comments := file.comments.putOff }
  set { workspace with tries, source := { workspace.source with files } }
  storeEdits
  cause (.setAlarm .sendAgain (Alarm.pauseAfter tries))

/-! ### The parts of the page -/

def offlineFiles : String := "You are offline. Files can be changed once you are back."

def offlineWords : String := "You are offline. Words can be looked up once you are back."

/-- Does something in the list of files. The server makes the changes, so there are none without it. A
name that cannot be given yet stays in its field until there is a connection. -/
def inFiles (action : Act Files Unit) : Act Workspace Unit := do
  let workspace ← get
  let ((_, files), effects) := action workspace.files #[]
  let isRefused := workspace.connection != .online && effects.any (· matches .send ..)
  set { workspace with files := match isRefused, workspace.files.naming with
    | true, some naming => { workspace.files with naming := some { naming with isFinal := true } }
    | _, _ => files }
  for effect in effects do
    unless effect matches .send .. && isRefused do cause effect
  if isRefused && workspace.connection != .connecting then cause (.notify offlineFiles)

/-- Does something with the source. Until `resume` has told the server who is back, it would take an edit for
someone else's, so what is made before that goes out with it. What needs the dictionaries is not done without the server. Nothing goes
out about a text of which the server has another one. -/
def inSource (action : Act Source Unit) : Act Workspace Unit := do
  let workspace ← get
  let isOnline := workspace.connection == .online
  let made := workspace.files.made + 1
  let newName := s!"{workspace.files.session}-{made}"
  let ((_, source), effects) := action { workspace.source with newName, isOnline } #[]
  if !isOnline && effects.any (· matches .send (.suggestWords ..) _ | .send (.learnWord ..) _) then
    set { workspace with source := { workspace.source with correction := none } }
    cause (.notify offlineWords)
  else
    let files := if source.uses newName then { workspace.files with made } else workspace.files
    set { workspace with source, files }
    for effect in effects do
      let stays := match effect with
        | .send message _ => !isOnline || source.isAstray message
        | _ => false
      unless stays do cause effect
    -- Nobody else has the first thing that somebody writes without the server.
    if !isOnline && source.files.any fun file => file.hasUnsaved && file.backup == .none then storeEdits

def inViewer (action : Act Viewer Unit) : Act Workspace Unit :=
  within (·.viewer) (fun workspace viewer => { workspace with viewer }) action

/-- Does something with the people in the project, while they are on screen. -/
def inMembers (action : Act Members Unit) : Act Workspace Unit := do
  if let some members := (← get).members then
    let ((_, members), effects) := action members #[]
    modify ({ · with members := some members })
    for effect in effects do cause effect

/-- Marks no place any more where something that is being dragged would go. -/
def unmarkTargets : Act Workspace Unit := do
  inFiles (modify ({ · with target := none }))
  inSource (modify ({ · with landing := none }))

/-- Asks the server again to save what it could not save. -/
def sendAgain : Act Workspace Unit := do
  let { source, tries, .. } ← get
  modify ({ · with tries := tries + 1 })
  for file in source.files do inSource (Commenting.sendAgain file.doc)

/-- Offers what the person is writing in comments as files, because they cannot send it any more. What an input method is at work on in
the text becomes an edit, so that it is not lost either. -/
def returnDrafts (reason : String) : Act Workspace Unit := do
  inSource (Source.act (·.commit))
  let workspace@{ source, .. } ← get
  for file in source.files do
    let isHere (field : Field) (text : String) : Bool :=
      !text.trimAscii.isEmpty && Commenting.fileOf? source field == some file.doc
    let comments := { source.comments with fields := source.comments.fields.filter fun (field, text) => isHere field text }
    let unsaid := Commenting.unfinished { source with comments }
    unless unsaid.isEmpty do
      cause (.refuse { workspace.editsIn file with client := { file.client with pending := [] }, unsaid } reason)
  inSource Commenting.dropDrafts

/-! ### Where the person is -/

/-- The file on screen, and where the caret is in it. The server does not know a position that counts edits which it lacks, or one in
another text. -/
def place (workspace : Workspace) : Option DocId × Option (Revision × Nat) :=
  let file? := workspace.source.shown?.filter fun file => workspace.picture.isNone && file.isSynced && !file.differs
  (workspace.current, file?.map fun { client, editor, .. } => (client.revision, editor.selections.main.head))

/-- Whether the server has to hear of that. -/
def hasMoved (workspace : Workspace) : Bool :=
  let (doc, caret?) := workspace.place
  workspace.connection == .online &&
    (workspace.told.doc != doc || caret?.any fun (_, position) => workspace.told.caret != some position)

/-- Has the server hear of it in a moment. Whoever goes on moving until then is only heard of once. -/
def watchPlace : Act Workspace Unit := do
  let workspace ← get
  if workspace.hasMoved && !workspace.isMoving then
    set { workspace with isMoving := true }
    cause (.setAlarm .sendPlace 60)

/-- Tells the server where the person is, unless it knows. -/
def sendPlace : Act Workspace Unit := do
  let workspace ← get
  let (doc, caret) := workspace.place
  set { workspace with isMoving := false }
  if workspace.hasMoved then
    modify ({ · with told := { doc, caret := caret.map (·.2) } })
    cause (.send (.place doc caret))

/-- Takes the carets along with an edit that the server has made. If the server has not heard where the caret is, it can have made this
edit before it heard which file is on screen. -/
def moveCarets (doc : DocId) (op : Op) (author : UserId) (isOwn : Bool) : Act Workspace Unit :=
  modify fun workspace => { workspace with
    others := workspace.others.follow doc op author
    told := if workspace.told.caret.isNone then workspace.told else workspace.told.follow doc op isOwn }

/-! ### Problems in the source -/

/-- The file that a problem is in. TeX names none when it stops before it has opened one. -/
def fileOf (workspace : Workspace) (problem : Problem) : Option DocId :=
  match problem.file with
  | some path => workspace.files.atPath path
  | none => workspace.files.root

/-- Keeps hold of the lines of a file that the last compile found problems in. -/
def noted (workspace : Workspace) (file : OpenFile) : OpenFile :=
  let path := (workspace.files.tree.path file.doc).getD ""
  let isRoot := workspace.files.root == some file.doc
  let notes := workspace.report.problems.filterMap fun { file := name, line, severity, message, .. } => do
    let line ← line
    guard ((name.map (Files.isAt path)).getD isRoot)
    return { line, position := file.positionOf (line - 1), severity, message }
  { file with notes, compiled := none }

/-! ### Versions -/

/-- Does something with the versions on screen. It is given the text now of the file that they belong to. -/
def inVersions (action : Sheet → Act Versions Unit) : Act Workspace Unit := do
  let workspace ← get
  if let some versions := workspace.versions then
    if let some file := workspace.source.file? versions.doc then
      let ((_, versions), effects) := action file.editor.sheet versions #[]
      set { workspace with versions := some versions }
      effects.forM cause

/-- Does something with the versions on screen if they are those of this file. -/
def inVersionsOf (doc : DocId) (action : Sheet → Act Versions Unit) : Act Workspace Unit := do
  if (← get).versions.any (·.doc == doc) then inVersions action

def openVersions : Act Workspace Unit := do
  let workspace ← get
  if let (some file, none, none, none) := (workspace.source.shown?, workspace.picture, workspace.versions, workspace.awaited) then
    -- The text area leaves the page, and an input method at work in it cannot go on.
    inSource (Source.act (·.commit))
    modify ({ · with versions := some { doc := file.doc }, tab := .source })
    inVersions fun _ => Versions.readList

/-- Goes back from the versions to the text and the PDF, each where it was. -/
def closeVersions (takesFocus : Bool := true) : Act Workspace Unit := do
  let { versions, source, .. } ← get
  if versions.isSome then
    modify ({ · with versions := none })
    inViewer Viewer.keepPlace
    if let some doc := source.current then inSource (Source.show_ doc takesFocus)

/-- Goes back to the text once a restore that was asked for here has arrived. -/
def restored (author : UserId) : Act Workspace Unit := do
  let workspace@{ user, versions, .. } ← get
  if let some versions := versions.filter (·.isRestoring && author == user) then
    closeVersions (takesFocus := workspace.closing?.isNone)
    if let some moment := versions.since (isOnline := true) then
      cause (.notify s!"The version from {moment} is back. What it replaced is still in the list of versions.")

/-! ### Between the source and the PDF -/

/-- Does something with the file on screen. `changes` tells how the server's text has changed since each revision that it is about.
Unless the person `isAsking` for it right now, they may have gone somewhere else since, and keep the keys there. -/
def carryOut (deed : Deed) (changes : List (Revision × Op)) (isAsking : Bool) : Act Workspace Unit := do
  let workspace@{ source, viewer, .. } ← get
  if let some file := source.shown? then
    let since (revision : Revision) : List Op := (changes.lookup revision).getD [] :: file.client.pending.map (·.op)
    match deed with
    | .goTo revision start stop =>
      let now (position : Nat) (side : Side) : Nat := (since revision).foldl (fun position op => shift op position side) position
      inSource (Source.goToText (now start .after) (now stop .before) (takesFocus := isAsking || workspace.isAtHand))
    | .showInPdf =>
      let (start, stop) := file.editor.subject
      let { buffer, .. } := file.editor.sheet
      let line := buffer.lineStart (buffer.lineAt start)
      let shown? := viewer.shown? file.doc fun revision =>
        let before (position : Nat) : Nat := (since revision).foldr shiftBack position
        (before start, before stop, before line)
      match shown? with
      | some (first, last) =>
        modify ({ · with tab := .pdf })
        inViewer (Viewer.pointOut first last)
      | none => cause (.notify "Nothing in the PDF comes from this file.")

/-- Goes on with the errand: does it once it is known how the file on screen has changed since each revision that it is about, and asks
otherwise. Someone may change the file while the server answers. Without a connection it is as if nobody else had changed anything. -/
def pursue (isAsking : Bool := false) : Act Workspace Unit := do
  let { source, viewer, connection, errand, .. } ← get
  if let (some errand@{ deed, doc, asked, changes }, some { client := { revision := now, .. }, .. }) := (errand, source.shown?) then
    let revisions := match deed with
      | .goTo revision .. => [revision]
      | .showInPdf => viewer.revisionsOf doc
    let known := revisions.filterMap fun revision =>
      if revision == now || connection != .online then some (revision, [])
      else (changes.find? fun (since, to, _) => since == revision && to == now).map fun (_, _, op) => (revision, op)
    if known.length == revisions.length then
      modify ({ · with errand := none })
      carryOut deed known isAsking
    else
      let missing := revisions.filter fun revision => (known.lookup revision).isNone && !asked.contains revision
      modify ({ · with errand := some { errand with asked := missing ++ asked } })
      for revision in missing do cause (.send (.readChanges doc revision))

/-- Does something with the file on screen as soon as that is possible. -/
def run (deed : Deed) (isAsking : Bool := true) : Act Workspace Unit := do
  if let some file := (← get).source.shown? then
    modify ({ · with errand := some { deed, doc := file.doc } })
    pursue isAsking

/-- Takes in how the file of the errand has changed since a revision. -/
def takeChanges (doc : DocId) (since : Revision) (op : Op) : Act Workspace Unit := do
  let { source, errand, .. } ← get
  if let (some errand, some file) := (errand, source.shown?) then
    if errand.doc == doc && file.doc == doc then
      let changes := (since, file.client.revision, op) :: errand.changes.filter (·.1 != since)
      modify ({ · with errand := some { errand with changes, asked := errand.asked.erase since } })
      pursue

/-- Shows the reference in the PDF that comes from the entry at which the person is in the database on screen. -/
def showReference (database : OpenFile) : Act Workspace Unit := do
  let references := (← get).viewer.references
  let { sheet, .. } := database.editor
  let (start, stop) := database.editor.subject
  let passage? : Option Passage := do
    let (index, place?) ← referenceFrom? sheet.buffer.toString start stop (references.map (·.2))
    let (whole, _) ← references[index]?
    return match place? with
      | some (start, stop) => { start := { whole.start with position := start }, stop := { whole.stop with position := stop } }
      | none => whole
  match passage? with
  | some passage =>
    modify ({ · with tab := .pdf })
    inViewer (Viewer.select passage)
  | none => cause (.notify "Nothing in the PDF comes from this entry.")

/-- Shows in the PDF what the person is at in the source. -/
def showInPdf : Act Workspace Unit := do
  let workspace ← get
  if let (some file, none) := (workspace.source.shown?, workspace.picture) then
    if Highlight.Language.ofPath (workspace.nameOf file.doc) == .bib then showReference file else run .showInPdf

/-! ### Files -/

/-- Files that hold something other than text. -/
def isBinary (name : String) : Bool :=
  let name := name.toLower
  Files.isImage name || [".ttf", ".otf", ".pfb", ".tfm", ".zip", ".gz", ".xlsx", ".docx", ".mp4"].any
    (name.endsWith ·)

/-- Brings the text into view for somebody who goes there right now. -/
def turnToSource : Act Workspace Unit :=
  modify fun workspace => { workspace with files := { workspace.files with focused := none }, tab := .source, rest := none }

/-- Has a file take the place of what is on screen as soon as it is here. If the person `isAsking` for it right now, the keys wait
where its text will be. -/
def expect (next : Arrival) (isAsking : Bool) : Act Workspace Unit := do
  let workspace ← get
  if isAsking || workspace.awaited.isNone then inSource (if workspace.showsText then Source.pause else Source.leave)
  modify ({ · with picture := none, gone := none, awaited := some next })
  if isAsking then
    turnToSource
    cause (.focusUnlessTouch "input")

/-- Asks for the text of the file that comes next. If the person goes on in it where they were the last time, the server first says how it
has changed since. -/
def call : Act Workspace Unit := do
  let { awaited, source, .. } ← get
  if let some next@{ doc, target, newPath := none, .. } := awaited then
    let place? := source.places.find? fun place => place.doc == doc && target.isNone
    let asked := place?.map (·.revision)
    modify ({ · with awaited := some { next with asked, change := none } })
    asked.forM fun revision => cause (.send (.readChanges doc revision))
    cause (.send (.openDoc doc))

/-- Shows a file, and the place in it that is asked for. The keys only go there if the person `isAsking` for it right now. A file that
comes later or on its own leaves them where they are. -/
def showFile (doc : DocId) (target : Option Target := none) (isAsking : Bool := true) : Act Workspace Unit := do
  closeVersions isAsking
  modify fun workspace => { workspace with files := workspace.files.unfold doc, gone := none }
  if isAsking then turnToSource
  let workspace ← get
  if workspace.files.focused.isNone then cause (.reveal (Files.leafName doc))
  if isBinary (workspace.nameOf doc) then
    set { workspace with picture := some doc, awaited := none, source := { workspace.source with left := none } }
  else match workspace.source.file? doc with
    | some file =>
      set { workspace with picture := none, awaited := none }
      let isHere := workspace.current == some doc && !workspace.source.isLeaving
      unless isHere do inSource do
        Source.show_ doc isAsking
        Commenting.askWhenSuggested
      match target with
      | some (.text revision start stop) => run (.goTo revision start stop) isAsking
      | some (.problem problem@{ line := some line, .. }) =>
        let position := match file.notes.find? (·.line == line) with
          | some note => note.position
          | none => file.editor.sheet.buffer.lineStart (line - 1)
        inSource (Source.goTo position problem.passage isAsking)
      | some (.person user) =>
        if let some position := workspace.others.caret? file user then inSource (Source.goToText position position isAsking)
      | _ => if isHere && isAsking then cause (.focusUnlessTouch "input")
    | none =>
      expect { doc, target } isAsking
      call

/-- Shows a file, and the place in it that is asked for. Where a reference comes from is known once its database is here. -/
def openFile (doc : DocId) (target : Option Target := none) (isAsking : Bool := true) : Act Workspace Unit := do
  match target, (← get).source.file? doc with
  | some (.reference quote keys maker revision start stop), some file =>
    match quote.source? file.editor.sheet.buffer.toString keys with
    | some (start, stop) =>
      showFile doc none isAsking
      inSource (Source.goToText start stop isAsking)
    | none => showFile maker (some (.text revision start stop)) isAsking
  | _, _ => showFile doc target isAsking

/-- Goes to a place in a file, unless the file is not in the project. -/
def goTo (doc : DocId) (target : Target) (isAsking : Bool := true) : Act Workspace Unit := do
  if (← get).files.tree.nodes.contains doc then openFile doc (some target) isAsking
  else cause (.notify "That file is not part of this project.")

/-- Shows in the source what is selected in the PDF. A reference leads to its entry in a database. -/
def showInSource (isAsking : Bool) : Act Workspace Unit := do
  let { viewer, source, .. } ← get
  if let some ({ name := doc, revision, .. }, first, last) := viewer.source? then
    match viewer.quote?.bind fun quote => (source.vocabulary.entriesFor? quote).map (quote, ·) with
    | some (quote, database, keys) => openFile database (some (.reference quote keys doc revision first (last + 1))) isAsking
    | none => goTo doc (.text revision first (last + 1)) isAsking

/-- Whether a compile goes on, or will. -/
def isBusy (workspace : Workspace) : Bool := workspace.wantsCompile || workspace.isCompiling

/-- Whether it will be known in a moment where everything in the PDF comes from. -/
def awaitsPlaces (workspace : Workspace) : Bool := workspace.coming == some workspace.viewer.address

/-- Whether it is known where what is selected in the PDF comes from, or will be in a moment. -/
def hasPlace (workspace : Workspace) : Bool := workspace.viewer.knowsSource || workspace.awaitsPlaces

/-- What to tell someone who wants to go from the source to the PDF or back when there is no way. -/
def noWay (workspace : Workspace) : String :=
  if !workspace.viewer.book.sizes.isEmpty then "Compile the project again to go from the source to the PDF or back."
  else if workspace.isBusy then "The PDF is not ready yet."
  else "There is no PDF yet. Compile the project first."

/-- Goes from the source to the PDF or back, as soon as there is a way. -/
def cross (way : Way) (isAsking : Bool := true) : Act Workspace Unit := do
  closeVersions isAsking
  let workspace ← get
  modify ({ · with way := none })
  match way with
  | .toPdf =>
    if workspace.viewer.sources.isSome then showInPdf
    else if workspace.coming.isSome then modify ({ · with way := some way })
    else cause (.notify workspace.noWay)
  | .toSource =>
    if workspace.viewer.knowsSource then showInSource isAsking
    -- The next PDF does not tell where something in this one comes from.
    else if workspace.awaitsPlaces then modify ({ · with way := some way })
    else cause (.notify workspace.noWay)

/-- Whether a file will be on screen before long, although none is now. -/
def isExpecting (workspace : Workspace) : Bool :=
  workspace.awaited.isSome || !workspace.isLoaded || (workspace.gone.isNone && !workspace.looking.isEmpty)

/-- Whether the text area is on the page, which has the keys for a text or waits for one. -/
def hasTextArea (workspace : Workspace) : Bool :=
  workspace.showsText || (workspace.current.isNone && workspace.isExpecting)

/-- When no file is on screen, shows the one that the page before this one had, or the one of the last time, or the main file, or
whichever file there is. If the first of them is gone, the person has to choose. -/
def openSomething : Act Workspace Unit := do
  let { lastDoc, .. } ← get
  modify ({ · with lastDoc := none })
  let workspace ← get
  let isHere := workspace.files.tree.nodes.contains
  if workspace.chosen.isSome || workspace.gone.isSome then return
  if let some { doc, .. } := workspace.source.left then
    if isHere doc then openFile doc none (isAsking := false)
    else set { workspace with gone := some { doc }, source := { workspace.source with left := none } }
  else if let some doc := lastDoc.filter isHere then openFile doc none (isAsking := false)
  else if !workspace.looking.isEmpty then return
  else if let some doc := workspace.files.root <|> (workspace.files.leaves.find? (·.node.kind == .file)).map (·.doc) then
    openFile doc none (isAsking := false)
    modify fun workspace => { workspace with awaited := workspace.awaited.map ({ · with isGuess := true }) }

/-- Does not wait any more for a file that is not coming. The keys were meant for that one, so the text before it does not get them
back. -/
def giveUp : Act Workspace Unit := do
  modify ({ · with awaited := none })
  if let some doc := (← get).source.current then inSource (Source.show_ doc (takesFocus := false))
  cause .closeKeyboard

/-- Takes the name that is in the field. A new file opens, and has the keys from now on. If the person has left the field for somewhere
else, it is only made. -/
def finishNaming (isLeft : Bool) : Act Workspace Unit := do
  let { files := before, .. } ← get
  modify fun workspace => { workspace with files := { before with naming := before.naming.map ({ · with isLeft }) } }
  inFiles (Files.update (.finishNaming isLeft))
  let { files, .. } ← get
  if let some { kind := .file, parent, text, .. } := before.naming then
    if before.made < files.made && !isLeft then
      let newPath := files.pathIn parent text.trimAscii.copy
      expect { doc := s!"{files.session}-{files.made}", newPath } (isAsking := true)

/-- Finds out again which files the document is made of, and in which languages, as soon as someone needs to know. -/
def gather : Act Workspace Unit := modify fun workspace =>
  let { files, source, .. } := workspace
  let (root, paths, indexes) := (files.root, files.listing.paths, source.vocabulary.indexes)
  let index? (doc : DocId) : Option FileIndex := (indexes[doc]?).map (·.index)
  let parts := .mk fun _ => root.elim #[] (Parts.of paths.get · fun doc => (index? doc).getD {})
  let dictionaries := .mk fun _ => Parts.dictionaries paths.get parts.get index?
  { workspace with parts, source := { source with spelling := { source.spelling with dictionaries } } }

def learn (doc : DocId) (text? : Option String) : Act Workspace Unit := do
  modify fun workspace => { workspace with looking := workspace.looking.erase doc, files := workspace.files.learn doc text? }
  gather

/-- Looks into the files that could each be the main one, or `again` into those that it has seen. -/
def look (again : Bool := false) : Act Workspace Unit := do
  let { project, files, source, looking, .. } ← get
  for doc in files.rivals do
    if !looking.contains doc && (again || (files.sources.lookup doc).isNone) then
      match source.file? doc with
      | some file => learn doc (some file.editor.sheet.buffer.toString)
      | none =>
        modify fun workspace => { workspace with looking := doc :: workspace.looking }
        cause (.ask (.readSource project.id doc))

/-- Drops a file that is gone. -/
def forget (doc : DocId) (reason : String) : Act Workspace Unit := do
  if (← get).versions.any (·.doc == doc) then closeVersions (takesFocus := false)
  inSource (Commenting.forget doc reason)
  let workspace ← get
  let source := workspace.source
  if let some file := (source.file? doc).filter (·.backup != .none) then
    cause (.unstore (workspace.editsIn file).key)
  set { workspace with
    source := { source with
      files := source.files.filter (·.doc != doc)
      current := source.current.filter (· != doc) }
    picture := workspace.picture.filter (· != doc) }

/-- Drops all files that are gone since `before`. The person gets back what they wrote in them if the server does not
have it, and is told the reason. If they were at one of those files, the page says who has deleted it, and shows no other one in its
place. What they go on typing is kept as well. -/
def dropGone (before : Workspace) (author : Option UserId := none) (reason : String := "That file has been deleted.") :
    Act Workspace Unit := do
  let { files, source, picture, awaited, .. } ← get
  let isGone (doc : DocId) : Bool := !files.tree.nodes.contains doc
  let before : Workspace := { before with source := { before.source with files := before.source.files.map (·.settled) } }
  for doc in source.files.toList.map (·.doc) ++ picture.toList do
    if isGone doc then forget doc reason
  -- What still has to be made is not gone.
  if awaited.all (·.newPath.isNone) then
    if let some doc := before.chosen.filter isGone then
      inSource Source.leave
      modify ({ · with picture := none, awaited := none, gone := some { doc, path := before.files.tree.path doc, user := author } })
  for edits in before.unsaved do
    if isGone edits.client.doc then cause (.refuse edits reason)
  if before.showsText && before.source.takesText && before.source.frame.focused then
    if let some file := before.source.shown?.filter (isGone ·.doc) then
      modify ({ · with rest := some { edits := before.editsIn file, position := file.editor.selections.main.head, reason } })
      cause (.focus Rest.fieldName)

/-- Shows what is now where the file was that is gone. What the person types was meant for that one, so it does not get into the new
one before they go there. -/
def openSuccessor : Act Workspace Unit := do
  let { gone, files, .. } ← get
  if let some doc := (gone.bind (·.path)).bind files.at? then
    openFile doc none (isAsking := false)
    cause .closeKeyboard

/-! ### What the document says to editors -/

/-- The languages that the document can be in. -/
def languages (workspace : Workspace) : Array (Choice Msg) :=
  let now := workspace.source.checked?.map (·.2)
  Latex.choosable.map fun (name, dictionary) =>
    { name, shortcut := if now == some dictionary then "now" else "", message := .declare (.language dictionary) }

/-- What can compile the document. -/
def compilers (workspace : Workspace) : Array (Choice Msg) :=
  match workspace.files.root with
  | none => #[]
  | some root =>
    let now := (workspace.source.vocabulary.indexes[root]?).map (·.index.program.bind Latex.Engine.named?)
    let choice (name : String) (engine : Option Latex.Engine) : Choice Msg :=
      { name, shortcut := if now == some engine then "now" else "", message := .declare (.engine engine) }
    #[choice "Set the compiler to pdfLaTeX" (some .pdflatex), choice "Set the compiler to XeLaTeX" (some .xelatex),
      choice "Set the compiler to LaTeX" (some .latex), choice "Set the compiler by what the document loads" none]

/-- The file that is to say something to editors. That is the main one, except for the language of a file that says it itself or is
no part of the document. -/
def declaring? (workspace : Workspace) : Declaration → Option DocId
  | .engine _ => workspace.files.root
  | .language _ => do
    let { source, parts, files, .. } := workspace
    let doc ← source.current
    let isAlone := (source.vocabulary.indexes[doc]?).any (·.index.language.isSome) || !parts.get.any (·.1 == doc)
    if isAlone then doc else files.root

/-- Has a file say something to editors. If it is not here yet, this waits for it. -/
def declare (doc : DocId) (declaration : Declaration) : Act Workspace Unit := do
  let workspace ← get
  if (workspace.source.file? doc).isSome then
    set { workspace with undeclared := none }
    inSource do
      Source.declare doc declaration
      -- What is checked follows from what the server finds in the files.
      Source.readIndex
    cause (.notify (declaration.notice (workspace.nameOf doc)))
  else
    set { workspace with undeclared := some (doc, declaration) }
    cause (.send (.openDoc doc))

/-! ### Comments -/

/-- Does what somebody asks for in the list of comments, or starts a comment. While the page loads itself again it does nothing, because
the next one would not have it. -/
def comment (message : Comments.Msg) : Act Workspace Unit := do
  let workspace ← get
  if workspace.canComment && !workspace.source.canWrite then return
  let isStart := message matches .start
  let goesThere := isStart || message matches .visit
  if goesThere then
    closeVersions
    modify ({ · with tab := .source })
  if goesThere && !(← get).showsText then
    cause (.notify (if isStart then "Open a text to comment on it." else "Open a text to see its comments."))
  else inSource (Commenting.update message)

/-! ### Compiling -/

/-- Gives up on the compiles that were asked for. -/
def dropCompiles (workspace : Workspace) : Workspace :=
  let files := workspace.source.files.map ({ · with compiled := none })
  { workspace with
    wantsCompile := false, isCompiling := false, isWaiting := false, installing := none, progress := none
    source := { workspace.source with files } }

/-- Remembers the text of the open files as it is now. What the next compile finds is about its lines. -/
def mark (workspace : Workspace) : Workspace :=
  let files := workspace.source.files.map fun file => { file with compiled := some (file.editor.sheet.buffer, #[]) }
  { workspace with source := { workspace.source with files } }

/-- Asks for a PDF, which takes the place of every other one that was asked for. -/
def request (message : ClientMessage) : Act Workspace Unit := do
  let { isWaiting, unheard, .. } ← get
  modify fun workspace => { workspace.dropCompiles.mark with isWaiting, isCompiling := true, unheard := unheard + 1 }
  cause (.send message)

/-- Asks for a PDF if one is wanted and can be made now. An edit that is still being held back would be missing from it.
This does not wait for a compile that is running: unless nothing has changed since it started, the server stops it. -/
def sendCompile : Act Workspace Unit := do
  let workspace ← get
  let isHeld := workspace.source.files.any (1 < ·.client.pending.length)
  if workspace.wantsCompile && !isHeld && workspace.looking.isEmpty then
    match workspace.files.root with
    | some root => request (.compile root (some workspace.utcOffset))
    | none => set workspace.dropCompiles

/-- Tells the server whether to compile by itself, and which file is the main one, as soon as that is known. -/
def keepUp : Act Workspace Unit := do
  let { connection, looking, files, follows, followed, utcOffset, .. } ← get
  if connection == .online && looking.isEmpty then
    let root := if follows then files.root else none
    if root != followed then
      modify ({ · with followed := root })
      let message := .follow root (some utcOffset)
      if root.isSome then request message else cause (.send message)

def compile : Act Workspace Unit := do
  closeVersions
  let workspace ← get
  if workspace.connection != .online then
    cause (.notify "You are offline. Compiling has to wait for the connection.")
  else if workspace.files.root.isNone then
    cause (.notify "Add a file that ends in .tex, and it can be compiled.")
  else
    set { workspace with wantsCompile := true, isWaiting := true }
    look (again := true)
    sendCompile

/-- Whether a compile takes long enough to think about stopping it. -/
def isLong (workspace : Workspace) : Bool :=
  workspace.isBusy && (workspace.progress.isSome || workspace.installing.isSome)

/-- What is done to make one of these for a pass. -/
private def workFor (pass : Nat) : Product → String
  | .bibliography => s!"Making the bibliography for pass {pass}…"
  | .index => s!"Sorting the index for pass {pass}…"
  | .glossary => s!"Sorting the glossary for pass {pass}…"
  | .nomenclature => s!"Sorting the nomenclature for pass {pass}…"
  | .labels => "Compiling the documents that this one refers to…"

/-- What the server is doing for the PDF. At first it is called `otherwise`, and then `verb` says what is done to a page.
The last PDF tells how many pages to expect. A compile that nobody has asked for is only worth a word if it takes long. -/
def doing (workspace : Workspace) (verb otherwise : String) : Option String := do
  if let some package := workspace.installing then return s!"Installing {package}…"
  let some { pass, pages, whole, making } := workspace.progress |
    guard workspace.isBusy
    return otherwise
  if let some product := making then return workFor (pass + 1) product
  if pages = 0 then return if pass > 1 then s!"Starting pass {pass}…" else otherwise
  let expected := whole.getD workspace.viewer.book.sizes.size
  let all := if pages ≤ expected then s!" of {expected}" else ""
  let again := if pass > 1 then s!", pass {pass}" else ""
  return s!"{verb} page {pages}{all}{again}…"

def stop : Act Workspace Unit := do
  let { isCompiling, unheard, .. } ← get
  modify (·.dropCompiles)
  if isCompiling then
    modify ({ · with unheard := unheard + 1 })
    cause (.send .stop)

/-- Takes in that there is a newer PDF, whether or not it will be shown. -/
def hear (address : String) : Act Workspace Unit := modify fun workspace =>
  { workspace with fresh := workspace.fresh.hear address workspace.viewer.address }

/-- Whether a PDF that is not on screen is of use. -/
def awaitsPdf (workspace : Workspace) (address : String) : Bool :=
  let { coming, next, fresh, .. } := workspace
  coming == some address || next == some address || fresh.coming.any fun _ page => page.source == address

/-- Has a PDF come, unless it is here or on its way. -/
def obtain (address : String) : Act Workspace Unit := do
  let { project, stock, .. } ← get
  if (stock.lookup address).isNone then
    modify fun workspace => { workspace with stock := (address, none) :: stock.filter (workspace.awaitsPdf ·.1) }
    cause (.ask (.readPdf project.id address))

/-- Fetches the newer pages that somebody can see. -/
def fetchPages : Act Workspace Unit := do
  let { project, fresh, viewer, .. } ← get
  let (fresh, addresses) := fresh.call viewer.isSeen
  modify ({ · with fresh })
  for address in addresses do
    cause (.ask (.readPdf project.id address))
    cause (.ask (.readPlaces project.id address))

/-- Puts the newer pages in place that are here and need not wait for others. -/
def placePages : Act Workspace Unit := do
  let { fresh, viewer, .. } ← get
  let (later, pages) := fresh.ripe viewer.isInView
  let isHolding := !later.held.isEmpty
  modify ({ · with fresh := { later with isHolding } })
  for (index, page) in pages do inViewer (Viewer.renew index page)
  unless pages.isEmpty do pursue
  if isHolding != fresh.isHolding then
    cause (if isHolding then .setAlarm .placePages Alarm.pagePause else .stopAlarm .placePages)

/-- What is at the corner of the view in the PDF, unless that is at its start. -/
def pagePoint? (workspace : Workspace) : Option PagePoint := do
  let { left, top, .. } := workspace.viewer.shown
  guard (0 < left || 0 < top)
  let (page, x, y) ← workspace.viewer.pointAt left top
  return { page, x, y }

/-- Goes on in the PDF where the person was the last time, once there is one and it is known how much room it has. A draft can lack the
page. Then this goes as far as it can, and there once the whole PDF has come. -/
def returnInPdf : Act Workspace Unit := do
  let { lastPoint, viewer, draft, .. } ← get
  let places := viewer.places
  if let (some { page, x, y }, some last) := (lastPoint, places.back?) then
    let { width, height, .. } := viewer.shown
    if width ≤ 0 then return
    unless places.size ≤ page && draft == some viewer.address do modify ({ · with lastPoint := none })
    -- Whoever has been led to something in the PDF meanwhile stays there.
    if viewer.selected.isSome || viewer.picked.isSome then return
    let end_ := Viewer.contentHeight places - height
    let (left, top) := match places[page]? with
      | some place => (place.left + x * viewer.scale, place.top + y * viewer.scale)
      | none => (last.left + x * viewer.scale, end_)
    inViewer (Viewer.moveTo left (min end_ top))

/-- Notes that the person has gone somewhere else in the PDF on their own, while a draft of it lacks the page where they were. -/
def leavePoint (message : Viewer.Msg) : Act Workspace Unit := do
  let { viewer, .. } ← get
  let isTheirs := match message with
    | .scrolled { left, top, .. } => 0 < viewer.shown.width && 1 ≤ (left - viewer.shown.left).abs + (top - viewer.shown.top).abs
    | .focused _ | .hovered _ | .release => false
    | _ => true
  if isTheirs && !viewer.book.sizes.isEmpty then modify ({ · with lastPoint := none })

/-- Keeps the pages as new as they can be. A PDF that has arrived has to wait if it lacks a newer page that somebody can see, because
what they have typed would go away otherwise. -/
def keepPages : Act Workspace Unit := do
  placePages
  fetchPages
  let { project, fresh, viewer, coming, stock, errand, .. } ← get
  if let some (address, book) := coming.bind fun address => ((stock.lookup address).join).map (address, ·) then
    unless fresh.lacks address viewer.isSeen fun page => (viewer.newer[page]?).map (·.pdf) do
      modify fun workspace =>
        let workspace := { workspace with fresh := fresh.settle address }
        { workspace with stock := stock.filter fun (other, _) => other != address && workspace.awaitsPdf other }
      inViewer (Viewer.show_ address book (fresh.since address).contains)
      returnInPdf
      -- An errand that is about the last PDF starts over with this one.
      if errand.any (·.deed matches .showInPdf) then modify ({ · with errand := none, way := some .toPdf })
      cause (.ask (.readPlaces project.id address))
      fetchPages

/-- Fetches a PDF to show it. One that is on its way still comes first, because over a slow connection there might never be
a whole one otherwise. -/
def fetch (address : String) : Act Workspace Unit := do
  let { viewer, coming, .. } ← get
  if coming.isSome then modify ({ · with next := some address })
  else if address != viewer.address then
    modify ({ · with coming := some address })
    obtain address
    keepPages

/-- Goes on with whatever waits for a PDF and its places, now that both are here or will not come. -/
def goOn : Act Workspace Unit := do
  let workspace@{ next, way, .. } ← get
  modify ({ · with coming := none, next := none })
  next.forM fetch
  way.forM (cross · workspace.isAtHand)

/-- Reads a page that is here. If it lacks data, it waits for the PDF that has it. One that cannot be read is left out, because the next
one is not far. -/
def readPage (index : Nat) (page : ComingPage) : Act Workspace Unit := do
  let { viewer, stock, .. } ← get
  let { whole := whole@{ named?, .. }, .. } := viewer
  let books := whole :: stock.filterMap (·.2)
  let stream? (hash : UInt64) : Option ByteArray := books.findSome? (·.stream? hash)
  if let .ok book := Book.read (page.file.getD .empty) viewer.known { index, named?, stream? } then
    if !book.lacksData.get then modify fun workspace => { workspace with fresh := workspace.fresh.hold index page book }
    else if page.source != viewer.address && (stock.lookup page.source).join.isNone then
      modify fun workspace => { workspace with fresh := workspace.fresh.keep index page }
      obtain page.source

/-- Takes in a part of a page that has arrived, and shows the page once all of it is here. `none` gives it up. -/
def takePage (address : String) (add? : ComingPage → Option ComingPage) : Act Workspace Unit := do
  let (fresh, page?) := (← get).fresh.take address add?
  modify ({ · with fresh })
  if let some (index, page) := page? then readPage index page
  keepPages

/-- Takes in a PDF, or a newer page. -/
def takePdf (address : String) (response : Response) : Act Workspace Unit := do
  let { stock, viewer, coming, next, fresh, .. } ← get
  if (stock.lookup address).isNone then
    takePage address fun page => if response.succeeded then some { page with file := some response.body } else none
  else
    let others := stock.filter (·.1 != address)
    let (fresh, waiting) := fresh.release address
    match if response.succeeded then Book.read response.body viewer.known else .error response.reason with
    | .ok book =>
      modify ({ · with fresh, stock := (address, some book) :: others })
      for (index, page) in waiting do readPage index page
      keepPages
    | .error reason =>
      modify ({ · with fresh, stock := others })
      if coming == some address then
        if response.succeeded then inViewer (modify ({ · with complaint := some reason }))
        else if next.isNone then cause (.notify reason)
        goOn
      else keepPages

/-- Takes in where everything in a PDF or on a newer page comes from. -/
def takePlaces (address : String) (response : Response) : Act Workspace Unit := do
  let { coming, viewer, .. } ← get
  let sources := if response.succeeded then Pdf.Sources.decode? response.body else none
  if coming != some address then takePage address fun page => some { page with sources := some sources }
  else
    if viewer.address == address then inViewer (modify ({ · with sources }))
    goOn

/-! ### The server -/

/-- Expects the server to say something before long, now that it has given a sign of life or is about to. -/
def listen : Act Workspace Unit := do
  modify ({ · with isDoubted := false })
  cause (.setAlarm .silence Alarm.quietTime)

def connect : Act Workspace Unit := do
  cause (.stopAlarm .reconnect)
  cause (.openSocket .project)
  listen

/-- The connection is open. -/
def connected : Act Workspace Unit := do
  listen
  cause (.send (.join (← get).project.id))

/-- The connection is lost, and there is another attempt in a while. If that has happened before, this asks who is
signed in, because the server also turns strangers away. -/
def disconnected : Act Workspace Unit := do
  let workspace ← get
  let tries := match workspace.connection with
    | .offline tries => tries + 1
    | _ => 0
  set { workspace.dropCompiles with
    connection := .offline tries, errand := none, undeclared := none, unheard := 0, followed := none, others := #[] }
  storeEdits
  cause (.stopAlarm .silence)
  cause (.setAlarm .reconnect (Alarm.pauseAfter tries))
  if tries > 0 then cause (.ask .readAccount)

/-- Gives the connection up, and does not try again. -/
def hangUp : Act Workspace Unit := do
  cause (.closeSocket .project)
  disconnected
  cause (.stopAlarm .reconnect)

/-- Asks a silent server for a sign of life. If it was asked already, the connection is lost, although the browser does
not know. -/
def doubt : Act Workspace Unit := do
  if (← get).isDoubted then
    cause (.closeSocket .project)
    disconnected
  else
    modify ({ · with isDoubted := true })
    cause (.send .ping)
    cause (.setAlarm .silence Alarm.answerTime)

/-- Asks for what happened to the open files while the connection was gone, and sends again the edits and comments
that may not have arrived. -/
def resume : Act Workspace Unit := do
  call
  let workspace ← get
  for file in workspace.source.files do
    let (file, messages) := file.resume workspace.files.session workspace.project.role
    inSource (modify (·.put file))
    for message in messages do cause (.send message)
    inSource (Commenting.speakAgain file.doc)
  inVersions fun _ => Versions.resume

/-- Takes in what the person may do in the project from now on. The server knew that before this page, which can have sent something
meanwhile that it does not take any more. So the page connects again, and hears everything as this role gets to see it. -/
def takeRole (role : Role) : Act Workspace Unit := do
  let { project, connection, .. } ← get
  if role == project.role then return
  let now := match role with
    | .viewer => "You can only read this project now."
    | .commenter => "You can comment on this project and suggest edits now."
    | .editor => "You can edit this project now."
    | .owner => "You are an owner of this project now."
  cause (.notify now)
  unless role.covers .commenter do returnDrafts now
  let isAboutText := [Role.commenter, .editor].any fun needed => role.covers needed != project.role.covers needed
  let connectsAgain := connection == .online && isAboutText
  if connectsAgain then
    cause (.closeSocket .project)
    disconnected
  modify fun workspace => { workspace with
    project := { project with role }
    files := if role.covers .editor then workspace.files else { workspace.files with naming := none, menu := none } }
  inSource (Commenting.takeRole role)
  if connectsAgain then
    connect
    modify ({ · with connection := .connecting })

/-- Goes on with a file whose edits the page before this one could not send. They are known by its session, and `made`
says what that session has made. -/
def takeUp (edits : Unsent) (made : Nat) : Act Workspace Unit := do
  modify fun workspace => { workspace with files := { workspace.files with session := edits.session, made } }
  inSource do
    Source.open_ edits.client (.ofPath edits.fileName) edits.unsaid (backup := .stored false)
    Source.show_ edits.client.doc (takesFocus := false)

/-- Takes the name of a new session, unless the server may know edits of an open file by the old one. -/
def enter (session : SessionId) : Act Workspace Unit := do
  let workspace ← get
  if workspace.files.session.isEmpty || workspace.source.files.isEmpty then
    set { workspace with files := { workspace.files with session } }

/-- Lets everything else know which files there are. -/
def knowFiles : Act Workspace Unit := do
  modify fun workspace =>
    let { source, files, .. } := workspace
    let vocabulary := { source.vocabulary with paths := files.listing.paths }
    { workspace with source := { source with vocabulary := vocabulary.keep files.tree.nodes.contains } }
  gather

/-- Does what somebody has done to the files. -/
def follow (author : UserId) (change : TreeChange) : Act Workspace Unit := do
  let workspace ← get
  match workspace.files.tree.change change with
  | none =>
    set { workspace with connection := .connecting }
    cause (.send (.join workspace.project.id))
  | some tree =>
    let files := workspace.files.withTree tree
    set { workspace with files := if let .replace old new := change then files.succeed old new else files }
    knowFiles
    cause (.setAlarm .readIndex Alarm.indexPause)
    look
    if (← get).awaited.isNone then keepUp
    match change with
    | .create doc _ =>
      if workspace.awaited.any fun next => next.doc == doc && next.newPath.isSome then openFile doc none (isAsking := false)
    | .delete _ =>
      dropGone workspace author
      let isLost := workspace.gone.isNone && (← get).gone.isSome
      -- Whoever deletes a file from the list goes on with another one, and the keys stay in the list.
      if isLost && author == workspace.user && !workspace.source.frame.focused then
        modify ({ · with gone := none })
        match workspace.source.current.filter tree.nodes.contains with
        | some doc => openFile doc none (isAsking := false)
        | none => openSomething
        cause .closeKeyboard
    | .replace .. => dropGone workspace author "That file has been replaced."
    | _ => pure ()
    openSuccessor

/-- The text of a file has made way for another one that the server has. The person gets back what they had, along with what they go on
typing if they were at it. -/
def replaced (before : Workspace) (edits : Unsent) (position : Nat) : Act Workspace Unit := do
  cause (.refuse edits none)
  let { source, .. } := before
  if before.showsText && source.current == some edits.client.doc && source.takesText && source.frame.focused then
    modify ({ · with rest := some { edits, position, reason := none } })
    cause (.focus Rest.fieldName)

/-- How many words there are in what is on screen, once the server has told what is in the files. -/
def count (workspace : Workspace) : Count :=
  let { source, parts, .. } := workspace
  let { indexes, .. } := source.vocabulary
  let wordsOf (doc : DocId) : WordCount := match source.file? doc with
    | some file => file.editor.shown.lines.words
    | none => (indexes[doc]?).elim {} (·.index.words)
  let shown := (source.shown?.filter fun file => file.editor.sheet.lines.language == .tex).filter fun _ => workspace.picture.isNone
  let selected := shown.bind fun { editor, .. } =>
    let ranges := editor.selections.inOrder.filter (!·.1.isEmpty)
    if ranges.isEmpty then none
    else some (ranges.foldl (fun words (range, _) => words + editor.sheet.wordsIn range.start range.stop) {})
  let parts := parts.get.map (·.1)
  if indexes.isEmpty then {}
  else
    { selected
      file := (shown.filter fun file => parts != #[file.doc]).map (wordsOf ·.doc)
      document := if parts.isEmpty then none else some (parts.foldl (fun words doc => words + wordsOf doc) {})
      isPart := shown.all (parts.contains ·.doc) }

def receive : ServerMessage → Act Workspace Unit
  | .joined user _ => do
    modify ({ · with user, told := {} })
    inMembers Members.refresh
  | .people people => modify fun workspace => { workspace with others := workspace.others.meet workspace.user people }
  | .membersChanged => inMembers Members.refresh
  | .colours colours => modify ({ · with colours := colours.toArray.map fun (user, colour) => Palette.give user colour })
  | .session session => enter session
  | .tree nodes => do
    if let some tree := FileTree.ofList nodes then
      let workspace ← get
      set { workspace with
        connection := .online, files := workspace.files.withTree tree, isLoaded := true
        wantsCompile := workspace.report.succeeded.isNone && !workspace.follows }
      dropGone workspace
      resume
      if let some { doc, newPath := some path, .. } := (← get).awaited then
        if tree.nodes.contains doc then openFile doc none (isAsking := false)
        else
          giveUp
          cause (.notify s!"“{path}” has not arrived, because the connection was lost.")
      openSuccessor
      knowFiles
      inSource do
        Source.askAgain
        Source.readIndex
      look
      openSomething
      -- The main file, if someone chose one, comes before the text of the file that opens.
      if (← get).awaited.isNone then
        keepUp
        sendCompile
      if let some { isFinal := true, isLeft, .. } := (← get).files.naming then finishNaming isLeft
  | .treeChanged author change => follow author change
  | .renamed name => modify fun workspace => { workspace with project := { workspace.project with name } }
  | .root doc => do
    let workspace ← get
    if (workspace.files.tree.nodes[doc]?).any (·.kind == .file) then
      set { workspace with files := { workspace.files with chosenRoot := some doc } }
      gather
      if workspace.awaited.any fun next => next.isGuess && next.doc != doc then openFile doc none (isAsking := false)
      if (← get).awaited.isNone then keepUp
  | .installing installing => modify fun workspace =>
      if workspace.unheard > 0 then workspace
      -- That is also how the server says that a compile is over which nobody here has asked for.
      else if installing.isNone && !workspace.isCompiling then { workspace with installing, progress := none }
      else { workspace with installing }
  | .progress progress => modify fun workspace =>
      if workspace.unheard > 0 then workspace else { workspace with progress := some progress }
  | .heard => modify fun workspace => { workspace with unheard := workspace.unheard - 1 }
  | .compiling => modify fun workspace => if workspace.isCompiling then workspace else workspace.mark
  | .pages address isDraft => do
    hear address
    if isDraft then modify ({ · with draft := some address })
    let { unheard, viewer, .. } ← get
    unless unheard > 0 || isDraft && !viewer.book.sizes.isEmpty do fetch address
  | .page pdf number address source => do
    modify fun workspace =>
      { workspace with fresh := workspace.fresh.tell (number - 1) { pdf, address, source } workspace.viewer.address }
    keepPages
  | .commands address => do cause (.ask (.readCommands (← get).project.id address))
  | .index files => do
    inSource (Source.learn files)
    gather
    inSource Source.lookSoon
  | .changes doc since op => do
    match (← get).awaited with
    | some next@{ asked := some revision, .. } =>
      if next.doc == doc && revision == since then
        modify ({ · with awaited := some { next with asked := none, change := some op } })
    | _ => takeChanges doc since op
  | .misspelled dictionary words wrong => inSource (Source.hear dictionary words wrong)
  | .suggestions dictionary word suggestions => inSource (Source.hearSuggestions dictionary word suggestions)
  | .learnedWords words => inSource <| modify fun source =>
      { source with spelling := words.foldl (·.learn ·) { source.spelling with learned := {} } }
  | .comments areAll news => inSource (Commenting.hear areAll news)
  | .marks doc revision marks => inSource do
    Commenting.place doc revision marks
    Source.catchUp doc
  | .settled deed refusal => inSource (Commenting.settle deed refusal)
  | .pong | .outdated => pure ()
  | .role role => takeRole role
  | .refused doc reason => modify fun workspace => match workspace.source.file? doc with
    | some file => { workspace with source := workspace.source.put { file with refusal := some reason } }
    | none => workspace
  | .postponed doc => putOff doc
  | .differs doc => do
    -- For each message that was on its way, the server says it once more.
    if let some file := ((← get).source.file? doc).filter (!·.differs) then
      modify fun workspace => { workspace with source := workspace.source.put { file with differs := true } }
      cause (.send (.openDoc doc))
  | .snapshot doc revision text review => do
    let workspace ← get
    -- A keyboard can still be composing the last word.
    let old? := (workspace.source.file? doc).map (·.settled)
    let change := (workspace.awaited.filter (·.doc == doc)).bind (·.change)
    inSource do
      Source.load doc revision text review (.ofPath (workspace.nameOf doc)) change
      Commenting.askWhenSuggested
      Commenting.speak doc
    storeEdits
    if let some old := old? then
      -- What was said about the text is still here, and goes out or comes back to the person by itself.
      let edits := { workspace.editsIn old with unsaid := [] }
      if old.differs then
        unless edits.client.text.toString == text do replaced workspace edits old.caret.2.1
      else unless edits.isSaid do
        cause <| .refuse edits <| old.refusal.getD <|
          if workspace.canComment then "The server could not take them, so you see the file as it is there."
          else "You can only read that project now, so you see the file as it is on the server."
    modify fun workspace => match workspace.source.file? doc with
      | some file => { workspace with source := workspace.source.put (workspace.noted file) }
      | none => workspace
    -- An edit that the server has not taken did not take the caret along there.
    modify fun workspace => if workspace.told.doc == some doc then { workspace with told := { doc := some doc } } else workspace
    let awaited := workspace.awaited.filter fun next => next.doc == doc && next.newPath.isNone
    if awaited.isSome || workspace.picture == some doc then
      openFile doc (awaited.bind (·.target)) (isAsking := false)
      -- A file that opens after all was not what the server refused.
      if let (none, some (_, reason)) := (awaited, workspace.refusal) then cause (.notify reason)
    inVersionsOf doc fun _ => Versions.outdate
    if let some (undeclared, declaration) := (← get).undeclared then
      if undeclared == doc then declare doc declaration
    keepUp
    sendCompile
  | .accepted doc revision author time => do
    if let some { op, .. } := ((← get).source.file? doc).bind (·.client.pending.head?) then moveCarets doc op author (isOwn := true)
    inSource do
      Source.acknowledge doc revision author time
      Commenting.askWhenSuggested
      Commenting.speak doc
    inVersionsOf doc fun _ => Versions.outdate
    sendCompile
  | .remote doc revision op stamp => do
    let user := (← get).user
    moveCarets doc op stamp.author (isOwn := false)
    inSource do
      Source.receive user doc revision op stamp
      Commenting.askWhenSuggested
    inVersionsOf doc fun _ => Versions.outdate
    if (← get).versions.any (·.doc == doc) && !stamp.effect.isDecision then restored stamp.author
  | .cursor doc user position => modify fun workspace => { workspace with others := workspace.others.place user doc position }
  | .compiled succeeded log address => do
    address.forM hear
    let workspace ← get
    if workspace.unheard > 0 then return
    let report := workspace.report.next succeeded log (workspace.isWaiting && workspace.isCompiling) workspace.files.hasPicture
    let workspace := { workspace with
      report, isCompiling := false, isWaiting := workspace.wantsCompile, installing := none, progress := none }
    set { workspace with source := { workspace.source with
      files := workspace.source.files.map workspace.noted } }
    address.forM fetch
    sendCompile
  | .failed reason => do
    let workspace ← get
    match workspace.awaited with
    -- The server does not know what has changed since the last time, and the text comes right after that.
    | some next@{ asked := some _, .. } => set { workspace with awaited := some { next with asked := none } }
    | some { doc, newPath, .. } =>
      -- A file that is there can still be downloaded, and TeX may be able to read it.
      if newPath.isNone then modify ({ · with awaited := none, picture := some doc, refusal := some (doc, reason) })
      else
        giveUp
        cause (.notify reason)
      keepUp
      sendCompile
    | none =>
      if workspace.versions.any (·.isWaiting) then inVersions fun _ => Versions.complain reason
      else
        modify (·.dropCompiles)
        inSource <| modify fun source => { source with
          files := source.files.map fun file => { file.keepRulings fun _ => false with waitingSteps := 0 } }
        cause (.notify reason)
  | .history doc versions => inVersionsOf doc fun _ => Versions.list versions
  | .revisionText doc revision text => inVersionsOf doc (Versions.take revision text)

/-- Says something about files that go up. A notice takes the place of the one before it, so what was said about the others comes again. -/
private def say (new : List Remark) : Act Workspace Unit := do
  let { arriving, remarks, .. } ← get
  let remarks := remarks ++ new
  modify ({ · with remarks := if arriving.isEmpty then [] else remarks })
  unless new.isEmpty do cause (.notify (Remark.told remarks))

/-- Handles the answer to a request about this project. -/
def answered (request : Request) (response : Response) : Act Workspace Unit := do
  let succeeded := response.succeeded
  let reason := response.reason
  match request with
  | .readPdf _ address => takePdf address response
  | .readPlaces _ address => takePlaces address response
  | .readCommands .. =>
    if let some list := if succeeded then String.fromUTF8? response.body else none then
      inSource <| Source.keepingOffers <| modify fun source =>
        { source with vocabulary := source.vocabulary.withCommands list }
  | .readSource _ doc => do
    learn doc (if succeeded then String.fromUTF8? response.body else none)
    openSomething
    if (← get).awaited.isNone then
      keepUp
      sendCompile
  | .readMembers _ | .setRole .. | .removeMember .. | .readLinks _ | .makeLink .. | .removeLink .. =>
    inMembers (Members.answered request response)
  | .upload _ _ file | .replace _ _ file => do
    let workspace ← get
    let news : Option (DocId × Option String) := if request matches .replace .. then response.content else none
    let remark := if succeeded then (news.bind (·.2)).map ({ words := · }) else some { name := file.name, words := reason }
    set { workspace with arriving := workspace.arriving.filter (·.2.id != file.id) }
    say remark.toList
  | .start .. => do
    modify ({ · with isStarting := false })
    match (response.content : Option DocId) with
    | some doc =>
      modify ({ · with wantsCompile := true, isWaiting := true })
      if (← get).chosen.isNone then openFile doc none (isAsking := (← get).closing?.isNone)
    | none => cause (.notify reason)
  | _ => pure ()

/-! ### Files that someone brings -/

/-- Sends a file to the server, for a folder or in the place of the file that has its name there. -/
def bring (parent : Option DocId) (file : File) (old : Option DocId := none) : Act Workspace Unit := do
  let { project, arriving, .. } ← get
  modify ({ · with arriving := arriving ++ [(parent, file)] })
  cause (.ask (old.elim (.upload project.id parent file) (.replace project.id · file)))

/-- Uploads what someone has brought, and asks first about files whose paths are taken. The ones that are too large are left out. -/
private def takeIn (haul : Haul) : Act Workspace Unit := do
  let { parent, found, unread, .. } := haul
  let files := (← get).files
  let (tooLarge, found) := found.partition (Files.largestFile < ·.size)
  for file in tooLarge do cause (.forgetFile file.id)
  let taken := files.byPath
  let (clashing, free) := found.partition fun file => taken.contains (files.pathIn parent file.name)
  for file in free do bring parent file
  unless clashing.isEmpty do inFiles (Files.update (.askToReplace parent clashing))
  let isLeft (names : Array String) (reason : String) : List Remark := (Remark.leftOut names.toList reason).toList
  say (isLeft (tooLarge.map (·.name)) "a file can have up to 64 MB" ++ isLeft unread "the browser cannot read that")

/-- Does something with what someone has brought. It goes up when nothing in it is left to be read. -/
private def goThrough (haul : Haul) (action : Act Haul Unit) : Act Workspace Unit := do
  let run (haul : Haul) (action : Act Haul Unit) : Act Workspace Haul := do
    let ((_, haul), effects) := action haul #[]
    effects.forM cause
    return haul
  let haul ← run haul action
  if haul.isTooMuch then
    discard <| run haul haul.drop
    cause (.notify s!"Nothing was uploaded, because these are more than {Haul.most} files and folders.")
  else if haul.isDone then takeIn haul
  else modify fun workspace => { workspace with hauls := haul :: workspace.hauls }

/-- Uploads files, and folders with all that is in them. -/
def upload (parent : Option DocId) (picked : Array File) : Act Workspace Unit := do
  if picked.isEmpty then return
  if (← get).connection matches .offline _ then
    for file in picked do cause (.forgetFile file.id)
    cause (.notify offlineFiles)
  else goThrough { parent } (Haul.add picked)

/-- Takes in what the browser has found in a folder that someone has brought. -/
def unfold (folder : FileId) (inside : Array File) (unread : Array String) : Act Workspace Unit := do
  match (← get).hauls.partition fun haul => (haul.reading.lookup folder).isSome with
  | (haul :: _, others) => do
    modify ({ · with hauls := others })
    goThrough haul (Haul.unfold folder inside unread)
  | ([], _) => for file in inside do cause (.forgetFile file.id)

/-- Shows pictures of the project in the source, below the line at `position` or else below the one with the caret. -/
def showPictures (paths : List String) (position : Option Nat) : Act Workspace Unit := do
  inSource (Source.showPictures paths position)
  let { source, files, .. } ← get
  if source.vocabulary.compiled.isSome && files.root != source.current then
    if let some root := files.root.bind files.tree.path then
      for package in Figure.packagesFor paths source.vocabulary.mayLack do
        cause (.notify s!"LaTeX needs the package {package} to show this. Add \\usepackage\{{package}} to {root}.")

/-- Uploads files that were put into the source. The pictures among them get names that are free, and show there. -/
def illustrate (added : Array File) (position : Option Nat) : Act Workspace Unit := do
  let { connection, files, source, .. } ← get
  if connection != .online || !source.takesText then
    for file in added do cause (.forgetFile file.id)
    if source.takesText then cause (.notify offlineFiles)
    return
  let (pictures, others) := added.partition fun file => Figure.canShow file.name && !file.isFolder && file.size ≤ Files.largestFile
  let folder := Figure.folder files.tree
  let names ← pictures.mapM fun picture => do
    let { arriving, .. } ← get
    let name := Figure.nameFor picture.name fun name =>
      files.tree.nodes.taken "" folder name || arriving.any fun (parent, file) => parent == folder && file.name == name
    bring folder { picture with name }
    return files.pathIn folder name
  unless names.isEmpty do showPictures names.toList position
  upload none others

/-- Whether something that is pasted stands for files. A file manager gives their names as the text, while a spreadsheet gives a
picture along with a text of its own. -/
private def areFiles (text : String) (files : Array File) : Bool :=
  !files.isEmpty && (text.splitToList fun c => c == '\n' || c == '\r').all fun line =>
    line.trimAscii.isEmpty || files.any fun file => line.trimAscii.endsWith file.name

/-! ### What the person does -/

/-- Everything the palette offers. -/
def choices (workspace : Workspace) : Array (Choice Msg) :=
  let isMac := workspace.source.isMac
  let key (keys : String) (shift alt : Bool := false) : String := Keys.written isMac keys shift alt
  let files := workspace.files.listing.paths.get.map fun (doc, path) =>
    let (folder, name) := Files.splitPath path
    ({ name, folder, message := .files (.choose doc) } : Choice Msg)
  let stopping : Array (Choice Msg) := if workspace.isBusy then #[{ name := "Stop compiling", message := .stop }] else #[]
  let following := if workspace.follows then "Compile only when I ask" else "Compile while I write"
  let counting : Array (Choice Msg) := if workspace.count.summary?.isSome
    then #[{ name := "Show or hide the word count", message := .toggleCount }] else #[]
  let always : Array (Choice Msg) := #[
    { name := "Compile", shortcut := key "⏎", message := .compile }] ++ stopping ++ #[
    { name := following, message := .toggleFollowing },
    { name := "Find in this file", shortcut := key "F", message := .find (.open_ false) },
    { name := "Show or hide the files", shortcut := key "\\", message := .toggleSide },
    { name := "Show or hide the problems", message := .report .toggle }] ++ counting ++ #[
    { name := "Earlier versions of this file", message := .openVersions },
    { name := "Find in the PDF", message := .viewer (.find .open_) },
    { name := "Fit the PDF to its width", message := .viewer .fit },
    { name := "Show this place in the PDF", shortcut := key "⏎" (shift := true), message := .showInPdf },
    { name := "Show this place in the source", message := .showInSource },
    { name := "Share, and see the people in this project", message := .share },
    { name := "Use Git", message := .showGit true }]
  let commenting : Array (Choice Msg) := if workspace.canComment then #[
      { name := "Comment on what is selected", shortcut := key "M" (alt := true), message := .comments .start },
      { name := "Go to the comments", message := .comments .visit },
      { name := "Show or hide the comments", message := .comments .toggle }]
    else #[]
  let { suggests, comments, .. } := workspace.source
  let suggested := (workspace.source.shown?.filter fun _ => workspace.showsText).elim 0 (·.comments.suggestions)
  let suggesting : Array (Choice Msg) :=
    let switch : Array (Choice Msg) := if !workspace.canEdit then #[]
      else #[{ name := if suggests then "Edit instead of suggesting changes" else "Suggest changes instead of editing",
               message := .suggest (!suggests) }]
    let accept : Array (Choice Msg) := if !workspace.canEdit then #[] else #[
      { name := "Accept the suggestion here", shortcut := key "⏎" (alt := true), message := .comments (.decideHere true) },
      { name := "Accept all suggestions in this file", message := .comments (.decideAll none true) }]
    let reject : Array (Choice Msg) :=
      let (one, all, whose) := if workspace.canEdit then ("Reject the suggestion here", "Reject all suggestions in this file", none)
        else ("Take back my suggestion here", "Take back all my suggestions in this file", some comments.user)
      #[{ name := one, shortcut := key "⏎" (shift := true) (alt := true), message := .comments (.decideHere false) },
        { name := all, message := .comments (.decideAll whose false) }]
    switch ++ if workspace.canComment && 0 < suggested then accept ++ reject else #[]
  let isChecked := workspace.source.spelling.isOn
  let correcting : Array (Choice Msg) := match workspace.source.checked? with
    | some (_, dictionary) => #[
        { name := "Next misspelled word", shortcut := if isMac then key ";" else "F7", message := .correctNext },
        { name := "Spelling language", folder := Latex.nameOf dictionary, message := .openLanguages }]
    | none => #[]
  let editing : Array (Choice Msg) := if workspace.canEdit then workspace.compilers ++ correcting ++ #[
      { name := if isChecked then "Stop checking the spelling" else "Check the spelling", message := .toggleSpelling },
      { name := "This project's dictionary", message := .showDictionary true },
      { name := "Find and replace", message := .find (.open_ true) },
      { name := "New file", message := .files (.startNew .file none) },
      { name := "New folder", message := .files (.startNew .folder none) }] ++
        match workspace.source.current with
        | some doc =>
          if (workspace.nameOf doc).toLower.endsWith ".tex" && workspace.files.root != some doc then
            #[{ name := "Make this the main file", message := .files (.makeRoot doc) }]
          else #[]
        | none => #[]
    else #[]
  files ++ always ++ commenting ++ suggesting ++ editing

/-- Shortcuts that work wherever the focus is. `isNarrow` tells whether the window has room for only one part. -/
def shortcut (workspace : Workspace) (isNarrow : Bool) (key : Key) : Option Msg :=
  let isMac := workspace.source.isMac
  let { shift, alt, .. } := key.modifiers
  let { viewer, source, .. } := workspace
  let inPdf (message : Viewer.Msg) : Option Msg := if viewer.isFocused then some (.viewer message) else none
  let isPdf := viewer.isFocused || viewer.search.any (·.isFocused) || (isNarrow && workspace.tab == .pdf)
  let isLog := workspace.report.isFocused
  -- Beside the versions there is no text to search, and the browser can search the comparison.
  let findInSource (message : Finder.Msg) : Option Msg := if workspace.versions.isSome then none else some (.find message)
  let findInPdf (message : Search.Msg) : Option Msg := some (.viewer (.find message))
  let findInLog (message : Search.Msg) : Option Msg := some (.report (.find message))
  let find (replacing : Bool) : Option Msg :=
    if isLog then findInLog .open_ else if isPdf then findInPdf .open_ else findInSource (.open_ replacing)
  let goOn (back : Bool) : Option Msg :=
    if isLog then findInLog (if back then .previous else .next)
    else if isPdf || (source.finder.isNone && viewer.search.isSome) then findInPdf (if back then .previous else .next)
    else findInSource (if back then .previous else .next)
  let comment : Option Msg := if workspace.canComment then some (.comments .start) else none
  let decide (isAccepted : Bool) : Option Msg :=
    if workspace.canComment && workspace.showsText then some (.comments (.decideHere isAccepted)) else none
  let correct : Option Msg := if source.canWrite && source.spelling.isOn then some .correctNext else none
  if key.composing then none
  else if let some isAccepted := Keys.decides? isMac key then decide isAccepted
  else if Keys.isMain isMac key.modifiers then
    match key.key.toLower, shift, alt with
    | "enter", false, false | "s", false, false => some .compile
    | "enter", true, false => some (if isPdf then .showInSource else .showInPdf)
    | "k", false, false | "p", false, false => some .openChooser
    | "f", false, false => find false
    | "ƒ", _, true | "f", _, true => find true
    | "h", false, false => if isMac then none else find true
    | "m", false, true => comment
    -- A Mac names what the key types with Option. Elsewhere this is how some keyboards type it.
    | "µ", false, true => if isMac then comment else none
    -- Every program on a Mac checks the spelling with this, since F7 is for music there. Some keyboards have it above the comma.
    | ";", _, false => if isMac then correct else none
    | "g", _, false => goOn shift
    | "\\", false, false => some .toggleSide
    | "c", false, false => if viewer.passage?.isSome then inPdf .copy else none
    | "a", false, false => inPdf .selectAll
    | _, _, _ => none
  else match key.key with
    | "F3" => goOn shift
    | "F7" => correct
    | "Escape" => workspace.closing? <|>
      if isLog && workspace.report.search.isSome then findInLog .close
      else if viewer.isFocused && (viewer.passage?.isSome || viewer.picked.isSome) then some (.viewer .unselect)
      else if isPdf && viewer.search.isSome then findInPdf .close
      else if workspace.versions.isSome then some (.versions .close)
      else if source.finder.isSome then some (.find .close)
      else if viewer.search.isSome then findInPdf .close
      else if workspace.showsCount then some .toggleCount
      else none
    | _ => none

/-- How wide the list of comments is. -/
def commentsWidth : Float := 288

/-- Moves the divider that is held to where the pointer is. `width` is that of the window. -/
def moveDivider (workspace : Workspace) (x width : Float) : Workspace :=
  -- Buttons for fingers need more room.
  let least := if workspace.source.isTouch then 240 else 160
  match workspace.held with
  | none => workspace
  | some .side => { workspace with sideWidth := max least (min x (width / 2)) }
  | some .middle =>
    let side := (if workspace.showsSide then workspace.sideWidth else 0) +
      if workspace.listsComments then commentsWidth else 0
    let room := max 1 (width - side)
    { workspace with share := max (least / room) (min ((x - side) / room) (1 - least / room)) }

/-- Opens or closes the panel, or shows something else in it. TeX's log gets the keyboard, and what had it before gets it back. -/
def updateReport (message : Report.Msg) : Act Workspace Unit := do
  let workspace@{ report := old, .. } ← get
  let report := old.update message
  -- The panel is under the source.
  let tab := if report.isOpen && !old.isOpen then .source else workspace.tab
  set { workspace with report, tab }
  if report.hasLog then cause (.focusUnlessTouch LogSearch.logName)
  else if old.isFocused || old.isOpen && !report.isOpen then cause (.returnFocus "input")
  -- Outside of the panel, Escape would close something else.
  if message matches .leave then cause .stopPropagation

/-- `width` is that of the window. -/
partial def update (width : Float) (message : Msg) : Act Workspace Unit := do
  -- Whoever goes somewhere else is not led away from there by something that has arrived late.
  if message matches .editor (.press _) | .viewer (.press _) | .files (.choose _) | .report (.choose _) | .comments (.choose _) |
      .visit _ then
    modify ({ · with errand := none, way := none })
  match message with
  | .files (.choose doc) => openFile doc
  | .visit user => do
    if let some doc := ((← get).others.find? (·.user == user)).bind (·.presence.doc) then goTo doc (.person user)
  | .files (.press doc key) => do
    if key.key == "Enter" || key.key == " " then
      cause .preventDefault
      let isFolder := ((← get).files.tree.nodes[doc]?).any (·.kind == .folder)
      update width (.files (if isFolder then .toggle doc else .choose doc))
    else inFiles (Files.press doc key)
  | .files (.upload parent picked) => do
    inFiles (Files.update (.upload parent picked))
    upload parent picked
  | .files (.drop folder dropped) => do
    inFiles (Files.update (.drop folder dropped))
    upload folder dropped
  | .files .replace => do
    let workspace ← get
    if workspace.connection != .online then cause (.notify offlineFiles)
    else if let some (parent, clashing) := workspace.files.clashing then
      inFiles (Files.update .replace)
      let files := workspace.files
      let taken := files.byPath
      for file in clashing do bring parent file taken[files.pathIn parent file.name]?
  | .files (.finishNaming isLeft) => finishNaming isLeft
  | .files message => do
    -- The field for the name has to be in view, wherever the new file was asked for.
    if message matches .startNew .. then modify ({ · with showsSide := true, tab := .files })
    inFiles (Files.update message)
  | .editor event@(.paste text added) => do
    if areFiles text added then
      cause .preventDefault
      illustrate added none
    else
      for file in added do cause (.forgetFile file.id)
      inSource (Source.handle event)
    sendCompile
  | .editor (.drop pointer text added) => do
    let { source, files, .. } ← get
    let position := source.positionOf? pointer
    unmarkTargets
    inFiles (Files.update .leave)
    -- The text beside a file only says where it comes from.
    inSource (Source.handle (.drop pointer (if added.isEmpty then text else "") added))
    if let some path := files.dragged.bind files.tree.path then
      if Figure.canShow path then showPictures [path] position
    else unless added.isEmpty do illustrate added position
    sendCompile
  | .editor event => do
    let { source, connection, .. } ← get
    -- If the page gets too narrow for more than one part, it is to be the one that somebody was at.
    if event matches .key _ | .press _ | .touch _ then
      modify fun workspace => { workspace with showsSide := workspace.showsSide || workspace.tab == .files, tab := .source }
    inSource (Source.handle event)
    if source.picksWord event && connection == .online then inSource Source.correctSelection
    if (← get).source.isForeign then
      inSource (modify ({ · with isForeign := false }))
      update width .openLanguages
    sendCompile
  | .find message => do
    closeVersions
    if message matches .open_ _ then modify ({ · with tab := .source })
    inSource (Source.find message)
  | .report (.choose { page := some page, .. }) => do
    closeVersions
    modify ({ · with tab := .pdf })
    update width (.viewer (.goTo (page - 1) 0))
  | .report (.choose problem) => do goTo (((← get).fileOf problem).getD "") (.problem problem)
  | .report (.find message) => within (·.report) ({ · with report := · }) (Report.find message)
  | .report message => updateReport message
  | .viewer message => do
    let workspace ← get
    if message matches .find .open_ then modify ({ · with tab := .pdf })
    leavePoint message
    inViewer (Viewer.update message)
    if workspace.viewer.shown.width ≤ 0 then returnInPdf
    keepPages
    if message matches .release && workspace.viewer.isDoubleClick && workspace.hasPlace then cross .toSource
  | .members .close => do
    modify ({ · with members := none })
    cause (.focusUnlessTouch "input")
  | .members message => inMembers (Members.update message)
  | .chooser message => do
    -- What the key opens can have the focus by the time the browser makes a click of it.
    unless message matches .type _ do cause .preventDefault
    let workspace ← get
    if let some chooser := workspace.chooser then
      let find := fun query =>
        Chooser.matching query (if workspace.choosesLanguage then workspace.languages else workspace.choices)
      let (chooser, accepted) := chooser.update find message
      set { workspace with chooser }
      cause (match chooser with | some _ => .reveal "chosen" | none => .focusUnlessTouch "input")
      if let some accepted := accepted then update width accepted
  | .openVersions => openVersions
  | .versions .close => closeVersions
  | .versions message => inVersions fun _ => Versions.update message
  | .comments (.openFile doc) => openFile doc
  | .comments .toggle => do
    let workspace ← get
    -- Whoever asks for the list where it cannot show wants to see it.
    let canShow := workspace.showsText && (workspace.tab == .source || Style.narrow.toFloat < width)
    comment (if canShow then .toggle else .visit)
  | .comments message => comment message
  | .start => do
    let { project, user, isStarting, .. } ← get
    unless isStarting do
      modify ({ · with isStarting := true })
      cause (.ask (.start project.id (Starter.document project.name user)))
  | .compile => compile
  | .stop => stop
  | .toggleFollowing => do
    modify fun workspace => { workspace with follows := !workspace.follows }
    keepUp
  | .suggest suggests => do
    if (← get).canEdit then inSource do
      Source.act (·.commit)
      modify ({ · with suggests })
    cause (.focusUnlessTouch "input")
  | .toggleSpelling => inSource Source.toggleSpelling
  | .correctNext => do
    if (← get).connection != .online then cause (.notify offlineWords)
    else
      closeVersions
      modify ({ · with tab := .source })
      inSource Source.correctNext
      cause (.focusUnlessTouch "input")
  | .showDictionary shows => do
    modify ({ · with showsDictionary := shows })
    cause (if shows then .focus "answer" else .focusUnlessTouch "input")
  | .unlearn word => inSource (cause (.send (.learnWord word false)))
  | .openLanguages => do
    modify fun workspace =>
      let found := workspace.languages
      let index := (found.findIdx? (!·.shortcut.isEmpty)).getD 0
      { workspace with
        chooser := some { prompt := "Choose the language of the document", index, found }, choosesLanguage := true }
    cause (.focus "palette")
    cause (.reveal "chosen")
  | .declare declaration => do
    let workspace ← get
    if workspace.connection != .online then cause (.notify offlineWords)
    else if let some doc := workspace.declaring? declaration then declare doc declaration
  | .share => do
    let { project, origin, .. } ← get
    modify ({ · with members := some { project := project.id, origin }, chooser := none })
    cause (.ask (.readMembers project.id))
    if project.role == .owner then cause (.ask (.readLinks project.id))
    cause (.focusUnlessTouch "member name")
  | .showGit true => do
    modify ({ · with showsGit := true, chooser := none })
    cause (.focus Cloning.fieldName)
    cause (.select Cloning.fieldName 0 (← get).gitCommand.length)
  | .showGit false => do
    modify ({ · with showsGit := false })
    cause (.focusUnlessTouch "input")
  | .copyGitCommand => do
    cause (.copy (← get).gitCommand)
    cause (.notify "The command is copied.")
  | .explainMissing => cause (.notify Unsent.newerWords)
  | .writeOn text => do
    if let some { edits, position, reason } := (← get).rest then
      let edits := edits.writeOn position text
      unless text.trimAscii.isEmpty do cause (.refuse edits reason (goesOn := true))
  | .endWriting => modify ({ · with rest := none })
  | .openChooser => do
    modify fun workspace => { workspace with chooser := some { found := workspace.choices }, choosesLanguage := false }
    cause (.focus "palette")
  | .toggleSide => modify fun workspace =>
      if workspace.tab == .files then { workspace with showsSide := false, tab := .source }
      else { workspace with showsSide := !workspace.showsSide }
  | .toggleCount => do
    let isNew := !(← get).showsCount
    modify ({ · with showsCount := isNew })
    if isNew then
      closeVersions
      modify ({ · with tab := .source })
      -- Others may have written something in files that are not open here.
      inSource Source.readIndex
  | .goToLine line => do
    closeVersions
    modify ({ · with tab := .source })
    if let some file := (← get).source.shown? then
      inSource (Source.goTo (file.editor.sheet.buffer.lineStart line))
  | .showInPdf => cross .toPdf
  | .showInSource => cross .toSource
  | .scrollOutline view => modify ({ · with outlineReel := .ofView view })
  | .keepFocus => cause .preventDefault
  | .hold divider pointer => do
    cause .preventDefault
    cause (.capture (if divider == .side then "side divider" else "middle divider") pointer.id)
    modify ({ · with held := some divider })
  | .drag pointer => modify (·.moveDivider pointer.x width)
  | .release => modify ({ · with held := none })
  | .showTab tab => do
    if tab == .pdf then closeVersions
    modify ({ · with tab })
  | .reconnect => do
    connect
    cause (.focusUnlessTouch "input")
  | .key key => do
    if let some message := (← get).shortcut (width ≤ Style.narrow.toFloat) key then
      cause .preventDefault
      update width message

end Workspace

end Web
