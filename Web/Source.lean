import Web.CompletionView
import Web.Correction
import Web.Declaration
import Web.Effect
import Web.Figure
import Web.Finder
import Web.Keys
import Web.OpenFile
import Web.Spelling

/-! The files that are open for editing, and the one that is on screen. -/

namespace Web

open Collab

/-- Where someone wants to go on to the next misspelled word. -/
structure Seeking where
  /-- The word ends here or later. -/
  position : Nat
  /-- The beat of the editor at that time. When it has gone on, nobody waits for this any more. -/
  beat : Nat
deriving Inhabited

structure Source where
  files : Array OpenFile := #[]
  current : Option DocId := none
  /-- Whether another file is about to take the place of the text on screen. Until it does, nobody can write in this one. -/
  isLeaving : Bool := false
  /-- The file that the page before this one had on screen, until it is open here. -/
  left : Option Spot := none
  /-- Where the person was in files that have not been open since they opened the project. -/
  places : List LastPlace := []
  frame : Frame := {}
  /-- What the hidden text area holds. -/
  window : InputWindow := {}
  finder : Option Finder := none
  /-- Whether the person can write in the text, if only to suggest something. -/
  canWrite : Bool := true
  /-- Whether what they write is only suggested. -/
  suggests : Bool := false
  /-- A name for whatever they say or suggest next. Nothing else has it. -/
  newName : String := ""
  /-- Whether the server hears what they do. -/
  isOnline : Bool := true
  isMac : Bool := false
  /-- Whether people mostly point with a finger. -/
  isTouch : Bool := false
  /-- Where the pointer is in the view while it drags. -/
  pointer : Option (Float × Float) := none
  /-- The last finger on the text. -/
  finger : Fingertip := {}
  /-- The end of the line that something is being dragged over. -/
  landing : Option Nat := none
  /-- What can be offered while someone types. -/
  vocabulary : Vocabulary := .start
  /-- What was offered last. It counts as long as the caret is where it was then. -/
  completion : Option Completion := none
  spelling : Spelling := {}
  correction : Option Correction := none
  /-- A search for the next misspelled word that waits until the server has said more. -/
  seeking : Option Seeking := none
  /-- Whether the person has just said that the language is another one. -/
  isForeign : Bool := false
  comments : Comments := {}
deriving Inhabited

inductive Finder.Msg where
  | open_ (replacing : Bool)
  | close
  | ask (change : Question.Change)
  | typeReplacement (text : String)
  | toggleReplacing
  | next
  | previous
  | replace
  | replaceAll
deriving Repr, Inhabited

/-- Lays both the document and the text being composed out for another width. -/
def Editor.rewrap (editor : Editor) (columns : Nat) : Editor :=
  { editor with
    sheet := editor.sheet.rewrap columns
    composition := editor.composition.map fun composition =>
      { composition with sheet := composition.sheet.rewrap columns } }

/-- Makes several changes as one step to undo. Each of them is a suggestion of its own. -/
def Editor.replace (editor : Editor) (changes : Array Change) : Editor × Submission :=
  editor.edit changes .whole (joins := false) (areApart := true) fun op => editor.selections.map fun selection =>
    { anchor := shift op selection.anchor .after, head := shift op selection.head .after }

namespace Source

def file? (source : Source) (doc : DocId) : Option OpenFile :=
  source.files.find? (·.doc == doc)

def shown? (source : Source) : Option OpenFile :=
  source.current.bind source.file?

/-- A comment after what the person has just done with it. -/
def comment? (source : Source) (id : CommentId) : Option Comment :=
  let { all, user, .. } := source.comments
  match source.files.find? (·.comments.unsaid.any (·.comment == id)) with
  | some file => file.comments.now? user id all[id]?
  | none => all[id]?

/-- Whether something that the server has not confirmed yet has this name, or one that starts with it. -/
def uses (source : Source) (name : String) : Bool :=
  let isIt : Manner → Bool | .suggest other .. => other == name || other.startsWith s!"{name}-" | .edit _ => false
  source.files.any fun { client, comments, .. } => comments.unsaid.any (·.id == name) || client.pending.any (isIt ·.manner)

/-- Whether an input method is at work in the text. -/
def isComposing (source : Source) : Bool := source.shown?.any (·.editor.composition.isSome)

/-- Whether the server lets the person say this. Their role can have changed since they did it. -/
def maySend (source : Source) (message : ClientMessage) : Bool :=
  let { role, user, .. } := source.comments
  role.covers (message.needs user)

/-- Whether a message is about a text of which the server has another one. It would take that for something about its own. -/
def isAstray (source : Source) (message : ClientMessage) : Bool :=
  (message.touched?.bind source.file?).any (·.differs)

/-- Whether what the person types gets into the text on screen. -/
def takesText (source : Source) : Bool :=
  source.canWrite && !source.isLeaving && !source.shown?.any (·.lacksReview)

def offlineDecisions : String := "You are offline. Suggestions can be accepted or rejected once you are back."

def put (source : Source) (file : OpenFile) : Source :=
  match source.files.findIdx? (·.doc == file.doc) with
  | some index => { source with files := source.files.set! index file }
  | none => { source with files := source.files.push file }

def scrollTo (top : Float) : Act Source Unit := do
  modify fun source => { source with frame := { source.frame with top } }
  cause (.scroll "scroller" 0 top)

/-- Scrolls as little as it takes to show a row with some room around it, or puts it near the middle
of the view if it is outside. -/
def reveal (row : Nat) (centered : Bool := false) : Act Source Unit := do
  let frame := (← get).frame
  let height := Frame.rowHeight.toFloat
  let start := row.toFloat * height
  let room := min (2 * height) (frame.height / 4)
  let isAbove := start - room < frame.top
  let isBelow := start + height + room > frame.top + frame.height
  if isAbove || isBelow then
    let top := max 0 <| if centered then start - frame.height / 3
      else if isAbove then start - room
      else start + height + room - frame.height
    if top != frame.top then scrollTo top

def revealCaret : Act Source Unit := do
  if let some file := (← get).shown? then
    reveal file.editor.caretPlace.row

/-- Whether the caret is in view. -/
def showsCaret (source : Source) : Bool := source.shown?.any fun { editor, .. } =>
  let height := Frame.rowHeight.toFloat
  let start := editor.caretPlace.row.toFloat * height
  source.frame.top ≤ start && start + height ≤ source.frame.top + source.frame.height

/-- Makes the text area hold what surrounds the caret, unless an input method is at work in it. Without the focus nothing is
selected there, because Safari would move the focus to it. That is done once it comes. -/
def syncInput (always : Bool := false) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    if file.editor.composition.isNone then
      let window := InputWindow.ofSheet file.editor.sheet file.editor.selections.main
      if always || window != source.window then
        set { source with window }
        if source.frame.focused then cause (.select "input" window.range.1 window.range.2)

/-- Makes a change that may move text up or down, and scrolls along so that what is at the top of the
view stays there. `moved` says where a position in the text before the change is after it. -/
def steadily (moved : Nat → Nat) (change : Act Source Unit) : Act Source Unit := do
  let before ← get
  change
  if before.frame.top > 0 then
    if let some old := before.shown? then
      if let some new := (← get).shown? then
        let row := before.frame.firstRow
        let anchor := old.editor.shown.positionAt row 0
        let anchorRow := (old.editor.shown.place anchor).row
        let now := (new.editor.shown.place (moved anchor)).row
        if now != anchorRow then
          let distance := (now.toFloat - anchorRow.toFloat) * Frame.rowHeight.toFloat
          modify fun source =>
            { source with frame := { source.frame with top := max 0 (source.frame.top + distance) } }
          cause (.scrollBy "scroller" 0 distance)

/-- Wraps the text on screen for the width that there is now. -/
def rewrap : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    let lines := file.editor.sheet.lines
    let columns := source.frame.columns lines.lineCount
    if source.frame.width > 0 && columns != lines.columns then
      set (source.put { file with editor := file.editor.rewrap columns })

/-- Takes over an editor after its text changed by `op`, and lets everything else follow. -/
def settle (file : OpenFile) (editor : Editor) (op : Op) : Act Source Unit := do
  let before := file.editor.sheet.buffer
  modify fun source =>
    let source := source.put { file.follow op with editor }
    if source.current == some file.doc then
      { source with
        finder := source.finder.map (·.follow before editor.sheet.buffer (Change.ofOp op)) }
    else source

/-- The file on screen and its dictionary, if someone wants to see what is misspelled in it. -/
def checked? (source : Source) : Option (OpenFile × String) := do
  guard (source.canWrite && source.spelling.isOn)
  let file ← source.shown?
  return (file, ← source.spelling.dictionaries.get[file.doc]?)

/-- Looks at the words around what is in view before long. Whoever writes on does not put that off. -/
def lookSoon : Act Source Unit := do
  let source ← get
  if !source.spelling.isDue && source.checked?.isSome then
    set { source with spelling := { source.spelling with isDue := true } }
    cause (.setAlarm .checkWords Alarm.wordPause)

/-- Takes over an editor after the person has changed its text, and tells the server. If that is more than a file can have, the text
stays as it was, because the server would not take the edit either. -/
def submit (file : OpenFile) (editor : Editor) (edit : Submission) : Act Source Unit := do
  if let some reason := file.client.draft.excess? edit then
    cause (.notify reason)
    modify (·.put { file with editor := { file.editor with composition := none } })
    return
  cause (.setAlarm .readIndex Alarm.indexPause)
  let some update := file.client.edit edit | return
  let { client, .. } := update
  let isAbout := file.editor.sheet.suggested.isAbout edit.op (.made edit.manner)
  let comments := file.comments.edit edit.op
  settle { file.advance client with comments := if isAbout then comments.know client.review else comments, waitingSteps := 0 }
    (editor.knowAfter file.editor edit.op client.draft) edit.op
  if isAbout then modify fun source => { source with comments := { source.comments with caret := none } }
  if let some message := update.send then cause (.send message)
  -- For edits that are waiting the alarm is set already, and must not come later.
  unless file.isWaiting do cause (.setAlarm .storeEdits Alarm.storePause)

/-- How the person writes in a file. While the server has yet to do what they have decided there, what they suggest is a suggestion of
its own, because it would otherwise be accepted or rejected along with an earlier one. -/
def mannerIn (source : Source) (file : OpenFile) : Manner :=
  if !source.suggests then .edit [] else .suggest source.newName false (if file.rulings.isEmpty then [] else [Review.apart])

/-- Does something in the editor on screen. Someone who may only read can still move around. What was offered goes. -/
def act (change : Editor → Editor × Submission) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    let mustSuggest := !source.comments.role.covers .editor
    let (editor, edit) := change { file.editor with manner := source.mannerIn file, mustSuggest }
    if edit.op.isEmpty then
      set { source.put { file with editor } with completion := none, correction := none }
    else
      unless source.takesText do return
      set { source with completion := none, correction := none }
      submit file editor edit
      rewrap
    syncInput
    if editor.beat != file.editor.beat then revealCaret
    lookSoon

/-- Finds the comment or the suggestion that the caret has come to. -/
def lookAround : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    let { comments, .. } := source
    let caret := some file.caret
    if comments.caret != caret then
      let { selections := { main := { head, isBefore, .. }, .. }, sheet := { suggested, .. }, .. } := file.editor
      let chosen := comments.at? file.comments suggested head isBefore
      let isNew := chosen != comments.chosen
      set { source with comments := { comments with caret, chosen, version := comments.version + if isNew then 1 else 0 } }
      if let (true, some item) := (isNew, chosen) then cause (.reveal item.name)

/-- The same after something around the caret has come or gone. -/
def lookAgain : Act Source Unit := do
  modify fun source => { source with comments := { source.comments with caret := none } }
  lookAround

/-- Takes back what the person suggests themselves. What somebody else suggests to delete of it has to be there first. -/
def withdraw (which : List SuggestionId) : Act Source Unit := do
  let { newName, .. } ← get
  act (·.insist which newName)
  act (·.withdraw which (match which with | [{ name, .. }] => name | _ => newName))

/-! ### Going back -/

/-- Goes one step back, or forward again, if that step is a decision about suggestions, and tells whether it is one. -/
private def reconsider (undoing : Bool) : Act Source Bool := do
  act (·.commit)
  let source ← get
  let some file := source.shown?.bind (·.reconsider? undoing) | return false
  if !source.isOnline then
    cause (.notify offlineDecisions)
    return true
  let (file, messages) := file.tellRulings
  set { source.put file with comments := { source.comments with version := source.comments.version + 1 } }
  for message in messages do cause (.send message)
  syncInput
  revealCaret
  return true

/-- Goes one step back, or forward again. Some steps take several edits, and there are no more of them than `limit`. -/
private def unwind (undoing : Bool) (limit : Nat) : Act Source Unit := do
  let bundle? (source : Source) : Option Nat := source.shown?.bind fun { editor := { history := { undo, redo, .. }, .. }, .. } =>
    History.bundle? (if undoing then undo else redo)
  let bundle := bundle? (← get)
  act (·.perform (if undoing then .undo else .redo))
  if let limit + 1 := limit then
    if bundle.isSome && bundle? (← get) == bundle then unwind undoing limit

/-- The same for any step. If the server still has to take back a decision, everything from before that waits. -/
def step (undoing : Bool) : Act Source Unit := do
  if ← reconsider undoing then return
  let source ← get
  if let some file := source.shown? then
    let { undo, redo, .. } := file.editor.history
    if !undoing || !file.isReopening then unwind undoing (undo.length + redo.length)
    else if source.isOnline then set (source.put { file with waitingSteps := file.waitingSteps + 1 })
    else cause (.notify offlineDecisions)

/-- Goes back as many steps as were waiting for the server, if that is through. -/
private def stepOn (doc : DocId) : Act Source Unit := do
  let source ← get
  if let some file := source.file? doc then
    if 0 < file.waitingSteps && !file.isReopening then
      set (source.put { file with waitingSteps := 0 })
      if source.current == some doc then
        for _ in [0:file.waitingSteps] do step true

/-- Has what the server lacks of a file only suggest something, if the person can change nothing for good any more. An edit that was
for good has not gone out again yet. -/
private def suggestInstead (doc : DocId) : Act Source Unit := do
  let { newName, comments := { role, .. }, .. } ← get
  if let some file := (← get).file? doc then
    let isForGood (edit : Submission) : Bool := !edit.manner.onlySuggests
    let { pending, revision, .. } := file.client
    if role == .commenter && pending.any isForGood then
      let client := file.client.suggesting newName
      modify (·.put { file.advance client with
        editor := file.editor.know client.draft, comments := file.comments.know client.review })
      if let (true, some edit) := (pending.head?.any isForGood, client.pending.sent) then cause (.send (.submit doc revision edit))
      cause (.setAlarm .storeEdits Alarm.storePause)

/-- Takes in that the server has told everything that has happened to a file while the connection was gone, and has it do what it has
not heard of. -/
def catchUp (doc : DocId) : Act Source Unit := do
  suggestInstead doc
  if let some file := (← get).file? doc then
    let (file, messages) := file.clearRulings.tellRulings
    modify (·.put file)
    for message in messages do cause (.send message)
    stepOn doc

/-! ### Spelling -/

/-- Whether someone is still writing a word, which can go on after a hyphen or an apostrophe. `carets` are the byte offsets in its
line where they write. -/
private def isUnfinished (text : String) (carets : Array Nat) (word : Latex.Word) : Bool :=
  carets.any fun caret => word.start < caret &&
    (caret ≤ word.stop || ["-", "'", "’"].contains (Text.between text word.stop caret))

/-- The byte offsets in a line that starts at the position `start` of those carets that are in it. -/
private def caretsIn (carets : Array Nat) (start : Nat) (text : String) : Array Nat :=
  if carets.isEmpty then carets
  else carets.filterMap fun caret =>
    if caret < start then none
    else
      let before := (text.take (caret - start)).copy
      if before.length = caret - start then some before.utf8ByteSize else none

/-- Finds what is misspelled in a line on screen, apart from what someone is still writing. -/
def wrongIn (source : Source) : EditorView.Drawn → Array (Nat × Nat) :=
  match source.checked? with
  | none => fun _ => #[]
  | some ({ editor, .. }, dictionary) =>
    let writing := editor.writing
    fun { start, text, info, .. } =>
      let carets := caretsIn writing start text
      (source.spelling.wrongIn dictionary text info.state).filterMap fun word =>
        if isUnfinished text carets word then none else some (word.start, word.stop)

/-- How many rows beyond each edge of the view are looked at as well, so that whoever scrolls on sees at once what is wrong. -/
private def rowsAhead : Nat := 60

/-- Asks the server for the words around what is in view that nobody has asked for yet. -/
def checkWords : Act Source Unit := do
  modify fun source => { source with spelling := { source.spelling with isDue := false } }
  let source ← get
  if let some ({ editor, .. }, dictionary) := source.checked? then
    let row := source.frame.firstRow
    let lines := EditorView.drawnLines editor.shown (row - rowsAhead) (row + source.frame.rowsInView + rowsAhead)
    let words := lines.flatMap fun { start, text, info, .. } =>
      let carets := caretsIn editor.writing start text
      (Latex.Word.ofLine text info.state dictionary).filter (!isUnfinished text carets ·)
    let (spelling, questions) := source.spelling.ask words
    set { source with spelling }
    for (dictionary, words) in questions do cause (.send (.checkWords dictionary words))

/-- Shows or hides what is misspelled. -/
def toggleSpelling : Act Source Unit := do
  modify fun source => { source with
    spelling := { source.spelling with isOn := !source.spelling.isOn }, correction := none, seeking := none }
  lookSoon

/-- The list at a word that no dictionary has, as long as the person has done nothing since it came up. -/
def correcting? (source : Source) : Option Correction := do
  let { editor, .. } ← source.shown?
  let correction ← source.correction
  let { main, .. } := editor.selections
  guard (editor.beat == correction.beat && editor.sheet.buffer.slice main.start main.stop == correction.source)
  return correction

/-- Whether something can be replaced without leaving a group open. -/
private def isWhole (source : String) : Bool :=
  source.foldl (init := some 0) (fun depth c => match c, depth with
    | '{', _ => depth.map (· + 1)
    | '}', some 0 => none
    | '}', _ => depth.map (· - 1)
    | _, _ => depth) == some 0

/-- Selects a word that no dictionary has, and lists what can be done about it. Its line starts at `start`, and `dictionary` is that
of the file. -/
private def openCorrection (start : Nat) (text dictionary : String) (word : Latex.Word) (learned : Option String) :
    Act Source Unit := do
  let source := Text.between text word.start word.stop
  let first := start + (Text.between text 0 word.start).length
  act fun editor => ({ editor.select (.single { anchor := first, head := first + source.length }) with drag := none }, default)
  if let some { editor, .. } := (← get).shown? then
    let canChange := learned.isNone && isWhole source
    let suggestions := if canChange then none else some []
    let isUsual := word.dictionary == dictionary
    modify ({ · with correction := some { word, source, beat := editor.beat, learned, isUsual, suggestions } })
    if canChange then cause (.send (.suggestWords word.dictionary word.text))

/-- A line, with where it starts and what is open in it. -/
private def lineIn (sheet : Sheet) (line : Nat) : Nat × String × Highlight.State :=
  (sheet.buffer.lineStart line, sheet.buffer.line line, ((sheet.lines.infos line 1)[0]?).elim [] (·.state))

/-- Lists what can be done about the word that everything from `first` to `last` is in, and tells whether that is one that no
dictionary has. -/
def correctAt (first : Nat) (last : Nat := first) : Act Source Bool := do
  let source ← get
  let some ({ editor := { sheet, .. }, .. }, dictionary) := source.checked? | return false
  let (start, text, state) := lineIn sheet (sheet.buffer.lineAt first)
  if start + text.length < last then return false
  let offset (position : Nat) : Nat := (text.take (position - start)).utf8ByteSize
  let some (word, learned) := (source.spelling.unknownIn dictionary text state).find? fun (word, _) =>
      word.start ≤ offset first && offset last ≤ word.stop
    | return false
  openCorrection start text dictionary word learned
  return true

/-- Lists what can be done about what is selected, if that is a word that no dictionary has. -/
def correctSelection : Act Source Unit := do
  if let some { editor := { selections := { main, .. }, .. }, .. } := (← get).shown? then
    unless main.isEmpty do discard (correctAt main.start main.stop)

/-- How many lines the server is asked about at least when someone looks for the next misspelled word. -/
private def linesAtOnce : Nat := 200

/-- What there is in the lines after others. -/
private inductive Sought where
  | word (start : Nat) (text : String) (word : Latex.Word)
  /-- The server has yet to say something about this line. -/
  | unknown (line : Nat)
  | nothing

/-- Looks for a misspelled word in so many lines from `line` on. After the end of the file comes its start. In the first line, the
word has to end at `position` or later. -/
private def sought (spelling : Spelling) (dictionary : String) (sheet : Sheet) (position line lines : Nat) (isFirst : Bool := true) :
    Sought :=
  match lines with
  | 0 => .nothing
  | lines + 1 =>
    let (start, text, state) := lineIn sheet line
    if (Latex.Word.ofLine text state dictionary).any (spelling.verdict? · matches none | some .asked) then .unknown line
    else
      let isAfter (word : Latex.Word) : Bool := !isFirst || position ≤ start + (Text.between text 0 word.stop).length
      match (spelling.wrongIn dictionary text state).find? isAfter with
      | some word => .word start text word
      | none =>
        let next := if line + 1 < sheet.buffer.lineCount then line + 1 else 0
        sought spelling dictionary sheet position next lines (isFirst := false)

/-- Goes to the next misspelled word that ends at `position` or later, and lists what can be done about it. What the server has to
be asked before that is asked, and this goes on when it has answered. -/
def seek (position : Nat) : Act Source Unit := do
  modify ({ · with seeking := none })
  let source ← get
  if let some ({ editor, .. }, dictionary) := source.checked? then
    let { sheet, .. } := editor
    let first := sheet.buffer.lineAt position
    -- The first line comes again at the end, for the words before `position`.
    match sought source.spelling dictionary sheet position first (lines := sheet.buffer.lineCount + 1) with
    | .word start text word => openCorrection start text dictionary word none
    | .unknown line => do
      let passed := if first ≤ line then line - first else line + sheet.buffer.lineCount - first
      let count := max linesAtOnce passed
      let infos := sheet.lines.infos line count
      let words := ((sheet.buffer.lines line count).zip infos).flatMap fun (text, { state, .. }) =>
        Latex.Word.ofLine text state dictionary
      let (spelling, questions) := source.spelling.ask words
      set { source with spelling, seeking := some { position, beat := editor.beat } }
      for (dictionary, words) in questions do cause (.send (.checkWords dictionary words))
    | .nothing => cause (.notify "No word in this file is misspelled.")

/-- Goes on looking for the next misspelled word once the server has answered, if the person still waits for it. -/
private def seekOn : Act Source Unit := do
  let source ← get
  if let (some { position, beat }, some { editor, .. }) := (source.seeking, source.shown?) then
    if editor.beat == beat then seek position else set { source with seeking := none }

/-- Goes to the misspelled word at the caret, or else to the next one. If its list is there already, this goes on from there. -/
def correctNext : Act Source Unit := do
  let source ← get
  if source.checked?.isNone then cause (.notify "The spelling of this file is not checked.")
  let isOpen := source.correcting?.isSome
  act (·.commit)
  if let some { editor := { selections := { main, .. }, .. }, .. } := (← get).shown? then
    seek (if isOpen then main.stop + 1 else main.start)

/-- Takes in which of some words are misspelled. -/
def hear (dictionary : String) (words wrong : List String) : Act Source Unit := do
  modify fun source => { source with spelling := source.spelling.take dictionary words wrong }
  seekOn

/-- Takes in what someone probably meant by a word. -/
def hearSuggestions (dictionary word : String) (suggestions : List String) : Act Source Unit :=
  modify fun source => { source with correction := source.correction.map fun correction =>
    if correction.word.dictionary == dictionary && correction.word.text == word then correction.suggest suggestions else correction }

/-- Starts over with what the server was asked over a connection that is gone. -/
def askAgain : Act Source Unit := do
  modify fun source => { source with spelling := source.spelling.giveUp }
  lookSoon
  seekOn
  if let some { word, suggestions := none, .. } := (← get).correcting? then
    cause (.send (.suggestWords word.dictionary word.text))

/-- Does something from the list at a misspelled word. -/
def correct (correction : Correction) (index : Nat) : Act Source Unit := do
  match correction.remedies[index]? with
  | some (.write text) => act fun editor => editor.perform (.paste text)
  | some (.learn word isLearned) => do
    act fun editor => (editor.select (.single (.caret editor.selections.main.stop)), default)
    if isLearned then modify fun source => { source with spelling := source.spelling.learn word }
    cause (.send (.learnWord word isLearned))
  | some (.translate _) => modify ({ · with correction := none, isForeign := true })
  | _ => return

/-- Has an open file say something to editors. It does not have to be the one on screen. -/
def declare (doc : DocId) (declaration : Declaration) : Act Source Unit := do
  let source ← get
  if let some file := source.file? doc then
    let (editor, edit) := { file.editor with manner := .edit [] }.replace (declaration.changes file.editor.sheet.buffer)
    let change : Act Source Unit := do
      submit file editor edit
      rewrap
    if source.current == some doc then
      steadily (shift edit.op · .before) change
      syncInput
    else change

/-! ### Completion -/

/-- What was offered at the caret, unless the caret has gone elsewhere. There may be nothing in it. -/
def completing? (source : Source) : Option Completion := do
  let { editor, .. } ← source.shown?
  let completion ← source.completion
  guard (editor.hasOneCaret && editor.shownCaret == completion.caret)
  return completion

/-- The list at the caret, if there is one. -/
def offered? (source : Source) : Option Completion := source.completing?.filter (!·.offers.isEmpty)

/-- Asks for what has changed since the last time in what the files have to offer. -/
def readIndex : Act Source Unit := do
  cause (.stopAlarm .readIndex)
  cause (.send (.readIndex (← get).vocabulary.known))

/-- Offers what fits the word at the caret, as far as is known now. -/
def offer (asked : Bool) : Act Source Unit := do
  let source ← get
  if let (some { client, editor, .. }, true) := (source.shown?, source.takesText) then
    set { source with completion := Completion.at? source.vocabulary client.doc editor asked }

/-- Offers what fits the word at the caret after the person did something. `old` is what was offered before that. -/
def suggest (old : Option Completion := none) (asked : Bool := false) : Act Source Unit := do
  offer (asked || old.any (·.asked))
  if let some { slot, .. } := (← get).completion then
    -- Others may have written something to refer to, also in files that are not open here.
    if slot.subject matches .label | .publication && old.all (·.slot.start != slot.start) then readIndex

/-- Does something that the person had no part in, and keeps what is offered up to date with it. -/
def keepingOffers (change : Act Source Unit) : Act Source Unit := do
  let old := (← get).completing?
  change
  if let some old := old then
    offer old.asked
    modify fun source => { source with completion := source.completion.map (·.follow old) }

/-- Takes over what the server says about some files. -/
def learn (files : List (DocId × Revision × FileIndex)) : Act Source Unit :=
  keepingOffers (modify fun source => { source with vocabulary := source.vocabulary.learn files })

/-- Takes something from the list at the caret. What fits the argument of a command is offered right away. -/
def take (index : Nat) : Act Source Unit := do
  let source ← get
  if let some correction := source.correcting? then correct correction index
  else if let some { slot, offers, .. } := source.offered? then
    if let some offer := offers[index]? then
      act (·.commit)
      act (·.complete slot offer)
      if slot.subject == .command then
        suggest
        modify fun source => { source with completion := source.completion.filter (·.slot.subject != .command) }

/-- Uses a key for the list at the caret, and tells whether it was meant for that. -/
def pressInList (key : Key) : Act Source Bool := do
  if key.composing then return false
  let source ← get
  let some chosen := (source.correcting?.map (some ·.chosen)) <|> source.offered?.map (·.chosen) | return false
  let taken : Option Nat := match key.key with
    | "Tab" => some (chosen.getD 0)
    | "Enter" => chosen
    | _ => none
  if let (some index, true) := (taken, key.modifiers == {}) then
    cause .preventDefault
    take index
    return true
  if key.key == "Escape" then
    cause .preventDefault
    -- Nothing else on the page is closed by it.
    cause .stopPropagation
    modify ({ · with completion := none, correction := none })
    return true
  let up := match Keys.motion source.isMac (page := 0) key, key.modifiers.shift with
    | some (.up 1), false => if chosen.isSome then some true else none
    | some (.down 1), false => some false
    | _, _ => none
  let some up := up | return false
  cause .preventDefault
  modify fun source => { source with
    completion := source.completion.map (·.go up), correction := source.correction.map (·.go up) }
  cause (.reveal "offer")
  return true

/-- Handles the acknowledgement of an edit. -/
def acknowledge (doc : DocId) (revision : Revision) (author : UserId) (time : Time) : Act Source Unit := do
  let source ← get
  if let some file := source.file? doc then
    let some update := file.client.acknowledge revision author time | cause (.send (.openDoc doc))
    let { op, manner } := (file.client.pending.head?).getD default
    let { client, .. } := update
    let comments := file.comments.acknowledge op client
    let comments := if manner == default then comments else comments.know client.review
    let editor := { file.editor with draft := client.draft }
    let (file, messages) := { file.advance client with comments, editor }.tellRulings
    set (source.put file)
    match update.send with
    | some message => if source.maySend message then cause (.send message)
    | none => if file.lacksReview then cause (.send (.openDoc doc))
    for message in messages do cause (.send message)
    if file.hasUnsaved || file.backup != .none then cause (.setAlarm .storeEdits Alarm.storePause)

/-- Takes in an edit made by someone else. What this person decides about suggestions comes back in this way, too. -/
def receive (user : UserId) (doc : DocId) (revision : Revision) (op : Op) (stamp : Stamp) : Act Source Unit := do
  let source ← get
  let { author, effect, .. } := stamp
  if let some file := source.file? doc then keepingOffers do
    let some { client, change, .. } := file.client.integrate revision op stamp | cause (.send (.openDoc doc))
    let isAbout := file.editor.sheet.suggested.isAbout change effect
    let comments := file.comments.integrate op change client.pending
    let file := { file with client, comments := if isAbout then comments.know client.review else comments }
    let file := if author == user then file.hearRuling effect revision else file
    let (file, messages) := (if isAbout then file.dropStale else file).tellRulings
    for message in messages do cause (.send message)
    let op := change
    let change : Act Source Unit := do
      let editor := (file.editor.receive op (reopens := effect matches .reopened _)).know client.draft
      settle file editor op
      -- The person has not gone anywhere.
      modify fun source =>
        if source.comments.caret != some file.caret then source
        else { source with comments := { source.comments with caret := some { file with editor }.caret } }
      rewrap
    if source.current == some doc then
      steadily (shift op · .before) change
      syncInput
      lookSoon
      unless effect matches .made _ | .merged do lookAgain
    else change
    stepOn doc

/-- Opens a file where the page before this one left it, or where the person was the last time, or else at its start. `unsaid` is what
the page before has not sent. `change` is how the server's text has changed since the last time, if this is known. -/
def open_ (client : Client) (language : Highlight.Language) (unsaid : List Unsaid := []) (backup : Backup := .none)
    (change : Option Op := none) : Act Source Unit := do
  let (drafts, unopened) := (← get).comments.unopened.partition fun
    | { deed := .start doc .., .. } => doc == client.doc
    | _ => false
  modify fun source => { source with comments := { source.comments with unopened } }
  let place? := (← get).places.find? (·.doc == client.doc)
  modify fun source => { source with places := source.places.filter (·.doc != client.doc) }
  let source ← get
  let columns := if source.frame.width > 0 then source.frame.columns 1000 else 80
  let editor := Editor.open_ language columns client.draft client.user
  let comments : FileComments := { unsaid, draft := drafts.head?.map (·.reopen client) }
  let file : OpenFile := { client, editor, comments := comments.know client.review, backup }
  match source.left.filter (·.doc == client.doc) with
  | some { selection := { anchor, head, .. }, top, finder, .. } =>
    let place (position : Nat) : Nat := min position editor.sheet.length
    let editor := editor.select (.single { anchor := place anchor, head := place head })
    set { source.put { file with editor, top } with left := none, finder }
  | none =>
    let columns := source.frame.columns editor.sheet.lines.lineCount
    -- How far down a place is depends on where the lines wrap.
    let file := if source.frame.width > 0 then { file with editor := editor.rewrap columns } else file
    set (source.put (place?.elim file (file.returnTo · change)))

/-- Takes in the text of a file. A file that was open already keeps its place. `change` is as in `open_`. -/
def load (doc : DocId) (revision : Revision) (text : String) (review : Review) (language : Highlight.Language)
    (change : Option Op := none) : Act Source Unit := do
  let source ← get
  let client : Client := { doc, user := source.comments.user, revision, base := .of (.ofString text) review }
  match source.file? doc with
  | some old =>
    let columns := if source.frame.width > 0 then source.frame.columns 1000 else 80
    let editor := Editor.open_ language columns client.draft client.user
    -- The edits that the server does not have are gone with the old text.
    let place (position : Nat) : Nat := min (old.there position) editor.sheet.length
    let main := old.editor.selections.main
    let editor := { editor with
      selections := .single { anchor := place main.anchor, head := place main.head } }
    let comments := (old.comments.reload client old.client.text old.differs).know client.review
    let file := { old.outdated with
      client, editor, comments, rulings := [], waitingSteps := 0, refusal := none, differs := false, compiled := none
      lacksReview := false }
    set { source.put file with completion := none }
  | none => open_ client language (change := change)
  if source.current == some doc then
    rewrap
    syncInput
    lookSoon

/-- Goes back to the field that the person was in on the page before this one, as soon as it is there again. -/
def comeBack : Act Source Unit := do
  let source ← get
  if let (some field, some file) := (source.comments.left, source.shown?) then
    let isThere := match field with
      | .start doc => doc == file.doc
      | .answer comment | .revise comment _ => (source.comments.shownIn file.comments).any (·.id == comment)
    if isThere then
      set { source with comments := { source.comments with left := none } }
      cause (.focus field.name)

/-- Lets nobody write in the text on screen any more, because another file is about to take its place. -/
def pause : Act Source Unit := do
  act (·.commit)
  modify ({ · with isLeaving := true, finder := none, completion := none, correction := none, seeking := none })

/-- Remembers how far down the text on screen is scrolled. -/
private def keepTop (source : Source) : Source :=
  match source.shown? with
  | some file => source.put { file with top := source.frame.top }
  | none => source

/-- Takes the text off the screen. -/
def leave : Act Source Unit := do
  pause
  modify fun source => { source.keepTop with current := none }

/-- Puts a file on screen, where it was left. The keys only go there if it `takesFocus`, which is for what the person does right now. -/
def show_ (doc : DocId) (takesFocus : Bool := true) : Act Source Unit := do
  let source := (← get).keepTop
  let file? := source.file? doc
  let top := (file?.map (·.top)).getD 0
  -- A search that has begun while the file was on its way goes on in it.
  let finder := if takesFocus then none else source.finder.bind fun finder => file?.map (finder.refresh ·.editor.sheet.buffer 0)
  set { source with current := some doc, isLeaving := false, finder, completion := none, frame := { source.frame with top } }
  rewrap
  scrollTo top
  syncInput (always := true)
  if takesFocus then cause (.focusUnlessTouch "input")
  lookSoon
  lookAround
  comeBack

/-- Where the person is, or the page before this one was. -/
def spot (source : Source) : Option Spot :=
  match source.shown? with
  | some file => some { doc := file.doc, selection := file.editor.selections.main, top := source.frame.top }
  | none => source.left

/-- Where the person is in every file that is open, and was in others. The one on screen comes first. -/
def allPlaces (source : Source) : List LastPlace :=
  let (shown, others) := source.files.toList.partition (source.current == some ·.doc)
  shown.map (·.placeIn source.frame) ++
    others.reverse.map (fun file => file.placeIn { source.frame with top := file.top }) ++ source.places

/-- Selects something that the person asked for elsewhere, and shows where it starts. -/
def goToSelection (file : OpenFile) (selection : Selection) (takesFocus : Bool := true) : Act Source Unit := do
  modify (·.put { file with editor := file.editor.select (.single selection) })
  syncInput
  reveal (file.editor.sheet.place selection.start).row (centered := true)
  if takesFocus then cause (.focusUnlessTouch "input")
  lookAround

/-- Goes to the text from `start` to `stop`, and to all of the words and commands that it has a part of. If it has been
deleted, the caret goes where it was. -/
def goToText (start stop : Nat) (takesFocus : Bool := true) : Act Source Unit := do
  if let some file := (← get).shown? then
    let sheet := file.editor.sheet
    let selection : Selection := if stop ≤ start then .caret start
      else { anchor := sheet.tokenStart start, head := max stop (sheet.tokenEnd (stop - 1)) }
    goToSelection file selection takesFocus

/-- Puts the caret on the line at `position` and shows it. The caret goes after `passage`, or before
everything on the line if that is not there. -/
def goTo (position : Nat) (passage : String := "") (takesFocus : Bool := true) : Act Source Unit := do
  if let some file := (← get).shown? then
    let buffer := file.editor.sheet.buffer
    let line := buffer.lineAt position
    let text := buffer.line line
    let column := match text.splitOn passage with
      | before :: _ :: _ => before.length + passage.length
      | _ => (Editor.splitIndent text).1.length
    goToSelection file (.caret (buffer.lineStart line + column)) takesFocus

/-- Shows pictures of the project in the text, below the line at `position` or else below the one with the caret. -/
def showPictures (paths : List String) (position : Option Nat) : Act Source Unit := do
  act (·.commit)
  let { current, vocabulary, .. } ← get
  let labels := ((current.map (vocabulary.labels · 0)).getD #[]).map (·.name)
  act fun editor =>
    if editor.sheet.lines.language != .tex then (editor, default)
    else
      let position := position.getD editor.selections.main.head
      let load (editor : Editor) : Editor × Submission := editor.loadPackages (Figure.packagesFor paths vocabulary.mayLack)
      let position := shift (load editor).2.op position .after
      editor.inTurn load (·.showPictures position paths (labels.contains ·))

/-! ### The pointer -/

/-- The caret closest to a point, measured from the top left of the text and its gutter. -/
def caretAt (source : Source) (editor : Editor) (x y : Float) : Selection :=
  let row := Frame.rowAt y
  if row ≥ editor.sheet.rowCount then .caret editor.sheet.length
  else
    let gutter := (Frame.gutter editor.sheet.lines.lineCount).toFloat
    editor.sheet.caretAt row (max 0 (x / source.frame.cell - gutter))

/-- The position closest to where the pointer is over the text. -/
def positionOf? (source : Source) (pointer : Pointer) : Option Nat :=
  source.shown?.map fun file => (source.caretAt file.editor pointer.offsetX pointer.offsetY).head

/-- Selects something in the file on screen without scrolling to it, because the person looks at that place already. -/
private def selectHere (select : Editor → Editor) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    set (source.put { file with editor := select file.editor })
    syncInput

/-- Starts to select at a point, measured from the top left of the text and its gutter. -/
def pressAt (x y : Float) (grain : Grain) (extend add : Bool := false) : Act Source Unit := do
  act (·.commit)
  let source ← get
  selectHere fun editor =>
    let { head, isBefore, .. } := source.caretAt editor x y
    editor.press head grain extend add isBefore

/-- Gets ready for the browser's menu. The caret goes to the pointer, unless that is on selected text. -/
def askAt (pointer : Pointer) : Act Source Unit := do
  let { correction, .. } ← get
  act (·.commit)
  let source ← get
  if let some { editor, .. } := source.shown? then
    let { head, isBefore, .. } := source.caretAt editor pointer.offsetX pointer.offsetY
    let asked := some { row := Frame.rowAt pointer.offsetY, position := head }
    set { source with correction, frame := { source.frame with asked } }
    selectHere (·.pressForMenu head isBefore)

/-- Puts the text area back to where the caret is. Input methods show their window there. -/
def leaveMenu : Act Source Unit := modify fun source => { source with frame := { source.frame with asked := none } }

/-- Follows the fingers on the text. Once one has selected something, that can be written over. -/
def touch (touching : Touching) : Act Source Unit := do
  let { finger, .. } ← get
  within (·.finger) (fun source finger => { source with finger }) (Fingertip.follow touching)
  if finger.isHolding && touching matches .up _ then cause .openKeyboard

/-- Selects the word under a finger that has rested there. -/
def rest : Act Source Unit := do
  if ← within (·.finger) (fun source finger => { source with finger }) Fingertip.rested then
    let { place, .. } := (← get).finger
    pressAt place.offsetX place.offsetY .word

/-- Whether this is how a finger selects a word. -/
def picksWord (source : Source) : EditorEvent → Bool
  | .touch (.up _) => source.finger.isHolding
  | .press _ => source.finger.taps == 2
  | _ => false

def dragTo (x y : Float) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    if file.editor.drag.isSome then
      let { head, isBefore, .. } := source.caretAt file.editor x (y + source.frame.top)
      let editor := file.editor.dragTo head isBefore
      set { source.put { file with editor } with pointer := some (x, y) }
      syncInput
      if dragScroll y source.frame.height != 0 then cause (.setAlarm .keepScrolling 30)

/-- Scrolls on while the pointer is held at an end of the view. -/
def keepScrolling : Act Source Unit := do
  let source ← get
  if let some (x, y) := source.pointer then
    if let some file := source.shown? then
      let most := (file.editor.sheet.rowCount * Frame.rowHeight).toFloat - source.frame.height
      let top := max 0 (min (max 0 most) (source.frame.top + dragScroll y source.frame.height))
      if top != source.frame.top then
        scrollTo top
        dragTo x y

/-! ### Finding -/

/-- Brings the chosen match into view, and selects it if `selecting`. -/
def showMatch (selecting : Bool) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    if let some (start, stop) := source.finder.bind Finder.chosenPlace then
      if selecting then
        let editor := file.editor.select (.single { anchor := start, head := stop })
        set (source.put { file with editor })
        syncInput
      reveal (file.editor.sheet.place start).row (centered := true)

/-- Looks again after the question changed, from the start of the selection on. -/
def ask (change : Finder → Finder) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    if let some finder := source.finder then
      let from_ := file.editor.selections.main.start
      let finder := (change finder).refresh file.editor.sheet.buffer from_
      set { source with finder := some finder }
      showMatch false

def choose (pick : Finder → Selection → Option Nat) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    if let some finder := source.finder then
      let chosen := pick finder file.editor.selections.main
      set { source with finder := some { finder with chosen } }
      showMatch true

def find : Finder.Msg → Act Source Unit
  | .open_ replacing => do
    let source ← get
    if let some file := source.shown? then
      let main := file.editor.selections.main
      let selected := file.editor.sheet.buffer.slice main.start (min main.stop (main.start + 200))
      let old := source.finder.getD {}
      let query := if selected.isEmpty || selected.contains '\n' then old.query else selected
      let replacing := (replacing || old.replacing) && source.canWrite
      set { source with finder := some { old with query, replacing } }
      ask id
      cause (.focus "find")
      cause (.select "find" 0 query.length)
  | .close => do
    showMatch true
    modify ({ · with finder := none })
    cause (.focusUnlessTouch "input")
  | .ask change => ask fun finder => { finder with toQuestion := finder.update change }
  | .typeReplacement replacement =>
    modify fun source => { source with finder := source.finder.map ({ · with replacement }) }
  | .toggleReplacing =>
    modify fun source => { source with
      finder := source.finder.map fun finder => { finder with replacing := !finder.replacing } }
  | .next => choose fun finder main => finder.after main.start
  | .previous => choose fun finder main => finder.previousFrom main.start
  | .replace => do
    if let some change := (← get).finder.bind (·.replaceOne) then
      act (·.replace #[change])
      choose fun finder _ => finder.nextFrom (change.start + change.text.length)
  | .replaceAll => do
    if let some finder := (← get).finder then
      act (·.replace finder.replaceAll)

/-! ### Events -/

private def unixLines (text : String) : String :=
  -- Most texts have nothing to replace, and looking for it takes much less time.
  if text.contains '\r' then (text.replace "\r\n" "\n").replace "\r" "\n" else text

/-- Does what someone asks for with a key, and offers what fits then. -/
def perform (action : Action) : Act Source Unit := do
  let source ← get
  match action with
  | .undo => step true
  | .redo => step false
  | _ =>
    act (·.perform action)
    match action, source.offered? with
    | .input _, _ => suggest source.completing?
    | .erase .left, some old => suggest old
    | _, _ => pure ()

/-- Takes in what someone did in the text area without telling which key it was. -/
def read (edit : Edit) : Act Source Unit := do
  let { window, .. } ← get
  let typed := window.typed edit.value edit.selectionStop
  modify ({ · with window := { window with before := edit.value, selected := "", after := "" } })
  match typed with
  | { back := 0, ahead := 0, text := "" } => if window.selected.isEmpty then syncInput else perform (.erase .left)
  | { back := 1, ahead := 0, text := "" } => perform (.erase .left)
  | { back := 0, ahead := 0, text := "\n" } => perform .newline
  | _ => perform (.input typed)

/-- Puts a text in the place of what is selected. One that no file has room for does not even get into the editor. -/
private def paste (text : String) : Act Source Unit := do
  unless (← get).takesText do return
  let text := unixLines text
  if longestText < text.length then cause (.notify tooLong)
  else unless text.isEmpty do act (·.perform (.paste text))

/-- Reads the text that an input method has made so far. On a touch screen that can be any keyboard, at any word. -/
def compose (edit : Edit) : Act Source Unit := do
  let source ← get
  act fun editor => (editor.composing edit.value edit.selectionStop, default)
  modify fun source => { source with window := { source.window with
    before := edit.value, selected := "", after := "" } }
  if source.isTouch then suggest source.completing?

private def respond : EditorEvent → Act Source Unit
  | .key key => do
    leaveMenu
    if ← pressInList key then return
    let source ← get
    if key.key == " " && key.modifiers == { control := true } then
      cause .preventDefault
      suggest (asked := true)
    else if let some action := Keys.action source.isMac (max 1 (source.frame.rowsInView - 1)) key then
      cause .preventDefault
      perform action
  | .edited edit => do
    let source ← get
    if let some file := source.shown? then
      if file.editor.composition.isSome then compose edit
      else match edit.intent with
        -- The browser has only taken back what it remembers itself.
        | "historyUndo" => perform .undo; syncInput (always := true)
        | "historyRedo" => perform .redo; syncInput (always := true)
        | _ => read edit
  | .composeStart => do
    leaveMenu
    let source ← get
    if source.takesText then act fun editor => (editor.compose source.window, default)
  | .composeEnd edit => do
    if (← get).shown?.any (·.editor.composition.isSome) then
      compose edit
      act (·.commit)
      syncInput
      suggest
    -- It has ended already, for example by going to another place, and the browser follows.
    else syncInput (always := true)
  | .copy => do
    if let some file := (← get).shown? then
      cause (.copy file.editor.copied)
      cause .preventDefault
  | .cut => do
    let source ← get
    if let some file := source.shown? then
      cause (.copy file.editor.copied)
      cause .preventDefault
      let isEmpty := file.editor.selections.inOrder.all (·.1.isEmpty)
      act (·.perform (if isEmpty then .deleteLines else .erase .left))
  | .paste text _ => do
    cause .preventDefault
    paste text
  | .focus => do
    modify fun source => { source with frame := { source.frame with focused := true } }
    syncInput (always := true)
  | .blur => do
    let { isTouch, correction, .. } ← get
    act (·.commit)
    act fun editor => ({ editor with history := editor.history.close }, default)
    modify fun source => { source with frame := { source.frame with focused := false } }
    -- To bring up the keyboard, the text can lose the focus for a moment.
    if isTouch then modify ({ · with correction })
  | .scrolled view => do
    -- What is hidden has no size, and will be as it was.
    if view.width ≤ 0 then return
    let source ← get
    let frame := { source.frame with top := view.top, width := view.width, height := view.height }
    set { source with frame }
    if view.width != source.frame.width then
      steadily id rewrap
    -- Something else takes a part of the room, such as a keyboard on the screen.
    if view.height < source.frame.height && source.showsCaret then revealCaret
    lookSoon
  | .hover pointer => do
    cause .preventDefault
    let source ← get
    set { source with landing := do
      let { buffer, .. } := (← source.shown?).editor.sheet
      return buffer.lineEnd (buffer.lineAt (← source.positionOf? pointer)) }
    cause (.setAlarm .endDrag Alarm.dragPause)
  | .drop pointer text _ => do
    cause .preventDefault
    if let some position := (← get).positionOf? pointer then
      act fun editor => (editor.select (.single (.caret position)), default)
      paste text
      cause (.focusUnlessTouch "input")
  | .take index => do
    -- The focus stays in the text.
    cause .preventDefault
    take index
  | .openMenu pointer => do
    let source ← get
    cause (.setAlarm .menu Alarm.menuPause)
    -- A finger that rests selects, and a menu of the browser would take it away.
    if source.finger.isDown then cause .preventDefault
    -- Whoever asks again at the same word wants the menu of the browser.
    else if source.correcting?.isSome then modify ({ · with correction := none })
    else if let (some position, some { editor := { sheet, selections, .. }, .. }) := (source.positionOf? pointer, source.shown?) then
      let left := (Frame.gutter sheet.lines.lineCount + (sheet.place position).cell).toFloat * source.frame.cell
      -- Beside a line, the closest position is the end of its last word.
      if selections.others.isEmpty && (pointer.offsetX - left).abs ≤ source.frame.cell then
        if ← correctAt selections.main.start selections.main.stop then cause .preventDefault
  | .selected start stop => do
    let { window, frame, .. } ← get
    let selection : Selection := { anchor := window.positionOf start, head := window.positionOf stop }
    match frame.asked with
    -- That was the press, and it only selects a word that it is on.
    | some { position, .. } =>
      let isOnIt := selection.start ≤ position && position ≤ selection.stop
      if window.selected.isEmpty && isOnIt then selectHere (·.select (.single selection)) else syncInput (always := true)
    | none =>
      let isAll := start == 0 && stop == window.value.length
      selectHere fun editor => editor.select (.single (if isAll then { anchor := 0, head := editor.sheet.length } else selection))
  | .hold pointer => do unless pointer.opensMenu (← get).isMac do cause (.capture "paper" pointer.id)
  | .press pointer => do
    cause .preventDefault
    let { finger, isMac, .. } ← get
    cause (if finger.taps > 0 then .openKeyboard else .focus "input")
    leaveMenu
    if pointer.opensMenu isMac then askAt pointer
    else if pointer.button == 0 then
      let { shift, alt, .. } := pointer.modifiers
      pressAt pointer.offsetX pointer.offsetY (.ofClicks (finger.clicks pointer)) shift alt
  | .touch touching => touch touching
  | .perform action => perform action
  | .askPaste => cause .readClipboard
  | .closeKeyboard => cause .closeKeyboard
  | .drag pointer => do
    let source ← get
    dragTo pointer.offsetX (pointer.offsetY - source.frame.top)
  | .release => do
    let source ← get
    -- Windows opens the menu after this.
    if source.frame.asked.isSome then cause (.setAlarm .menu Alarm.menuPause)
    if let some file := source.shown? then
      set { source.put { file with editor := { file.editor with drag := none } } with pointer := none }
      cause (.stopAlarm .keepScrolling)

def handle (event : EditorEvent) : Act Source Unit := do
  respond event
  lookAround

end Source

end Web
