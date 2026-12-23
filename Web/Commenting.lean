import Web.Source

/-! What people do with comments and suggestions, and what comes of it. -/

namespace Web.Commenting

open Collab

/-- Changes something that the list of comments shows. -/
private def inComments (change : Comments → Comments) : Act Source Unit :=
  modify fun source => { source with comments := { change source.comments with version := source.comments.version + 1 } }

private def inFileComments (doc : DocId) (change : OpenFile → FileComments) : Act Source Unit :=
  modify fun source => match source.file? doc with
    | some file => source.put { file with comments := change file }
    | none => source

/-- Changes what the server has yet to confirm about a file, and has the browser's storage follow. -/
private def changeUnsaid (doc : DocId) (change : FileComments → FileComments) : Act Source Unit := do
  if let some file := (← get).file? doc then
    modify (·.put { file.outdated with comments := change file.comments })
    unless file.isWaiting do cause (.setAlarm .storeEdits Alarm.storePause)

/-- Gives the person back what they wrote, because nobody else gets to see it. -/
private def giveBack (text reason : String) : Act Source Unit := do
  unless text.trimAscii.isEmpty do
    inComments fun comments => { comments with returned := comments.returned ++ [{ text, reason }] }

/-- Tells the person why something that they did does not count. -/
private def refuse (unsaid : Unsaid) (reason : String) : Act Source Unit :=
  match unsaid.text? with
  | some text => giveBack text reason
  | none => cause (.notify reason)

/-! ### What the server says -/

/-- The minutes in which something in the file on screen was suggested that the clocks have not been asked about. -/
private def unknownMinutes (source : Source) : List Time :=
  match source.shown? with
  | some file => (Proposal.minutesIn file.client.review).filter (!source.comments.moments.contains ·)
  | none => []

/-- Asks the clocks when everything in the list was said. -/
private def askWhen : Act Source Unit := do
  let source ← get
  if source.comments.isOpen then cause (.readClock (source.comments.unknownTimes ++ unknownMinutes source).toArray)

/-- Asks the clocks about what has been suggested since they were last asked. -/
def askWhenSuggested : Act Source Unit := do
  let source ← get
  if source.comments.isOpen then
    let minutes := unknownMinutes source
    unless minutes.isEmpty do cause (.readClock minutes.toArray)

/-- Takes in what the clocks showed at some times. -/
def date (now : Moment) (moments : Array (Time × Moment)) : Act Source Unit :=
  inComments fun comments => { comments with now, moments := comments.moments.insertMany moments }

/-- What the person is writing in a field, as something that is not said yet. -/
private def draftIn (source : Source) (field : Field) (text : String) : Option Unsaid :=
  let about (comment : CommentId) (deed : Deed) : Option Unsaid :=
    (source.comment? comment).map fun { words, .. } => { id := "", comment, deed, words }
  match field with
  | .start doc => (source.file? doc).bind (·.comments.draftWith? text)
  | .answer comment => about comment (.answer text)
  | .revise comment remark => about comment (.revise remark text)

/-- Gives the person back what is written in a field, because what it is about is gone. -/
private def clear (field : Field) (reason : String) : Act Source Unit := do
  if let some text := (← get).comments.text? field then
    inComments (·.drop field)
    giveBack text reason

/-- Whether there is still a comment for what the person writes in a field. -/
private def isAlive (source : Source) : Field → Bool
  | .start _ => true
  | .answer comment => (source.comment? comment).isSome
  | .revise comment remark => (source.comment? comment).any (·.remarks.any (·.id == remark))

/-- Takes in what people have said. -/
def hear (areAll : Bool) (news : List (CommentId × Option Comment)) : Act Source Unit := do
  inComments (·.learn areAll news)
  modify fun source =>
    let stays (file : OpenFile) (comment : CommentId) : Bool := source.comments.all[comment]?.any (·.doc == file.doc)
    { source with files := source.files.map fun file => { file with comments := file.comments.keep (stays file) } }
  askWhen
  let source ← get
  for (field, _) in source.comments.fields do
    unless isAlive source field do clear field "Somebody has deleted that comment."

/-- Takes in where the comments of a file are. The person can be at one of them. -/
def place (doc : DocId) (revision : Revision) (marks : Marks) : Act Source Unit := do
  inFileComments doc fun { client, comments, .. } =>
    if client.revision == revision then comments.learn marks client.pending else comments
  if (← get).comments.chosen.isNone then Source.lookAgain
  Source.comeBack

/-- The file that the person writes about in a field. -/
def fileOf? (source : Source) : Field → Option DocId
  | .start doc => some doc
  | .answer comment | .revise comment _ => (source.comment? comment).map (·.doc)

/-- A file is gone, and with it the comments on it that the person was writing something about. -/
def forget (doc : DocId) (reason : String) : Act Source Unit := do
  let source ← get
  for (field, _) in source.comments.fields do
    if fileOf? source field == some doc then clear field reason

/-- Sends the next thing that the person has said about a file, if the server can know what it is about. What is about words that
the server never had goes back to the person. -/
def speak (doc : DocId) : Act Source Unit := do
  let some { client, comments, .. } := (← get).file? doc | return
  let (lost, others) := comments.unsaid.partition (·.isLost client)
  unless lost.isEmpty do
    changeUnsaid doc fun comments => lost.foldl (·.settle ·.id) comments
    for unsaid in lost do refuse unsaid "The text that this is about is gone."
  if let (none, some first) := (comments.sent, Unsaid.first? others) then
    inFileComments doc fun { comments, .. } => { comments with sent := some first.id }
    cause (.send first.message)

/-- Starts over with what the server may not have heard, or not have saved. -/
def speakAgain (doc : DocId) : Act Source Unit := do
  inFileComments doc fun { comments, .. } => { comments with sent := none }
  speak doc

/-- Sends again what the server could not save of a file. -/
def sendAgain (doc : DocId) : Act Source Unit := do
  if let some { client, comments, .. } := (← get).file? doc then
    client.sendAgain.forM fun message => cause (.send message)
    if comments.isPostponed then speakAgain doc

/-- The server has answered for something that the person said. If it did not do that, there is a reason. -/
def settle (deed : DeedId) (refusal : Option String) : Act Source Unit := do
  let some (file, unsaid) := (← get).files.findSome? fun file => (file.comments.unsaid.find? (·.id == deed)).map (file, ·) | return
  -- The words can still be in the text that the server is about to send.
  if file.differs && refusal.isSome && (unsaid.deed matches .start ..) then return
  changeUnsaid file.doc (·.settle deed)
  refusal.forM (refuse unsaid)
  speak file.doc

/-- Takes in what the person may do from now on. What needed the role that they had goes, and what they write for good stays with
those who can do that. -/
def takeRole (role : Role) : Act Source Unit := do
  let { comments := { role := old, .. }, .. } ← get
  let (mayComment, mayEdit) := (role.covers .commenter, role.covers .editor)
  modify fun source =>
    let { files, comments, .. } := source
    let comments := if mayComment then comments
      else { comments.learn true [] with chosen := none, withdrawing := none, unopened := [], left := none }
    let change (file : OpenFile) : OpenFile :=
      let file := if mayEdit then file else file.forgetDecisions
      if mayComment then { file with lacksReview := file.lacksReview || !old.covers .commenter } else file.withoutSuggestions
    { source with
      canWrite := mayComment, suggests := source.suggests || role == .commenter
      files := files.map change, comments := { comments with role, caret := none, version := comments.version + 1 }
      finder := source.finder.map fun finder => { finder with replacing := finder.replacing && mayComment }
      completion := none, correction := none, seeking := none }
  Source.syncInput (always := true)

/-! ### What the person does -/

/-- Says something about the file on screen. -/
private def say (unsaid : Unsaid) : Act Source Unit := do
  if let some doc := (← get).current then
    changeUnsaid doc (·.say unsaid)
    speak doc

/-- What is in the list now. -/
private def listed (source : Source) : Array Item :=
  (source.shown?.map fun file => (file.entries source.comments).map (·.item)).getD #[]

private def showList (isOpen : Bool) : Act Source Unit := do
  inComments ({ · with isOpen, isOpenForNow := false })
  askWhen
  unless isOpen do cause (.focusUnlessTouch "input")

/-- Gives something in the list the focus, or the text if that is not there. -/
private def focusOn (item : Option Item) : Act Source Unit := do
  let listed := listed (← get)
  match item.filter listed.contains with
  | some item => do
    cause (.focus item.name)
    cause (.reveal item.name)
  | none => cause (.focusUnlessTouch "input")

/-- Brings what the person is at into view again when the list has got another place. -/
def reveal : Act Source Unit := do
  let { comments, .. } ← get
  if comments.isOpen then comments.chosen.forM fun item => cause (.reveal item.name)

/-- Goes to something in the list and to its words. The focus stays where it is. -/
private def choose (item : Item) : Act Source Unit := do
  if let some file := (← get).shown? then
    let place? := match item with
      | .comment id => (file.comments.places.find? (·.1 == id)).map (·.2.span.start)
      | .suggestion id => (file.suggestion? id).map (·.start)
    if let some place := place? then
      Source.goToSelection file (.caret place (isBefore := item matches .suggestion _)) (takesFocus := false)
    inComments ({ · with chosen := some item })

/-- What comes after something in the list, or else what comes before it. -/
private def neighbour? (source : Source) (item : Item) : Option Item := do
  let all := listed source
  let place ← all.findIdx? (· == item)
  all[place + 1]? <|> if place = 0 then none else all[place - 1]?

/-- Accepts or rejects suggestions in the file on screen, as far as the person can do that, and returns how many. That is up to the
server, but anybody can take back at any time what they suggest themselves, with an edit like any other. -/
private def decide (which : List SuggestionId) (isAccepted : Bool) : Act Source Nat := do
  Source.act (·.commit)
  let source ← get
  let { comments, .. } := source
  let some file := source.shown? | return 0
  let allowed := which.filter (comments.canDecide · isAccepted)
  let isUpToServer := comments.role.covers .editor && source.isOnline
  let hindrance? : Option String := if which.isEmpty then some "Nobody suggests anything here."
    else if allowed.isEmpty then some "Only people who can edit this project decide about what others suggest."
    else if !isUpToServer && (isAccepted || allowed.any (·.author != comments.user)) then some Source.offlineDecisions
    else none
  if let some hindrance := hindrance? then
    cause (.notify hindrance)
    return 0
  if isUpToServer then
    let (file, messages) := (file.decide { which := allowed, isAccepted }).tellRulings
    modify (·.put file)
    for message in messages do cause (.send message)
  else Source.withdraw allowed
  inComments id
  return allowed.length

/-- Accepts or rejects a suggestion in the list, and goes on to what comes after it. -/
private def decideListed (suggestion : SuggestionId) (isAccepted : Bool) : Act Source Unit := do
  let next := neighbour? (← get) (.suggestion suggestion)
  if (← decide [suggestion] isAccepted) = 0 then return
  next.forM choose
  focusOn next

/-- Accepts or rejects what is suggested in the selected text, or else what the person is at. -/
private def decideHere (isAccepted : Bool) : Act Source Unit := do
  Source.act (·.commit)
  let { comments, .. } ← get
  if let some file := (← get).shown? then
    discard (decide (file.suggestionsHere comments.chosen) isAccepted)
    cause (.focusUnlessTouch "input")

/-- Accepts or rejects all that people suggest in the file, or all that `author` does. -/
private def decideAll (author : Option UserId) (isAccepted : Bool) : Act Source Unit := do
  let source ← get
  if let some file := source.shown? then
    let which := (file.suggestions.map (·.id)).filter fun id => author.all (· == id.author)
    let count ← decide which.toList isAccepted
    if 1 < count then
      let deed := if isAccepted then "accepted" else "rejected"
      cause (.notify s!"{count} suggestions are {deed}. {Keys.written source.isMac "Z"} brings them back.")
    cause (.focusUnlessTouch "input")

/-- Goes through the list with the keys. -/
private def press (item : Item) (key : Key) : Act Source Unit := do
  let source ← get
  let all := listed source
  let some place := all.findIdx? (· == item) | return
  let go (place : Nat) : Act Source Unit := do
    cause .preventDefault
    if let some item := all[place]? then
      choose item
      focusOn (some item)
  match key.key with
  | "ArrowDown" => go (place + 1)
  | "ArrowUp" => go (place - 1)
  | "Home" => go 0
  | "End" => go (all.size - 1)
  | "Enter" => match Keys.decides? source.isMac key, item with
    | some isAccepted, .suggestion id => do
      cause .preventDefault
      cause .stopPropagation
      decideListed id isAccepted
    | _, _ => if source.comments.chosen != some item then go place
  | "Escape" => do
    cause .stopPropagation
    cause (.focus "input")
  | _ => if let some action := Keys.takesBack? source.isMac key then
      cause .preventDefault
      Source.perform action

/-- What the person is at, without blanks at its ends. -/
private def subjectOf (editor : Editor) : Span × String :=
  let (start, stop) := editor.subject
  let words := editor.sheet.buffer.slice start stop
  let start := start + (words.takeWhile Char.isWhitespace).copy.length
  let words := words.trimAscii.copy
  ({ start, stop := start + words.length }, words)

/-- Goes to the field for a new comment on what is selected, or else on the word at the caret. What was written in it stays, and
so a comment can get another place before it is sent. -/
private def startNew (file : OpenFile) : Act Source Unit := do
  let (span, words) := subjectOf file.editor
  if words.isEmpty then cause (.notify "Select what you want to say something about.")
  else if Comment.longest < words.length then
    cause (.notify s!"A comment can be about at most {Comment.longest} characters.")
  else
    let field := Field.start file.doc
    let draft : Unsaid := {
      id := "", comment := "", deed := .start file.doc 0 default "", mark := { span }, words, isPlaced := false }
    inFileComments file.doc fun { client, comments, .. } => comments.withDraft (some (draft.place client))
    inComments fun comments =>
      { comments with isOpen := true, isOpenForNow := comments.isOpenForNow || !comments.isOpen, showsDone := false }.write field
        ((comments.text? field).getD "")
    askWhen
    cause (.focus field.name)
    cause (.reveal field.name)

/-- Starts a comment. If nothing is selected and the person is at a comment, this answers it. -/
private def start : Act Source Unit := do
  Source.act (·.commit)
  modify ({ · with completion := none, correction := none })
  Source.lookAround
  let source ← get
  let some file := source.shown? | return
  let chosen := match source.comments.chosen with
    | some (.comment id) => if file.editor.selections.main.isEmpty then (source.comment? id).map (id, ·) else none
    | _ => none
  match chosen with
  | some (id, { done, .. }) => do
    inComments ({ · with isOpen := true, showsDone := done.isSome })
    askWhen
    cause (.focus (Field.answer id).name)
    cause (.reveal (Item.comment id).name)
  | none => startNew file

/-- Goes back from a field to what it is about. -/
private def leave (field : Field) : Act Source Unit :=
  match field with
  | .start _ => cause (.focusUnlessTouch "input")
  | .answer comment | .revise comment _ => focusOn (some (.comment comment))

private def cancel (field : Field) : Act Source Unit := do
  if let .start doc := field then inFileComments doc (·.comments.withDraft none)
  inComments (·.drop field)
  let { comments, .. } ← get
  if comments.isOpenForNow && comments.fields.isEmpty then showList false else leave field

/-- Says what is written in a field. `name` is one that nothing else has. -/
private def submit (field : Field) (name : DeedId) : Act Source Unit := do
  let source ← get
  let text := ((source.comments.text? field).getD "").trimAscii.copy
  if text.isEmpty || Comment.longest < text.length then return
  let some draft := draftIn source field text | return
  if draft.mark.isGone then
    cause (.notify "The text that this is about is gone. Select something else for it, and start the comment again.")
  else
    if let .start doc := field then
      inFileComments doc (·.comments.withDraft none)
      say { draft with id := name, comment := name }
      inComments ({ · with chosen := some (.comment name), isOpenForNow := false })
    else say { draft with id := name }
    inComments (·.drop field)
    leave field

/-- Lets go of everything that the person has written and not said yet. -/
def dropDrafts : Act Source Unit := do
  modify fun source => { source with files := source.files.map fun file => { file with comments := file.comments.withDraft none } }
  inComments ({ · with fields := [] })

/-- What the person has written and not said yet, the last one first. -/
def unfinished (source : Source) : List Unsaid :=
  source.comments.fields.filterMap fun (field, text) => do
    guard !text.isEmpty
    let draft ← draftIn source field text
    match field with
    | .start doc => return { draft with isPlaced := false }.place (← source.file? doc).client
    | _ => return draft

/-- Goes on with what is `unfinished` on another page, which this one takes the place of. `isAtIt` tells whether the person was
writing the first of it. -/
def takeUp (comments : Comments) (unfinished : List Unsaid) (isAtIt : Bool) : Comments :=
  let fields := unfinished.filterMap fun { comment, deed, .. } => match deed with
    | .start doc _ _ text => some (.start doc, text)
    | .answer text => some (.answer comment, text)
    | .revise remark text => some (.revise comment remark, text)
    | .withdraw _ | .settle _ => none
  { comments with
    fields, unopened := unfinished.filter (·.deed matches .start ..), left := if isAtIt then fields.head?.map (·.1) else none }

/-- Uses a key in a field. Those that the list uses too do not get there. -/
private def pressIn (field : Field) (key : Key) (name : DeedId) : Act Source Unit := do
  let source ← get
  if key.key == "Enter" && Keys.isMain source.isMac key.modifiers then
    cause .preventDefault
    cause .stopPropagation
    submit field name
  else if key.key == "Escape" then
    cause .stopPropagation
    if (source.comments.text? field).all (·.trimAscii.isEmpty) then cancel field else leave field
  else if ["ArrowDown", "ArrowUp", "Home", "End"].contains key.key || (Keys.takesBack? source.isMac key).isSome then
    cause .stopPropagation

/-! ### All of it -/

/-- Does what somebody asks for in the list of comments and suggestions. -/
def update (message : Comments.Msg) : Act Source Unit := do
  let { newName := name, .. } ← get
  match message with
  | .toggle => showList !(← get).comments.isOpen
  | .visit => do
    showList true
    let source ← get
    let listed := listed source
    if listed.isEmpty then cause (.notify "There are no comments on this file, and no suggestions.")
    focusOn (source.comments.chosen.filter listed.contains <|> listed[0]?)
  | .toggleDone => inComments fun comments => { comments with showsDone := !comments.showsDone }
  | .start => start
  | .choose item => choose item
  | .press item key => press item key
  | .type field text => modify fun source => { source with comments := source.comments.write field text }
  | .pressIn field key => pressIn field key name
  | .submit field => do
    cause .stopPropagation
    submit field name
  | .cancel field => do
    cause .stopPropagation
    cancel field
  | .settle comment isDone => do
    cause .stopPropagation
    let next := neighbour? (← get) (.comment comment)
    say { id := name, comment, deed := .settle isDone }
    inComments fun comments => { comments with chosen := comments.chosen.filter (· != .comment comment) }
    focusOn next
  | .revise comment remark => do
    cause .stopPropagation
    let field := Field.revise comment remark
    if let some { text, .. } := ((← get).comment? comment).bind (·.remarks.find? (·.id == remark)) then
      inComments (·.write field text)
      cause (.focus field.name)
      cause (.select field.name text.length text.length)
  | .askToWithdraw comment remark => do
    cause .stopPropagation
    inComments ({ · with withdrawing := some (comment, remark) })
    cause (.focus "answer")
  | .keep => do
    let { withdrawing, .. } := (← get).comments
    inComments ({ · with withdrawing := none })
    focusOn (withdrawing.map (.comment ·.1))
  | .withdraw => do
    let source ← get
    if let some (comment, remark) := source.comments.withdrawing then
      let next := neighbour? source (.comment comment)
      inComments ({ · with withdrawing := none })
      say { id := name, comment, deed := .withdraw remark }
      modify fun source => { source with comments := { source.comments with
        fields := source.comments.fields.filter (isAlive source ·.1) } }
      focusOn (if (listed (← get)).contains (.comment comment) then some (.comment comment) else next)
  | .letGo copies => do
    let { returned, .. } := (← get).comments
    if copies then returned.head?.forM fun { text, .. } => cause (.copy text)
    inComments ({ · with returned := returned.tail })
  | .stay => cause .stopPropagation
  | .decide suggestion isAccepted => do
    cause .stopPropagation
    decideListed suggestion isAccepted
  | .decideHere isAccepted => decideHere isAccepted
  | .decideAll author isAccepted => decideAll author isAccepted
  | .openFile _ => return

end Web.Commenting
