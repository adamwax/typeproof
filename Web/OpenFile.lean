import Collab.Client
import Web.Comments
import Web.EditorView
import Web.Finder
import Web.LastPlace

/-! A file that is open for editing, with what the server knows of it and what it has yet to hear. -/

namespace Web

open Collab


/-- Something in the list beside the source. -/
inductive ListEntry where
  | comment (comment : Listed)
  | suggestion (proposal : Proposal)
deriving Repr, Inhabited

namespace ListEntry

def item : ListEntry → Item
  | .comment { id, .. } => .comment id
  | .suggestion { id, .. } => .suggestion id

/-- Where its words start in the text. -/
def start : ListEntry → Nat
  | .comment { mark, .. } => mark.span.start
  | .suggestion proposal => proposal.start

end ListEntry

/-- Whether the server has heard of something. -/
inductive Telling where
  /-- It has to hear of every edit made here before, because this can be about one of them. -/
  | waiting
  | told
  /-- That happened over a connection that is gone now. -/
  | unclear
deriving BEq, Repr, Inhabited

/-- What the person has decided about suggestions, until the server has done it. -/
structure Ruling where
  decision : Decision
  telling : Telling := .waiting
  /-- Whether the person has taken it back. The server does what they have decided all the same, and then hears of that. -/
  isRevoked : Bool := false
  /-- The revision that the server has made with it, if it still has to take that back. -/
  revision : Option Revision := none
deriving Repr, Inhabited

/-- A file that is open, with what the server knows of it. -/
structure OpenFile where
  client : Client
  editor : Editor
  comments : FileComments := {}
  /-- What the person has decided and the server has not done yet, the oldest first. -/
  rulings : List Ruling := []
  /-- How many more steps the person wants to go back, while the server still has to take back a decision. -/
  waitingSteps : Nat := 0
  /-- What the browser's storage has of the edits that the server has not confirmed. -/
  backup : Backup := .none
  /-- Why the server does not take the first of the edits that it lacks. Its own text of the file comes right after the reason. -/
  refusal : Option String := none
  /-- Whether the server has another text of the file than the one that it has here. That one is on its way, and until it comes, nothing
  goes out that is about this one. -/
  differs : Bool := false
  /-- How far down the view was when this file was last on screen. -/
  top : Float := 0
  notes : Array LineNote := #[]
  /-- The text that the last compile started from, and the edits made since. -/
  compiled : Option (Buffer × Array Op) := none
  /-- Whether people can have suggested something in it that the server has not told, because the person was not to know. Until it has,
  they cannot write in it. -/
  lacksReview : Bool := false
deriving Inhabited

namespace OpenFile

def doc (file : OpenFile) : DocId := file.client.doc

/-- Whether the server has every edit made here. -/
def isSynced (file : OpenFile) : Bool := file.client.pending.isEmpty

/-- Whether an edit made here, or something said here, has not reached the server yet. -/
def hasUnsaved (file : OpenFile) : Bool := !file.isSynced || !file.comments.unsaid.isEmpty

/-- Whether some of that waits until the server can save it. -/
def isStalled (file : OpenFile) : Bool := file.client.isPostponed || file.comments.isPostponed

/-- Whether the server or the browser's storage has all of that. What the person has decided about suggestions is only on this page until
the server has done it, and so is a text of which the server has another one. -/
def isKept (file : OpenFile) : Bool := file.rulings.isEmpty && !file.differs && (!file.hasUnsaved || file.backup.isComplete)

/-- Whether edits are waiting already until the browser's storage gets them. -/
def isWaiting (file : OpenFile) : Bool :=
  file.hasUnsaved && file.backup matches .none | .writing true | .stored true | .clearing

/-- Notes that the browser's storage lacks something. -/
def outdated (file : OpenFile) : OpenFile := { file with backup := file.backup.outdated }

/-- Takes over the client after its unconfirmed edits have changed. -/
def advance (file : OpenFile) (client : Client) : OpenFile := { file.outdated with client }

/-- The file once a composition has ended that is under way. -/
def settled (file : OpenFile) : OpenFile :=
  let (editor, edit) := file.editor.commit
  if edit.op.isEmpty then file
  else match file.client.edit edit with
    | some { client, .. } => { file with editor, client }
    | none => file

/-- Moves everything that marks a place in the file, except what the editor looks after. -/
def follow (file : OpenFile) (op : Op) : OpenFile :=
  { file with
    notes := file.notes.map fun note => { note with position := shift op note.position .before }
    compiled := file.compiled.map fun (text, ops) => (text, ops.push op) }

/-- The position now of a line, counted from zero, as it was when the last compile started. -/
def positionOf (file : OpenFile) (line : Nat) : Nat :=
  match file.compiled with
  | some (text, ops) => ops.foldl (fun position op => shift op position .before) (text.lineStart line)
  | none => file.editor.sheet.buffer.lineStart line

/-- Where the caret is, and whether that is before what is struck out there. -/
def caret (file : OpenFile) : DocId × Nat × Bool :=
  let { head, isBefore, .. } := file.editor.selections.main
  (file.doc, head, isBefore)

/-- Where a place in the server's copy of the text is in this one, which may be ahead of it. -/
def here (file : OpenFile) (position : Nat) : Nat :=
  file.client.pending.foldl (fun position edit => shift edit.op position .before) position

/-- Where a place in this text is in the server's copy. -/
def there (file : OpenFile) (position : Nat) : Nat :=
  (file.client.pending.map (·.op)).foldr shiftBack position

/-- Where the person is in the file, if it is scrolled as far as in the frame. -/
def placeIn (file : OpenFile) (frame : Frame) : LastPlace :=
  let { client := { doc, revision, .. }, editor := { sheet, selections, .. }, .. } := file
  let height := Frame.rowHeight.toFloat
  let downTo (position : Nat) : Float := (sheet.place position).row.toFloat * height - frame.top
  let caret := selections.main.head
  let isInView := 0 ≤ downTo caret && downTo caret + height ≤ frame.height
  let steady := if isInView then caret else sheet.positionAt frame.firstRow 0
  let mark (position : Nat) : Landmark := { Landmark.of sheet.buffer position with position := file.there position }
  { doc, revision, caret := mark caret, isAhead := file.here (file.there caret) != caret, steady := mark steady
    down := downTo steady }

/-- Goes back to a place in the file. `change` is how the server's text has changed since then, if this is known. -/
def returnTo (file : OpenFile) (place : LastPlace) (change : Option Op) : OpenFile :=
  let { sheet, .. } := file.editor
  let change := if place.revision == file.client.revision then some [] else change
  let caret := place.caret.find sheet.buffer change (if place.isAhead then .after else .before)
  let steady := if place.steady == place.caret then caret else place.steady.find sheet.buffer change
  { file with
    editor := file.editor.select (.single (.caret caret))
    top := max 0 ((sheet.place steady).row.toFloat * Frame.rowHeight.toFloat - place.down) }

/-! ### Decisions about suggestions -/

/-- What the server is to do about something that the person has decided. -/
private def messageFor (file : OpenFile) : Ruling → ClientMessage
  | { revision := some revision, .. } => .reopen file.doc revision
  | { decision := { which, isAccepted := true }, .. } => .accept file.doc which
  | { decision := { which, .. }, .. } => .reject file.doc which

/-- Whether the server still has to take back something that the person has decided. What they did before that can only be taken back
once their suggestions are there again. -/
def isReopening (file : OpenFile) : Bool := file.rulings.any (·.isRevoked)

/-- What people suggest in the file. What the person has decided about does not count any more. -/
def suggestions (file : OpenFile) : Array Proposal :=
  let decided := file.rulings.foldl (init := (∅ : Std.HashSet SuggestionId)) fun decided { decision, isRevoked, .. } =>
    if isRevoked then decided else decided.insertMany decision.which
  Proposal.ofReview file.client.review (!decided.contains ·)

/-- One of them. -/
def suggestion? (file : OpenFile) (id : SuggestionId) : Option Proposal :=
  if file.rulings.any fun { decision, isRevoked, .. } => !isRevoked && decision.which.contains id then none
  else (Proposal.ofReview file.client.review (· == id))[0]?

/-- What people suggest in the selected text, or else what the person is at. That can also be `chosen` in the list. -/
def suggestionsHere (file : OpenFile) (chosen : Option Item) : List SuggestionId :=
  let { sheet := { suggested, .. }, selections, .. } := file.editor
  let selected := (selections.inOrder.map (·.1)).filter (!·.isEmpty)
  if selected.isEmpty then
    let { head, isBefore, .. } := selections.main
    let here := match chosen with
      | some (.suggestion id) => some id
      | _ => (suggested.at? head isBefore).map Prod.fst
    (here.filter fun id => (file.suggestion? id).isSome).toList
  else
    let here := Std.HashSet.ofArray (selected.flatMap fun selection => suggested.within selection.start selection.stop)
    ((file.suggestions.map (·.id)).filter here.contains).toList

/-- What is listed beside the file, in the order of the text. -/
def entries (file : OpenFile) (comments : Comments) : Array ListEntry :=
  let said := (comments.shownIn file.comments).map ListEntry.comment
  if comments.showsDone then said
  else ((said.toList).merge (file.suggestions.map ListEntry.suggestion).toList fun one other => one.start ≤ other.start).toArray

/-- Has the server do something that the person has decided. It can be on its way there already, if they have taken it back since. -/
private def rule (file : OpenFile) (decision : Decision) : OpenFile :=
  let isIt (ruling : Ruling) : Bool := ruling.decision == decision && ruling.revision.isNone
  { file with rulings :=
      if file.rulings.any isIt then file.rulings.map fun ruling => if isIt ruling then { ruling with isRevoked := false } else ruling
      else file.rulings ++ [{ decision }] }

/-- The person accepts or rejects suggestions. -/
def decide (file : OpenFile) (decision : Decision) : OpenFile :=
  { file with editor := { file.editor with history := file.editor.history.decide decision file.editor.selections } }.rule decision

/-- What the server is to hear now of what the person has decided. -/
def tellRulings (file : OpenFile) : OpenFile × List ClientMessage :=
  let waiting := file.rulings.filter (·.telling == .waiting)
  if waiting.isEmpty || !file.isSynced then (file, [])
  else
    let tell (ruling : Ruling) : Ruling := if ruling.telling == .waiting then { ruling with telling := .told } else ruling
    ({ file with rulings := file.rulings.map tell }, waiting.map file.messageFor)

/-- Notes that the connection is gone over which the server has heard of decisions. -/
private def doubtRulings (file : OpenFile) : OpenFile :=
  let doubt (ruling : Ruling) : Ruling := if ruling.telling == .told then { ruling with telling := .unclear } else ruling
  { file with rulings := file.rulings.map doubt }

/-- Takes in that the server has told everything that has happened before this connection. So it has not heard of what is still
unclear. -/
def clearRulings (file : OpenFile) : OpenFile :=
  { file with rulings := file.rulings.filterMap fun ruling =>
      if ruling.telling != .unclear then some ruling
      else if ruling.isRevoked && ruling.revision.isNone then none
      else some { ruling with telling := .waiting } }

/-- Takes in what the server has done for this person with the edit that made `revision`. If they have taken it back meanwhile, the
server has to do that, too. -/
def hearRuling (file : OpenFile) (effect : Collab.Effect) (revision : Revision) : OpenFile :=
  let without (isIt : Ruling → Bool) : Option (List Ruling × Ruling × List Ruling) :=
    match file.rulings.span (!isIt ·) with
    | (before, ruling :: after) => some (before, ruling, after)
    | (_, []) => none
  let settle (which : List SuggestionId) (isAccepted : Bool) : OpenFile :=
    let note (file : OpenFile) (decision : Decision) : OpenFile :=
      { file with editor := { file.editor with history := file.editor.history.note decision revision } }
    match without fun { decision, revision, .. } =>
        revision.isNone && decision.isAccepted == isAccepted && which.any decision.which.contains with
    | some (before, { decision, isRevoked := true, .. }, after) =>
      { file with rulings := before ++ { decision, isRevoked := true, revision := some revision } :: after }
    | some (before, { decision, .. }, after) => note { file with rulings := before ++ after } decision
    | none => note file { which, isAccepted }
  match effect with
  | .accepted which => settle which true
  | .rejected which => settle which false
  | .reopened _ => match without (·.revision.isSome) with
    | some (before, _, after) => { file with rulings := before ++ after }
    | none => file
  | _ => file

/-- Forgets what the server is not going to do, and keeps the rest. -/
def keepRulings (file : OpenFile) (stays : Ruling → Bool) : OpenFile :=
  let (rulings, others) := file.rulings.partition stays
  if others.isEmpty then file
  else { file with rulings, editor := { file.editor with history := others.foldl (·.giveUp ·.decision) file.editor.history } }

/-- Forgets what the person has decided, because they may not do that any more. -/
def forgetDecisions (file : OpenFile) : OpenFile :=
  { file with rulings := [], waitingSteps := 0, editor := { file.editor with history := file.editor.history.forgetDecisions } }

/-- Forgets what people say and suggest, because the person may not know that any more. They cannot write any more either. -/
def withoutSuggestions (file : OpenFile) : OpenFile :=
  let client := file.client.withoutSuggestions
  { file with
    client, lacksReview := false, editor := { file.editor with composition := none }.know client.draft
    comments := ((file.comments.keep fun _ => false).withDraft none).know client.review }

/-- Goes on over a new connection, and says what the server is asked about the file by somebody with this role. It has to hear first
which session goes on. If they may not make the edit any more that was on its way, it only tells whether it has that. -/
def resume (file : OpenFile) (session : SessionId) (role : Role) : OpenFile × List ClientMessage :=
  let (client@{ doc, user, revision, .. }, message) := file.client.resume session
  let mayGoOn := role.covers (message.needs user)
  let startsOver := if mayGoOn then file.lacksReview && file.isSynced else !role.covers .commenter
  ({ file.doubtRulings with client, differs := false },
    (if mayGoOn then message else .resume session doc revision client.base.text.fingerprint none) ::
      if startsOver then [.openDoc doc] else [])

/-- Forgets decisions about suggestions that are not there any more, because somebody else was faster. -/
def dropStale (file : OpenFile) : OpenFile :=
  if file.rulings.isEmpty || file.rulings.any (·.revision.isSome) then file
  else
    let ids := Std.HashSet.ofList file.client.review.ids
    file.keepRulings (·.decision.which.any ids.contains)

/-- Takes the last step back if that was a decision, or makes the next one again. -/
def reconsider? (file : OpenFile) (undoing : Bool) : Option OpenFile :=
  (file.editor.reconsider? undoing).map fun (editor, decision, revision) =>
    let file := { file with editor }
    let revoke (ruling : Ruling) : Option Ruling :=
      if ruling.decision != decision || ruling.revision.isSome then some ruling
      else if ruling.telling == .waiting then none
      else some { ruling with isRevoked := true }
    if !undoing then file.rule decision
    else if revision.isNone then { file with rulings := file.rulings.filterMap revoke }
    else { file with rulings := file.rulings ++ [{ decision, isRevoked := true, revision }] }

end OpenFile

/-- Where someone was in a file. -/
structure Spot where
  doc : DocId
  selection : Selection
  /-- How far down the view was. -/
  top : Float
  /-- What they were looking for there. -/
  finder : Option Finder := none
deriving Inhabited

end Web
