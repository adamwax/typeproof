import Std.Data.HashMap
import Collab.Account
import Collab.Comment
import Web.Clock
import Web.Event
import Web.Proposal
import Web.Unsent

/-! What people say about the text of a project, as its page knows it. What they suggest in it is listed along with that. -/

namespace Web

open Collab

/-- A comment as it is listed. -/
structure Listed where
  id : CommentId
  comment : Comment
  mark : Mark
  /-- Whether the server has not confirmed all of it. -/
  isUnsaid : Bool
deriving Repr, BEq, Inhabited

/-- Something that the list beside the source can have. -/
inductive Item where
  | comment (id : CommentId)
  | suggestion (id : SuggestionId)
deriving Repr, BEq, Inhabited

/-- What effects call it in the list. -/
def Item.name : Item → String
  | .comment id => s!"comment {id}"
  | .suggestion { author, name } => s!"suggestion {name} of {author}"

/-- What is said about one file that is open. -/
structure FileComments where
  marks : ClientMarks := {}
  /-- What the person has done and the server has not confirmed, the oldest first. -/
  unsaid : List Unsaid := []
  /-- The one of them that has gone out over this connection. -/
  sent : Option DeedId := none
  /-- Whether the server could not save that one when it last tried. -/
  isPostponed : Bool := false
  /-- A new comment that the person is writing. -/
  draft : Option Unsaid := none
  /-- How much people suggest in the file. -/
  suggestions : Nat := 0
  /-- Changes whenever the comments and suggestions are to be listed in another way. Most edits only move them. -/
  version : Nat := 0
deriving Inhabited

namespace FileComments

/-- Takes over what has changed about the comments, and has them listed again. -/
private def renew (file : FileComments) : FileComments := { file with version := file.version + 1 }

/-- Takes over that people suggest something else in the file now. -/
def know (file : FileComments) (review : Review) : FileComments := { file with suggestions := Proposal.countIn review }.renew

private def goneIn (file : FileComments) : Nat :=
  file.marks.shown.countP (·.2.isGone) + file.unsaid.countP (·.mark.isGone) + (file.draft.toList.countP (·.mark.isGone))

/-- Takes over what an edit has moved. That only counts as a change once the words of some comment are gone. -/
private def movedTo (old new : FileComments) : FileComments :=
  if old.goneIn == new.goneIn then new else new.renew

/-- Takes along what the server does not know yet when the text on screen changes. -/
private def follow (file : FileComments) (op : Op) : FileComments :=
  if file.unsaid.isEmpty && file.draft.isNone then file
  else { file with unsaid := file.unsaid.map (·.follow op), draft := file.draft.map (·.follow op) }

/-- The person has made an edit. -/
def edit (file : FileComments) (op : Op) : FileComments :=
  file.movedTo ({ file with marks := file.marks.edit op }.follow op)

/-- Somebody else has made an edit. It is `change` for the text on screen, and leaves these edits unconfirmed. -/
def integrate (file : FileComments) (op change : Op) (pending : Pending) : FileComments :=
  file.movedTo ({ file with marks := file.marks.integrate op pending }.follow change)

/-- The server has confirmed the edit that was `sent`, which makes this client of the one before. -/
def acknowledge (file : FileComments) (sent : Op) (client : Client) : FileComments :=
  { file with
    marks := file.marks.acknowledge sent client.pending
    unsaid := file.unsaid.map (·.place client)
    draft := file.draft.map (·.place client) }

/-- The server has said where some comments are. -/
def learn (file : FileComments) (news : Marks) (pending : Pending) : FileComments :=
  { file with marks := file.marks.learn news pending }.renew

/-- Lets go of comments that are not in this file any more. -/
def keep (file : FileComments) (stays : CommentId → Bool) : FileComments :=
  { file with marks := file.marks.filter stays }.renew

/-- Starts over with the text that the server has sent to this `client`, after the one that was `shown`. Where the comments are in it, the
server is about to say. If it `differs` from the one that the server had before, the server finds nothing any more that was placed in
that. -/
def reload (file : FileComments) (client : Client) (shown : Text) (differs : Bool) : FileComments :=
  let lose (unsaid : Unsaid) : Unsaid :=
    let position := min unsaid.mark.span.start client.text.length
    { unsaid with mark := { span := { start := position, stop := position }, isGone := true } }
  let isSame := shown == client.text
  let move (unsaid : Unsaid) : Unsaid :=
    let unsaid := if differs then unsaid.unplace else unsaid
    if isSame then unsaid.place client else lose unsaid
  { file with
    marks := {}, sent := if differs then none else file.sent
    unsaid := file.unsaid.map move, draft := file.draft.map move }.renew

/-- The person does something with a comment. -/
def say (file : FileComments) (unsaid : Unsaid) : FileComments :=
  { file with unsaid := file.unsaid ++ [unsaid] }.renew

/-- The server has answered for something, or never will. -/
def settle (file : FileComments) (deed : DeedId) : FileComments :=
  let isSent := file.sent == some deed
  { file with
    unsaid := file.unsaid.filter (·.id != deed)
    sent := if isSent then none else file.sent
    isPostponed := file.isPostponed && !isSent }.renew

/-- The server cannot save now what has gone out. -/
def putOff (file : FileComments) : FileComments :=
  if file.sent.isNone || file.isPostponed then file else { file with isPostponed := true }.renew

def withDraft (file : FileComments) (draft : Option Unsaid) : FileComments := { file with draft }.renew

/-- The new comment as it is with this text. -/
def draftWith? (file : FileComments) (text : String) : Option Unsaid :=
  match file.draft with
  | some draft@{ deed := .start doc revision span _, .. } => some { draft with deed := .start doc revision span text }
  | _ => none

/-- Where every comment is. That also goes for those that the server does not know yet. -/
def places (file : FileComments) : Array (CommentId × Mark) :=
  let { shown, .. } := file.marks
  file.unsaid.foldl (init := shown) fun places { comment, deed, mark, .. } =>
    if deed matches .start .. && !shown.any (·.1 == comment) then places.push (comment, mark) else places

/-- A comment after what `user` has just done with it, where `known` is what the server has confirmed. What the server does not
have yet has no time. -/
def now? (file : FileComments) (user : UserId) (id : CommentId) (known : Option Comment) : Option Comment :=
  if file.unsaid.isEmpty then known
  else
    let own := file.unsaid.filter (·.comment == id)
    own.foldl (init := known <|> own.findSome? started) fun comment { id, deed, .. } => comment.bind (·.after id user 0 deed)
where
  started : Unsaid → Option Comment
    | { id, deed := .start doc _ _ text, words, .. } =>
      some { doc, words, remarks := [{ id, author := user, time := 0, text }] }
    | _ => none

/-- All comments in the order of the text, as they are after what `user` has just done. -/
def listed (file : FileComments) (all : Std.HashMap CommentId Comment) (user : UserId) : Array Listed :=
  let isBefore (one other : CommentId × Mark) : Bool :=
    let (one, other) := (one.2.span, other.2.span)
    one.start < other.start || one.start == other.start && one.stop ≤ other.stop
  ((file.places.toList.mergeSort isBefore).filterMap fun (id, mark) =>
    (file.now? user id all[id]?).map fun comment =>
      { id, comment, mark, isUnsaid := file.unsaid.any (·.comment == id) }).toArray

end FileComments

/-- What the person can write in beside the source. -/
inductive Field where
  /-- A new comment on this file. -/
  | start (doc : DocId)
  | answer (comment : CommentId)
  /-- Something that the person said before. -/
  | revise (comment : CommentId) (remark : DeedId)
deriving Repr, BEq, Inhabited

/-- What effects call it. -/
def Field.name : Field → String
  | .start _ => "new comment"
  | .answer comment => s!"answer to {comment}"
  | .revise _ remark => s!"another text for {remark}"

/-- Something that the person has written and that nobody else gets to see. -/
structure Returned where
  text : String
  reason : String
deriving Repr, BEq, Inhabited

/-- What people say in the project, and how it is shown. -/
structure Comments where
  user : UserId := ""
  role : Role := .viewer
  /-- What the server has confirmed. -/
  all : Std.HashMap CommentId Comment := ∅
  /-- How many comments of each file are not done. -/
  counts : Std.HashMap DocId Nat := ∅
  /-- Whether they are listed beside the source. -/
  isOpen : Bool := false
  /-- Whether that is only so because the person has started a comment. The list closes again if they cancel that. -/
  isOpenForNow : Bool := false
  /-- Whether those are listed that are done, and not the others. -/
  showsDone : Bool := false
  /-- What the person is at. That is the comment or the suggestion whose words the caret is in, or another one that was chosen in the
  list since the caret last moved. -/
  chosen : Option Item := none
  /-- Where the caret was then, and whether that was before what is struck out there. -/
  caret : Option (DocId × Nat × Bool) := none
  /-- What the person is writing, the last one first. -/
  fields : List (Field × String) := []
  /-- What the person is asked about before it is deleted. -/
  withdrawing : Option (CommentId × DeedId) := none
  /-- What the person gets back, one after another. -/
  returned : List Returned := []
  /-- New comments that the person was writing on the page before this one. They wait until their files are open. -/
  unopened : List Unsaid := []
  /-- The field that the person was in on that page, until it is there again. -/
  left : Option Field := none
  /-- When everything was said, as the clocks here show it. -/
  moments : Std.HashMap Time Moment := ∅
  now : Moment := default
  isAmerican : Bool := false
  /-- Changes along with everything here that the list shows, except for what is written in its fields, which show that by
  themselves. -/
  version : Nat := 0
deriving Inhabited

namespace Comments

inductive Msg where
  /-- Lists the comments beside the source, or stops that. -/
  | toggle
  /-- Goes to the list. -/
  | visit
  /-- Changes between the comments that are done and the others. -/
  | toggleDone
  /-- Starts a comment on what is selected in the source. If nothing is, and the person is at a comment, this answers it. -/
  | start
  | choose (item : Item)
  /-- A key was pressed on something in the list. -/
  | press (item : Item) (key : Key)
  | type (field : Field) (text : String)
  | pressIn (field : Field) (key : Key)
  /-- Sends what is written in a field. -/
  | submit (field : Field)
  | cancel (field : Field)
  | settle (comment : CommentId) (isDone : Bool)
  | revise (comment : CommentId) (remark : DeedId)
  | askToWithdraw (comment : CommentId) (remark : DeedId)
  /-- The answer to whether to delete something is no. -/
  | keep
  | withdraw
  /-- Accepts or rejects a suggestion in the list, and goes on to what comes after it. -/
  | decide (suggestion : SuggestionId) (isAccepted : Bool)
  /-- Accepts or rejects what is suggested in the selected text, or else what the person is at. -/
  | decideHere (isAccepted : Bool)
  /-- Accepts or rejects all that people suggest in the file, or all that one of them does. -/
  | decideAll (author : Option UserId) (isAccepted : Bool)
  /-- Lets go of something that came back to the person, who may want a copy of it. -/
  | letGo (copies : Bool)
  /-- The pointer was pressed on something inside of a comment, which does not choose the comment. -/
  | stay
  | openFile (doc : DocId)
deriving Inhabited

def canComment (comments : Comments) : Bool := comments.role.covers .commenter

/-- Whether the person can accept a suggestion, or reject it. They can always take back what they suggest themselves. -/
def canDecide (comments : Comments) (suggestion : SuggestionId) (isAccepted : Bool) : Bool :=
  comments.role.covers .editor || !isAccepted && suggestion.author == comments.user

/-- What effects call the button for something that came back to the person. -/
def returnedName : String := "copy returned"

def text? (comments : Comments) (field : Field) : Option String := comments.fields.lookup field

def write (comments : Comments) (field : Field) (text : String) : Comments :=
  { comments with fields := (field, text) :: comments.fields.filter (·.1 != field) }

def drop (comments : Comments) (field : Field) : Comments :=
  { comments with fields := comments.fields.filter (·.1 != field) }

/-- Whether the person is writing something about a comment. -/
def isWriting (comments : Comments) (comment : CommentId) : Bool :=
  comments.fields.any fun
    | (.answer other, text) => other == comment && !text.isEmpty
    | (.revise other _, _) => other == comment
    | (.start _, _) => false

/-- Whether something would be lost if the page went away now. -/
def hasDrafts (comments : Comments) : Bool :=
  !comments.returned.isEmpty || comments.fields.any (!·.2.trimAscii.isEmpty)

/-- Takes in what people have said, with `none` for what is deleted. -/
def learn (comments : Comments) (areAll : Bool) (news : List (CommentId × Option Comment)) : Comments :=
  let all := news.foldl (init := if areAll then ∅ else comments.all) fun all (id, comment) => match comment with
    | some comment => all.insert id comment
    | none => all.erase id
  let counts := all.fold (init := ∅) fun counts _ { doc, done, .. } =>
    if done.isSome then counts else counts.alter doc fun count => some (count.getD 0 + 1)
  { comments with all, counts }

/-- Every time at which something was said or done with a comment that the clock has not been asked about. -/
def unknownTimesOf (comments : Comments) (comment : Comment) : List Time :=
  let { remarks, done, .. } := comment
  (done.toList.map (·.2) ++ remarks.flatMap fun remark => remark.time :: remark.revised.toList).filter
    (!comments.moments.contains ·)

def unknownTimes (comments : Comments) : List Time :=
  comments.all.fold (init := []) fun times _ comment => comments.unknownTimesOf comment ++ times

/-- The comments of a file that are to be listed. One that the person is writing about stays there, whatever others do. -/
def shownIn (comments : Comments) (file : FileComments) : Array Listed :=
  (file.listed comments.all comments.user).filter fun { id, comment, .. } =>
    comment.done.isSome == comments.showsDone || comments.isWriting id

/-- How many comments of a file are not done, and how much people suggest in it. -/
def countIn (comments : Comments) (doc : DocId) (file : FileComments) : Nat :=
  file.suggestions + if file.unsaid.isEmpty then comments.counts.getD doc 0
    else (file.listed comments.all comments.user).countP (·.comment.done.isNone)

/-- Whether a comment shows in the text. -/
private def isTinted (comments : Comments) (file : FileComments) (id : CommentId) : Bool :=
  comments.chosen == some (.comment id) || (file.now? comments.user id comments.all[id]?).any (·.done.isNone)

/-- What the caret is at: the innermost comment around it, or else a suggestion. `isBefore` tells whether it is before what is struck
out there. -/
def at? (comments : Comments) (file : FileComments) (suggested : Suggested) (caret : Nat) (isBefore : Bool) : Option Item :=
  let comment? := file.places.foldl (init := none) fun (best : Option (CommentId × Nat)) (id, { span, isGone }) =>
    if isGone || caret < span.start || span.stop < caret || best.any (·.2 ≤ span.length) || !comments.isTinted file id then best
    else some (id, span.length)
  match suggested.at? caret isBefore, comment? with
  | some (suggestion, length), some (id, size) => some (if size < length then .comment id else .suggestion suggestion)
  | some (suggestion, _), none => some (.suggestion suggestion)
  | none, comment? => comment?.map (.comment ·.1)

/-- The words from `first` to `last` that somebody has commented on, and whether each belongs to the comment that the person is
at. That one comes last, and so nothing covers it. -/
def tints (comments : Comments) (file : FileComments) (first last : Nat) : Array (Span × Bool) :=
  let isIn : Mark → Bool | { span, isGone } => !isGone && first < span.stop && span.start ≤ last
  let known := file.places.filterMap fun (id, mark) =>
    if isIn mark && comments.isTinted file id then some (mark.span, file.draft.isNone && comments.chosen == some (.comment id))
    else none
  let (here, others) := known.partition (·.2)
  others ++ here ++ (file.draft.filter (isIn ·.mark)).toArray.map (·.mark.span, true)

end Comments

end Web
