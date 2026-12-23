import Collab.Client
import Collab.Codec

/-! What the server has not confirmed, in the form that the browser's storage keeps. -/

namespace Web

open Collab

/-- Something that someone has done with a comment, as long as the server has not confirmed it. -/
structure Unsaid where
  id : DeedId
  comment : CommentId
  deed : Deed
  /-- Where the words of a new comment are in this client's text. -/
  mark : Mark := default
  /-- What the words were at first that the comment is about. -/
  words : String := ""
  /-- Whether the server can find the words of a new comment. It cannot as long as they may be a part of edits that it has not
  confirmed. -/
  isPlaced : Bool := true
deriving Repr, BEq, Inhabited

namespace Unsaid

def message (unsaid : Unsaid) : ClientMessage := .comment unsaid.id unsaid.comment unsaid.deed

/-- What the person has written for it. -/
def text? (unsaid : Unsaid) : Option String :=
  match unsaid.deed with
  | .start _ _ _ text | .answer text | .revise _ text => some text
  | .withdraw _ | .settle _ => none

def follow (unsaid : Unsaid) (op : Op) : Unsaid :=
  { unsaid with mark := unsaid.mark.follow op.replacements }

/-- Says where its words are in the server's text, once that is the same as the client's. The server knows where they have gone
since. -/
def place (unsaid : Unsaid) (client : Client) : Unsaid :=
  match unsaid.deed with
  | .start doc _ _ text =>
    if unsaid.isPlaced || unsaid.mark.isGone || !client.pending.isEmpty then unsaid
    else { unsaid with deed := .start doc client.revision unsaid.mark.span text, isPlaced := true }
  | _ => unsaid

/-- Notes that the server has another text now than the one in which it could find the words of a new comment. -/
def unplace (unsaid : Unsaid) : Unsaid :=
  if unsaid.deed matches .start .. then { unsaid with isPlaced := false } else unsaid

/-- Whether its words were gone before the server had them. -/
def isLost (unsaid : Unsaid) (client : Client) : Bool :=
  !unsaid.isPlaced && unsaid.mark.isGone && client.pending.isEmpty

/-- A new comment that the person was still writing when another page took the place of theirs, in this client's text. The
words only have the same place if the text is the same. -/
def reopen (unsaid : Unsaid) (client : Client) : Unsaid :=
  match unsaid.deed with
  | .start _ revision span _ =>
    if !unsaid.isPlaced then unsaid
    else if client.revision == revision && client.pending.isEmpty then { unsaid with mark := { span } }
    else
      let position := min span.start client.text.length
      { unsaid with mark := { span := { start := position, stop := position }, isGone := true } }
  | _ => unsaid

/-- What goes out first of all that somebody has said, if that can go out. The rest waits for the answer, because people answer
their own comments too, and the server may not be able to save the first one yet. -/
def first? (all : List Unsaid) : Option Unsaid := all.head?.filter (·.isPlaced)

end Unsaid

/-- What the browser's storage has of some edits. `isBehind` tells whether more has happened since they were handed over. -/
inductive Backup where
  | none
  /-- The browser is writing them. -/
  | writing (isBehind : Bool)
  | stored (isBehind : Bool)
  /-- The browser is taking them out. -/
  | clearing
  /-- The browser could not do what it was asked last. -/
  | failed
deriving BEq, Repr, Inhabited

namespace Backup

/-- Whether the edits outlast the page. -/
def isComplete (backup : Backup) : Bool := backup == .stored false

/-- Notes that something more has happened. -/
def outdated : Backup → Backup
  | .writing _ => .writing true
  | .stored _ => .stored true
  | backup => backup

/-- Takes in what has come of what the browser was asked last. -/
def written (backup : Backup) (succeeded : Bool) : Backup :=
  match backup with
  | .writing isBehind => if succeeded then .stored isBehind else .failed
  | .clearing => if succeeded then .none else .failed
  | backup => backup

/-- Whether the browser has something to do now, if the edits have to be kept or not. While it is at work, it is asked for nothing
more. What it does after that has everything that has happened meanwhile, so a slow disk is one step behind and not many. The `last`
time, before the page can go away, nothing waits. -/
def isDue (backup : Backup) (isNeeded isLast : Bool) : Bool :=
  match backup with
  | .none => isNeeded
  | .writing isBehind => isLast && (isBehind || !isNeeded)
  | .stored isBehind => isBehind || !isNeeded
  | .clearing => isLast && isNeeded
  | .failed => true

end Backup

/-- A file with something that the server has not confirmed, and all that another page needs to send it. -/
structure Unsent where
  user : UserId
  project : ProjectId
  projectName : String
  fileName : String
  /-- What the server knows these edits by. -/
  session : SessionId
  client : Client
  /-- What was done with comments, the oldest first. -/
  unsaid : List Unsaid := []
deriving Inhabited

namespace Unsent

/-- What the browser's storage has them under. -/
def key (edits : Unsent) : String := s!"{edits.session} {edits.client.doc}"

/-- The file whose edits are stored under a key. That is all a page knows of those that it cannot read. -/
def docOf (key : String) : DocId := ((key.splitOn " ").getLast?).getD ""

/-- What the person hears about edits that this page cannot read. -/
def newerWords : String := "Some of your last changes were made with a newer version of Typeproof and come back with it."

/-- Whether the server has every edit, so that only something about comments is left. -/
def isSaid (edits : Unsent) : Bool := edits.client.pending.isEmpty

/-- The edits once the person has typed something more at a position of the text. -/
def writeOn (edits : Unsent) (position : Nat) (text : String) : Unsent :=
  match edits.client.edit { op := [.retain position, .insert text] } with
  | some { client, .. } => { edits with client }
  | none => edits

/-- What the person has written and the server lacks, as the name and the text of a file. If only comments are left, those are all that is
in it, unless the server lacks the `whole` text. -/
def asFile (edits : Unsent) (whole : Bool := false) : String × String :=
  let said := edits.unsaid.filterMap fun unsaid => unsaid.text?.map fun text => s!"“{unsaid.words}”: {text}\n"
  if edits.isSaid && !whole then (s!"Comments on {edits.fileName}.txt", "\n".intercalate said)
  else
    let asides := (String.join said).splitOn "\n" |>.filter (!·.isEmpty) |>.map (s!"% {·}\n")
    (edits.fileName, edits.client.text.toString ++ String.join asides)

open Codec

instance : Codec Unsaid where
  bytes unsaid := bytes (unsaid.id, unsaid.comment, unsaid.deed, unsaid.mark, unsaid.words, unsaid.isPlaced)
  read input position :=
    (read input position).map fun ((id, comment, deed, mark, words, isPlaced), next) =>
      ({ id, comment, deed, mark, words, isPlaced }, next)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

/-- The edits that the server had not confirmed, as earlier versions of the page have stored them. -/
private inductive Queue where
  | synced
  | awaiting (sent : Op)
  | buffering (sent buffer : Op)

private def Queue.toList : Queue → List Op
  | .synced => []
  | .awaiting sent => [sent]
  | .buffering sent buffer => [sent, buffer]

private instance : Codec Queue where
  bytes
    | .synced => tagged 0 .empty
    | .awaiting sent => tagged 1 (bytes sent)
    | .buffering sent buffer => tagged 2 (bytes (sent, buffer))
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => some (.synced, position)
    | 1 => (read input position).map fun (sent, next) => (.awaiting sent, next)
    | 2 => (read input position).map fun ((sent, buffer), next) => (.buffering sent buffer, next)
    | _ => none
  read_bytes value before after := by cases value <;> simp

/-- Takes an edit back. Nobody knows what it had deleted, so other characters stand in for that until the server has confirmed
the edit. -/
private def backwards (op : Op) : Op := op.map fun
  | .retain count => .retain count
  | .insert text => .delete text.length
  | .delete count => .insert ("".pushn '\uFFFD' count)

/-- Whose edits they are, and where they belong: the project, its name, the name of the file, and the session. -/
private abbrev Address := UserId × ProjectId × String × String × SessionId

/-- What is stored: first the text and what people suggest in it as the server has them, and then the edits. -/
private abbrev Stored := (Nat × DocId × Revision × String × Review × Pending) × Address × List Unsaid

/-- What is stored begins with this. Earlier versions of the page began with the length of a text, and none is as long. -/
private def beginning : Nat := 2 ^ 40

def toBytes (edits : Unsent) : ByteArray :=
  let { user, project, projectName, fileName, session, client := { doc, revision, base, pending, .. }, unsaid } := edits
  encode (((beginning, doc, revision, base.text.toString, base.review, pending), (user, project, projectName, fileName, session),
    unsaid) : Stored)

/-- What earlier versions of the page have stored of a file: the text with the edits, and the edits. -/
private abbrev Earlier := String × DocId × Revision × Queue

private def ofEarlier : Earlier × Address → List Unsaid → Option Unsent
  | ((text, doc, revision, queue), (user, project, projectName, fileName, session)), unsaid => do
    let pending := queue.toList.map fun op => { op : Submission }
    let base ← pending.foldrM (fun edit text => (backwards edit.op).apply text) (.ofString text)
    return {
      user, project, projectName, fileName, session, unsaid, client := ← Client.ofPending doc user revision { text := base } pending }

/-- Reads what this version of the page or an earlier one has stored. -/
def ofBytes (data : ByteArray) : Option Unsent :=
  match (decode data : Option Stored) with
  | some ((start, doc, revision, text, review, pending), (user, project, projectName, fileName, session), unsaid) => do
    guard (start == beginning)
    return {
      user, project, projectName, fileName, session, unsaid
      client := ← Client.ofPending doc user revision (.of (.ofString text) review) pending }
  | none =>
    match (decode data : Option ((Earlier × Address) × List Unsaid)) with
    | some (earlier, unsaid) => ofEarlier earlier unsaid
    | none => (decode data : Option (Earlier × Address)).bind (ofEarlier · [])

end Unsent

end Web
