import Collab.Draft

namespace Collab

/-- One edit with the effect of both, if they are of the same kind and bring nothing back. -/
def Submission.join? (first second : Submission) : Option Submission :=
  let both : Submission := { first with op := first.op.compose second.op }
  match first.manner, second.manner with
  | .edit [], .edit [] => some both
  | .suggest name false [], .suggest other false [] => if name == other then some both else none
  | _, _ => none

/-- The same edit from somebody who can change nothing for good. What it puts in can be words that they have struck out, and those come
back. -/
def Submission.suggesting (edit : Submission) (name : String) (areApart : Bool := false) : Submission :=
  match edit.manner with
  | .suggest .. => edit
  | .edit brings =>
    let come := (edit.op.map fun | .insert text => text.length | _ => 0).sum
    { edit with manner := .suggest name areApart (if brings.isEmpty && 0 < come then [.here come none] else brings) }

/-- Local edits that the server has not confirmed, the oldest first. That one is on its way, and the others wait until it is
acknowledged. -/
abbrev Pending := List Submission

namespace Pending

/-- The edit that is waiting for an acknowledgement. -/
def sent (pending : Pending) : Option Submission := pending.head?

/-- Makes an edit a part of the last one, if that is still here and of the same kind, and if both are as good in one as they are one
after the other. -/
def join? (pending : Pending) (edit : Submission) (isAsGood : Submission → Bool) : Option Pending :=
  match pending.reverse with
  | last :: sent :: before => ((last.join? edit).filter isAsGood).map fun whole => (whole :: sent :: before).reverse
  | _ => none

/-- Moves someone else's edit past the pending edits, and the pending edits past that edit. -/
def integrate (op : Op) (pending : Pending) : Op × Pending :=
  go op pending []
where
  go : Op → Pending → Pending → Op × Pending
    | op, [], done => (op, done.reverse)
    | op, edit :: rest, done =>
      let moved := op.transform edit.op
      go moved.1 rest ({ edit with op := moved.2 } :: done)

/-- What an edit of `user` makes of a file. Nobody knows yet when that will be. -/
def after (user : UserId) (draft : Draft) (edit : Submission) : Draft :=
  (draft.follow edit.op { author := user, time := 0, effect := .made edit.manner }).getD draft

/-- What a file is before the last pending edit of `user`, and what people suggest in it after all of them. -/
def follow (pending : Pending) (user : UserId) (base : Draft) : Draft × Review :=
  if pending.isEmpty || base.review.isEmpty && pending.all (·.manner == default) then (base, base.review) else
  let (previous, now) := pending.foldl (init := (base, base)) fun (_, draft) edit => (draft, after user draft edit)
  (previous, now.review)

end Pending

/-- One client's copy of a file. -/
structure Client where
  doc : DocId
  user : UserId
  revision : Revision
  /-- What the server has at that revision. -/
  base : Draft
  pending : Pending := []
  /-- Whether the server could not save the first of them when it last tried. -/
  isPostponed : Bool := false
  /-- The text with the pending edits. -/
  text : Text := base.text
  /-- What the file is before the last pending edit, and what people suggest in that text. -/
  known : Draft × Review := (base, base.review)
deriving Repr, DecidableEq, Inhabited

/-- What an edit or a message does to a client. -/
structure Update where
  client : Client
  /-- Turns the text from before into the new text. An editor that applies it stays in step. -/
  change : Op := []
  send : Option ClientMessage := none
deriving Repr, Inhabited

namespace Client

/-- What people suggest in the text with the pending edits. -/
def review (client : Client) : Review := client.known.2

/-- The file with the pending edits. -/
def draft (client : Client) : Draft := .of client.text client.review

/-- The same copy for somebody who may not know what people suggest. -/
def withoutSuggestions (client : Client) : Client :=
  let base := Draft.of client.base.text []
  { client with base, known := client.pending.follow client.user base }

/-- The same copy once its pending edits only suggest something, each place on its own. The server must have none of those that would
have changed the text for good. The names start with `name`. -/
def suggesting (client : Client) (name : String) : Client :=
  let pending : Pending := client.pending.zipIdx.map fun (edit, index) =>
    edit.suggesting s!"{name}-{index}" (areApart := true)
  { client with pending, known := pending.follow client.user client.base }

/-- The client of someone who has made some edits that the server has not confirmed. Fails when one of them reaches past the end of
the text. -/
def ofPending (doc : DocId) (user : UserId) (revision : Revision) (base : Draft) (pending : Pending) : Option Client :=
  (pending.foldlM (fun text (edit : Submission) => edit.op.apply text) base.text).map fun text =>
    { doc, user, revision, base, pending, text, known := pending.follow user base }

/-- Makes a local edit. Fails when the edit reaches past the end of the text. -/
def edit (client : Client) (edit : Submission) : Option Update :=
  (edit.op.apply client.text).map fun text =>
    let review := client.review.after (.made edit.manner) client.user 0 edit.op client.text
    let previous := client.known.1
    let joined? := client.pending.join? edit fun whole =>
      previous.review.after (.made whole.manner) client.user 0 whole.op previous.text == review
    { client := { client with
        text, pending := joined?.getD (client.pending ++ [edit])
        known := (if joined?.isSome then previous else client.draft, review) }
      change := edit.op
      send := if client.pending.isEmpty then some (.submit client.doc client.revision edit) else none }

/-- The server accepted the edit that was sent. The next one goes out. -/
def acknowledge (client : Client) (revision : Revision) (author : UserId) (time : Time) : Option Update :=
  match client.pending with
  | [] => none
  | sent :: pending =>
    if revision = client.revision + 1 then
      (client.base.follow sent.op { author, time, effect := .made sent.manner }).map fun base => {
        client := { client with revision, base, pending, isPostponed := false, known := Pending.follow pending client.user base }
        send := (Pending.sent pending).map (.submit client.doc revision) }
    else none

/-- Applies someone else's edit. -/
def integrate (client : Client) (revision : Revision) (op : Op) (stamp : Stamp) : Option Update :=
  if revision = client.revision + 1 then
    let (change, pending) := client.pending.integrate op
    (client.base.follow op stamp).bind fun base => (change.apply client.text).map fun text =>
      { client := { client with revision, base, pending, text, known := pending.follow client.user base }, change }
  else none

/-- The server could not save the edit that was sent. -/
def postpone (client : Client) : Client := { client with isPostponed := true }

/--
Handles a message from the server. Fails when the message does not follow from what the client has
seen, which means the file must be opened again. A snapshot replaces the text and drops the pending
edits. The server sends one when it refuses an edit.
-/
def receive (client : Client) : ServerMessage → Option Update
  | .accepted doc revision author time =>
    if doc = client.doc then client.acknowledge revision author time else some { client }
  | .remote doc revision op stamp =>
    if doc = client.doc then client.integrate revision op stamp else some { client }
  | .snapshot doc revision text review =>
    if doc = client.doc then
      some {
        client := { doc, user := client.user, revision, base := .of (.ofString text) review }
        change := [.delete client.text.length, .insert text] }
    else some { client }
  | .postponed doc => some { client := if doc = some client.doc then client.postpone else client }
  | _ => some { client }

/-- What sends the edit again that the server could not save, if there is one. -/
def sendAgain (client : Client) : Option ClientMessage :=
  if client.isPostponed then client.pending.sent.map (.submit client.doc client.revision) else none

/-- Goes on over a new connection after the old one was lost, and says what comes first on it. That brings the edit along which is
waiting for an acknowledgement, also if the server could not save it before. -/
def resume (client : Client) (session : SessionId) : Client × ClientMessage :=
  ({ client with isPostponed := false },
    .resume session client.doc client.revision client.base.text.fingerprint client.pending.sent)

end Client

end Collab
