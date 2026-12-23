import Collab.Client.Lemmas
import Collab.Document.History
import Collab.Network

namespace Collab

variable {id : DocId} {server after : Document} {session : SessionId} {entry : Entry}

/-- None of these edits came from this session. -/
def Foreign (session : SessionId) (entries : List Entry) : Prop :=
  ∀ entry ∈ entries, entry.origin.session ≠ session

@[simp]
theorem foreign_nil : Foreign session [] := by simp [Foreign]

@[simp]
theorem foreign_cons {rest : List Entry} :
    Foreign session (entry :: rest) ↔ entry.origin.session ≠ session ∧ Foreign session rest := by
  simp [Foreign]

@[simp]
theorem foreign_append {first second : List Entry} :
    Foreign session (first ++ second) ↔ Foreign session first ∧ Foreign session second := by
  simp [Foreign, or_imp, forall_and]

namespace Document

variable {doc : Document} {revision : Revision}

/-- The edits since `revision` are in the log. -/
def Has (doc : Document) (revision : Revision) : Prop :=
  doc.start ≤ revision ∧ revision ≤ doc.revision

theorem At.has {draft : Draft} (here : doc.At revision draft) : doc.Has revision :=
  ⟨here.first, here.last⟩

theorem Has.accept (has : doc.Has revision) (h : doc.accept entry = some after) :
    after.Has revision :=
  ⟨(accept_spec h).2.2.1 ▸ has.1, revision_accept h ▸ Nat.le_succ_of_le has.2⟩

theorem catchUp_accept (h : doc.accept entry = some after) (has : doc.Has revision) (id : DocId)
    (session : SessionId) :
    after.catchUp id session revision =
      doc.catchUp id session revision ++ [entry.announce id after.revision session] := by
  have : revision + 1 + (doc.since revision).length = after.revision := by
    rw [since_eq, List.length_drop, Array.length_toList, revision_accept h]
    have first : @LE.le Nat _ doc.start revision := has.1
    have last : @LE.le Nat _ revision (doc.start + doc.log.size) := has.2
    change @Eq Nat _ (doc.start + doc.log.size + 1)
    omega
  simp [catchUp, since_accept h has.2, List.zipIdx_append, this]

theorem catchUp_next {rest : List Entry} (eq : doc.since revision = entry :: rest)
    (next : doc.since (revision + 1) = rest) (id : DocId) (session : SessionId) :
    doc.catchUp id session revision =
      entry.announce id (revision + 1) session :: doc.catchUp id session (revision + 1) := by
  simp [catchUp, eq, next]

end Document

/-- The edit, moved past others that were accepted before it. -/
def Submission.past (edit : Submission) (entries : List Entry) : Submission :=
  { edit with op := Document.rebase edit.op entries }

theorem Submission.past_append (edit : Submission) (first second : List Entry) :
    edit.past (first ++ second) = (edit.past first).past second := by
  simp [past, Document.rebase_append]

/-- Whether the server has accepted this edit as `entry`, with nothing else between that and its last move. -/
def Entry.Is (entry : Entry) (edit : Submission) : Prop :=
  entry.op = edit.op ∧ entry.effect = .made edit.manner

/-- One of these edits is `sent`, moved past those before it, and the others are not from this session. -/
def Logged (session : SessionId) (sent : Submission) (entries : List Entry) : Prop :=
  ∃ before entry after, entries = before ++ entry :: after ∧ entry.origin.session = session ∧
    entry.Is (sent.past before) ∧ Foreign session before ∧ Foreign session after

/--
How a client stands to the server. Its `base` is what the server had at the revision that the client has
seen. The log has at most one edit that the client made and has not heard of: the one it waits for.
-/
structure Follows (id : DocId) (server : Document) (session : SessionId) (client : Client) : Prop where
  doc : client.doc = id
  here : server.At client.revision client.base
  leads : client.pending.Leads client.base.text client.text
  settled : client.pending = [] → client.review = client.base.review
  unheard : Foreign session (server.since client.revision) ∨
    ∃ sent, client.pending.sent = some sent ∧ Logged session sent (server.since client.revision)

/--
`edit`, made at revision `base`, is the one that the client waits for: it becomes the client's `sent`
when it moves past the edits that the client has heard of since.
-/
def Awaited (server : Document) (session : SessionId) (client : Client) (base : Revision) (edit : Submission) :
    Prop :=
  server.Has base ∧ ∃ earlier, server.since base = earlier ++ server.since client.revision ∧
    Foreign session earlier ∧ client.pending.sent = some (edit.past earlier)

/-- What is true of an edit once a client has sent it: the log has it, or the client waits for it. -/
def Carries (server : Document) (session : SessionId) (client : Option Client) (base : Revision)
    (edit : Submission) : Prop :=
  (server.Has base ∧ ¬ Foreign session (server.since base)) ∨
    ∃ waiting, client = some waiting ∧ Awaited server session waiting base edit

/-- What is true of a message once a client has sent it. -/
inductive Fits (server : Document) (session : SessionId) (client : Option Client) :
    ClientMessage → Prop
  | openDoc (id : DocId) : Fits server session client (.openDoc id)
  | submit (id : DocId) {base : Revision} {edit : Submission} (carries : Carries server session client base edit) :
      Fits server session client (.submit id base edit)
  | resume (id : DocId) {base : Revision} {draft : Draft} (here : server.At base draft) :
      Fits server session client (.resume session id base draft.text.fingerprint none)
  | resubmit (id : DocId) {base : Revision} {draft : Draft} {edit : Submission} (here : server.At base draft)
      (carries : Carries server session client base edit) :
      Fits server session client (.resume session id base draft.text.fingerprint (some edit))

def submits (id : DocId) (edits : List (Revision × Submission)) : List ClientMessage :=
  edits.map fun (base, edit) => .submit id base edit

/-- What the server says on a connection, without its answers to edits that it could not save. -/
def news (id : DocId) (inbox : List ServerMessage) : List ServerMessage :=
  inbox.filter (· ≠ .postponed (some id))

@[simp]
theorem news_append {first second : List ServerMessage} :
    news id (first ++ second) = news id first ++ news id second := List.filter_append ..

@[simp]
theorem news_postponed {rest : List ServerMessage} : news id (.postponed (some id) :: rest) = news id rest := by
  simp [news]

theorem news_cons {message : ServerMessage} {rest : List ServerMessage} (other : message ≠ .postponed (some id)) :
    news id (message :: rest) = message :: news id rest := by
  simp [news, other]

/--
The edit that the client waits for is among `edits`, unless the log has it, or the server could not save it. Then the client
knows that, or hears it from the `inbox`.
-/
def Sends (id : DocId) (server : Document) (session : SessionId) (client : Client) (edits : List (Revision × Submission))
    (inbox : List ServerMessage) : Prop :=
  Foreign session (server.since client.revision) → ∀ sent, client.pending.sent = some sent →
    (∃ edit ∈ edits, Awaited server session client edit.1 edit.2) ∨
      client.isPostponed = true ∨ .postponed (some id) ∈ inbox

/-- The states of a client's connection. -/
inductive Connected (id : DocId) (server : Document) (session : SessionId) :
    Option Client → Connection → Prop
  | opening : Connected id server session none { outbox := [.openDoc id] }
  | loading {revision : Revision} {draft : Draft} (here : server.At revision draft)
      (foreign : Foreign session (server.since revision)) :
      Connected id server session none {
        subscribed := true
        outbox := []
        inbox := .snapshot id revision draft.text.toString draft.review :: server.catchUp id session revision }
  | resuming {client : Client} {sent : Option Submission} {edits : List (Revision × Submission)}
      (sends : Sends id server session client (sent.toList.map (client.revision, ·) ++ edits) []) :
      Connected id server session (some client) {
        outbox := .resume session id client.revision client.base.text.fingerprint sent :: submits id edits }
  | listening {client : Client} {edits : List (Revision × Submission)} {inbox : List ServerMessage}
      (sends : Sends id server session client edits inbox)
      (heard : news id inbox = server.catchUp id session client.revision) :
      Connected id server session (some client) { subscribed := true, outbox := submits id edits, inbox }

/-- Everything that is true of a client and the server at all times. -/
structure Linked (id : DocId) (server : Document) (session : SessionId) (client : Option Client)
    (connection : Option Connection) (late : List ClientMessage) : Prop where
  follows {open' : Client} : client = some open' → Follows id server session open'
  connected {live : Connection} : connection = some live → Connected id server session client live
  outbox {live : Connection} : connection = some live →
    ∀ message ∈ live.outbox, Fits server session client message
  late : ∀ message ∈ late, Fits server session client message

end Collab
