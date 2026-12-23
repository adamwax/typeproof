import Collab.Network.Step

namespace Collab

variable {id : DocId} {server : Document} {session : SessionId} {client : Option Client}
  {connection : Option Connection} {late : List ClientMessage}

theorem Linked.submitOnce (linked : Linked id server session client connection late)
    {origin : Origin} (own : origin.session = session) {base : Revision} {edit : Submission}
    (carries : Carries server session client base edit) :
    (¬ Foreign session (server.since base) ∧ server.submitOnce origin base edit = (server, some {})) ∨
    ∃ after entry, server.submitOnce origin base edit = (after, some { entry := some entry }) ∧
      server.accept entry = some after ∧ Answers server session client entry := by
  subst own
  unfold Document.submitOnce
  by_cases foreign : Foreign origin.session (server.since base)
  · have unknown : (server.since base).any (·.origin.session = origin.session) = false := by
      simpa [Foreign] using foreign
    rcases carries with ⟨_, known⟩ | ⟨waiting, rfl, has, earlier, split, before, moved⟩
    · exact absurd foreign known
    · obtain ⟨_, here, leads, _⟩ := linked.follows rfl
      obtain ⟨middle, applies⟩ := leads.sent_applies moved
      obtain ⟨final, applies⟩ := Document.rebase_applies applies here.replay_since
      rw [Submission.past, ← Document.rebase_append, ← split] at applies
      obtain ⟨after, accepted⟩ := Document.accept_of_apply
        (entry := { origin, op := Document.rebase edit.op (server.since base), effect := .made edit.manner }) applies
      refine .inr ⟨after, _, ?_, accepted, waiting, _, rfl, moved, ?_, rfl, ?_⟩
      · simp [unknown, Document.submit_eq has.1 has.2 accepted]
      · rw [split] at foreign
        exact (foreign_append.1 foreign).2
      · rw [← Submission.past_append, ← split]
        exact ⟨rfl, rfl⟩
  · have known : (server.since base).any (·.origin.session = origin.session) = true := by
      simpa [Foreign] using foreign
    exact .inl ⟨foreign, by simp [known]⟩

/--
The server never refuses what a client sent. Either the message brings no new edit, or it brings the
one that the client waits for, and the server accepts it.
-/
theorem Linked.serve (linked : Linked id server session client connection late)
    {origin : Origin} (own : origin.session = session) {message : ClientMessage}
    (fits : Fits server session client message) :
    (Known server session message ∧ server.receive id origin message =
      (server, some { messages := server.answer id session message })) ∨
    ∃ after entry, server.receive id origin message =
        (after, some { messages := server.answer id session message, entry := some entry }) ∧
      server.accept entry = some after ∧ Answers server session client entry := by
  cases fits with
  | openDoc => exact .inl ⟨trivial, rfl⟩
  | submit _ carries => exact linked.submitOnce own carries
  | resume _ here => exact .inl ⟨trivial, by simp [Document.receive, Document.textAt, here.draftAt]; rfl⟩
  | @resubmit _ base draft edit here carries =>
    rcases linked.submitOnce (origin := { origin with session }) rfl carries with
      ⟨known, ignored⟩ | ⟨after, entry, submitted, rest⟩
    · exact .inl ⟨known, by simp [Document.receive, Document.textAt, here.draftAt, ignored]; rfl⟩
    · exact .inr ⟨after, entry, by simp [Document.receive, Document.textAt, here.draftAt, submitted]; rfl, rest⟩

/-- A client that sends something new has the file open. -/
theorem Answers.isSome {entry : Entry} (answers : Answers server session client entry) : client.isSome := by
  obtain ⟨_, _, rfl, _⟩ := answers
  rfl

/-- A client stays linked when the server accepts the edit in its oldest message. -/
theorem Linked.deliver_new {subscribed : Bool} {message : ClientMessage} {outbox : List ClientMessage}
    {inbox : List ServerMessage} {after : Document} {entry : Entry}
    (linked : Linked id server session client
      (some { subscribed, outbox := message :: outbox, inbox }) late)
    (accepted : server.accept entry = some after) (answers : Answers server session client entry) :
    Linked id after session client
      (some (Connection.hear {
          subscribed := subscribed || message.subscribes
          outbox
          inbox := inbox ++ server.answer id session message }
        (entry.announce id after.revision session))) late := by
  have accept := linked.accept accepted (.inr answers)
  obtain ⟨waiting, sent, rfl, _, _, own, _⟩ := answers
  have known {base : Revision} (has : server.Has base) : ¬ Foreign session (after.since base) := by
    rw [Document.since_accept accepted has.2]
    simp [own]
  have fits := linked.outbox rfl message (List.mem_cons_self ..)
  have connected := linked.connected rfl
  generalize eq : ({ subscribed, outbox := message :: outbox, inbox } : Connection) = live
    at connected
  cases connected with
  | @resuming _ sent edits _ =>
    injection eq with hs ho hi
    obtain ⟨rfl, rfl⟩ := List.cons.inj ho
    subst hs hi
    obtain ⟨_, here, _⟩ := linked.follows rfl
    have := accept.deliver (said := []) (.inl ⟨rfl, by cases sent <;> simp [Known, known here.has]⟩)
    simpa [Connection.hear, ClientMessage.subscribes, Document.answer,
      Document.catchUp_accept accepted here.has] using this
  | @listening _ edits =>
    injection eq with hs ho hi
    subst hs hi
    cases edits with
    | nil => contradiction
    | cons edit edits =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj ho
      have has : server.Has edit.1 := by
        cases fits with
        | submit _ carries => rcases carries with ⟨has, _⟩ | ⟨_, _, has, _⟩ <;> exact has
      have := accept.deliver (said := []) (.inl ⟨rfl, known has⟩)
      simpa [Connection.hear, ClientMessage.subscribes, Document.answer] using this

/--
A client with no message on its way in either direction and nothing to send again has the server's text, and knows what
people suggest in it.
-/
theorem Linked.same {subscribed : Bool}
    (linked : Linked id server session client (some { subscribed, outbox := [], inbox := [] }) late) :
    ∃ file, client = some file ∧ server.since file.revision = [] ∧ (file.sendAgain = none →
      file.text = server.text ∧ file.review = server.draft.review ∧
        file.revision = server.revision ∧ file.pending = []) := by
  have connected := linked.connected rfl
  generalize eq : ({ subscribed, outbox := [], inbox := [] } : Connection) = live at connected
  cases connected with
  | opening | loading | resuming => injection eq; contradiction
  | @listening file edits _ sends heard =>
    injection eq with hs ho hi
    subst hi
    obtain ⟨_, here, leads, settled, _⟩ := linked.follows rfl
    have empty : server.since file.revision = [] := by simpa [news, Document.catchUp] using heard.symm
    refine ⟨file, rfl, empty, fun done => ?_⟩
    have none : edits = [] := by simpa [submits] using ho.symm
    subst none
    have waits : file.pending.sent = none := by
      cases waits : file.pending.sent with
      | none => rfl
      | some sent =>
        rcases sends (by simp [empty]) sent waits with ⟨_, mem, _⟩ | postponed | mem
        · contradiction
        · simp [Client.sendAgain, postponed, waits] at done
        · contradiction
    have synced := Pending.eq_nil_of_sent waits
    rw [synced] at leads
    have replayed := here.replay_since
    rw [empty] at replayed
    have same : file.base = server.draft := Option.some.inj replayed
    refine ⟨?_, by rw [settled synced, same], ?_, synced⟩
    · exact leads.symm.trans (congrArg _ same)
    have first : @LE.le Nat _ server.start file.revision := here.first
    have last : @LE.le Nat _ file.revision (server.start + server.log.size) := here.last
    have length := congrArg List.length empty
    rw [Document.since_eq, List.length_drop, Array.length_toList] at length
    change @Eq Nat _ (server.start + server.log.size)
    simp only [List.length_nil] at length
    omega

end Collab
