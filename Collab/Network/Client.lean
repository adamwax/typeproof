import Collab.Network.Step

namespace Collab

variable {id : DocId} {server : Document} {session : SessionId} {entry : Entry}
  {client : Option Client} {connection : Option Connection} {late : List ClientMessage}

theorem Entry.announce_own (own : entry.origin.session = session) (revision : Revision) :
    entry.announce id revision session = .accepted id revision entry.origin.author entry.origin.time := by
  simp [Entry.announce, own]

theorem Entry.announce_other (other : entry.origin.session ≠ session) (revision : Revision) :
    entry.announce id revision session = .remote id revision entry.op entry.stamp := by
  simp [Entry.announce, other]

/-- A message that fits still does when the client notes something about the disk of the server. -/
theorem Fits.mark {file : Client} {message : ClientMessage} (fits : Fits server session (some file) message)
    (isPostponed : Bool) : Fits server session (some { file with isPostponed }) message := by
  refine fits.imp (fun has => has) fun carries => ?_
  rcases carries with known | ⟨_, eq, awaited⟩
  · exact .inl known
  · obtain rfl := Option.some.inj eq
    exact .inr ⟨_, rfl, awaited⟩

/-- A client stays linked when its user edits. -/
theorem Linked.edit {file : Client} {edit : Submission} {update : Update}
    (linked : Linked id server session (some file) connection late)
    (h : file.edit edit = some update) :
    Linked id server session (some update.client) (connection.map (·.send update.send)) late := by
  obtain ⟨rfl, here, leads, _, unheard⟩ := linked.follows rfl
  obtain ⟨text, pending, known, eq, leads, sends⟩ := Client.edit_spec h leads
  have settled : pending = [] → known.2 = file.base.review := by
    rintro rfl
    rcases sends with ⟨_, new, _⟩ | ⟨_, _, new, _⟩ <;> contradiction
  rw [eq]
  rcases sends with ⟨old, new, send⟩ | ⟨sent, old, new, send⟩
  · have foreign : Foreign session (server.since file.revision) := by
      rcases unheard with foreign | ⟨sent, waits, _⟩
      · exact foreign
      · rw [old] at waits; contradiction
    have awaited : Awaited server session { file with text, pending, known } file.revision edit :=
      .now here.has new
    have fits {message : ClientMessage} (h : Fits server session (some file) message) :
        Fits server session (some { file with text, pending, known }) message := by
      refine h.imp (fun has => has) fun carries => ?_
      rcases carries with known | ⟨waiting, eq, _, _, _, _, moved⟩
      · exact .inl known
      · obtain rfl := Option.some.inj eq
        rw [old] at moved
        contradiction
    refine ⟨?_, ?_, ?_, fun message mem => fits (linked.late message mem)⟩
    · intro _ h
      obtain rfl := Option.some.inj h
      exact ⟨rfl, here, leads, settled, .inl foreign⟩
    · intro live h
      obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
      cases linked.connected eq with
      | @resuming _ sent edits _ =>
        have := Connected.resuming (id := file.doc) (sent := sent) (edits := edits ++ [(file.revision, edit)])
          (client := { file with text, pending, known }) fun _ _ _ =>
            .inl ⟨(file.revision, edit), by simp, awaited⟩
        simpa [Connection.send, submits, send] using this
      | @listening _ edits _ _ heard =>
        have := Connected.listening (id := file.doc) (edits := edits ++ [(file.revision, edit)])
          (client := { file with text, pending, known }) (fun _ _ _ =>
            .inl ⟨(file.revision, edit), by simp, awaited⟩) heard
        simpa [Connection.send, submits, send] using this
    · intro live h message mem
      obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [send] at mem
      rcases List.mem_append.1 mem with mem | mem
      · exact fits (linked.outbox eq message mem)
      · obtain rfl := List.mem_singleton.1 mem
        exact .submit _ (.inr ⟨_, rfl, awaited⟩)
  · have fits {message : ClientMessage} (h : Fits server session (some file) message) :
        Fits server session (some { file with text, pending, known }) message := by
      refine h.imp (fun has => has) fun carries => ?_
      rcases carries with known | ⟨waiting, eq, has, earlier, split, before, moved⟩
      · exact .inl known
      · obtain rfl := Option.some.inj eq
        exact .inr ⟨_, rfl, has, earlier, split, before, by rw [new, ← old, moved]⟩
    have sends {edits : List (Revision × Submission)} {inbox : List ServerMessage} (h : Sends file.doc server session file edits inbox) :
        Sends file.doc server session { file with text, pending, known } edits inbox := by
      intro foreign other waits
      exact (h foreign sent old).imp_left fun ⟨edit, mem, has, earlier, split, before, moved⟩ =>
        ⟨edit, mem, has, earlier, split, before, by rw [new, ← old, moved]⟩
    refine ⟨?_, ?_, ?_, fun message mem => fits (linked.late message mem)⟩
    · intro _ h
      obtain rfl := Option.some.inj h
      exact ⟨rfl, here, leads, settled, by rw [old, ← new] at unheard; exact unheard⟩
    · intro live h
      obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
      cases linked.connected eq with
      | resuming sending => simpa [Connection.send, send] using Connected.resuming (id := file.doc) (sends sending)
      | listening sending heard =>
        simpa [Connection.send, send] using Connected.listening (id := file.doc) (sends sending) heard
    · intro live h message mem
      obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [send] at mem
      exact fits (linked.outbox eq message (by simpa [Connection.send] using mem))

/-- What the client waits for stays what it waits for when it hears of someone else's edit. -/
theorem Awaited.next {file : Client} {revision : Revision} {edit : Submission} {base : Draft} {text : Text} {known : Draft × Review}
    {rest : List Entry} (awaited : Awaited server session file revision edit)
    (since : server.since file.revision = entry :: rest)
    (rest_eq : server.since (file.revision + 1) = rest) (other : entry.origin.session ≠ session) :
    Awaited server session { file with
      revision := file.revision + 1, base, text, known, pending := (file.pending.integrate entry.op).2 } revision edit := by
  obtain ⟨has, earlier, split, before, moved⟩ := awaited
  refine ⟨has, earlier ++ [entry], ?_, by simp [before, other], ?_⟩
  · show _ = _ ++ server.since (file.revision + 1)
    rw [split, since, rest_eq, List.append_assoc]
    rfl
  · show (file.pending.integrate entry.op).2.sent = _
    rw [Pending.sent_integrate, moved, Submission.past_append]
    rfl

/-- A client accepts the oldest message from the server, whatever it is, and stays linked. -/
theorem Linked.receive {subscribed : Bool} {outbox : List ClientMessage} {message : ServerMessage}
    {inbox : List ServerMessage}
    (linked : Linked id server session client
      (some { subscribed, outbox, inbox := message :: inbox }) late) :
    (∃ revision text review, client = none ∧ message = .snapshot id revision text review ∧
      ∀ user, Linked id server session (some { doc := id, user, revision, base := .of (.ofString text) review })
        (some { subscribed, outbox, inbox }) late) ∨
    ∃ file update, client = some file ∧ file.receive message = some update ∧
      Linked id server session (some update.client)
        (some (Connection.send { subscribed, outbox, inbox } update.send)) late := by
  have connected := linked.connected rfl
  generalize eq : ({ subscribed, outbox, inbox := message :: inbox } : Connection) = live at connected
  cases connected with
  | opening => injection eq; contradiction
  | resuming => injection eq; contradiction
  | @loading revision draft here foreign =>
    injection eq with hs ho hi
    obtain ⟨rfl, rfl⟩ := List.cons.inj hi
    subst hs ho
    refine .inl ⟨revision, draft.text.toString, draft.review, rfl, rfl, fun user => ?_⟩
    rw [Text.ofString_toString, Draft.of_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ h
      obtain rfl := Option.some.inj h
      exact ⟨rfl, here, rfl, fun _ => rfl, .inl foreign⟩
    · intro _ h
      obtain rfl := Option.some.inj h
      exact .listening (edits := []) (client := { doc := id, user, revision, base := draft })
        (fun _ _ waits => nomatch waits) (news_catchUp revision)
    · intro _ h _ mem
      obtain rfl := Option.some.inj h
      contradiction
    · intro message mem
      refine (linked.late message mem).imp (fun has => has) fun carries => ?_
      rcases carries with known | ⟨_, eq, _⟩
      · exact .inl known
      · contradiction
  | @listening file edits _ sending heard =>
    injection eq with hs ho hi
    subst hs ho hi
    obtain ⟨rfl, here, leads, settled, unheard⟩ := linked.follows rfl
    by_cases postponed : message = .postponed (some file.doc)
    · subst postponed
      refine .inr ⟨file, _, rfl, by simp only [Client.receive, ↓reduceIte]; rfl, ?_, ?_, ?_, fun message mem =>
        (linked.late message mem).mark true⟩
      · intro _ h
        obtain rfl := Option.some.inj h
        exact ⟨rfl, here, leads, settled, unheard⟩
      · intro _ h
        obtain rfl := Option.some.inj h
        have := Connected.listening (id := file.doc) (server := server) (session := session) (edits := edits)
          (client := file.postpone) (fun _ _ _ => .inr (.inl rfl)) (news_postponed.symm.trans heard)
        simpa [Connection.send] using this
      · intro _ h message mem
        obtain rfl := Option.some.inj h
        exact (linked.outbox rfl message (by simpa [Connection.send] using mem)).mark true
    have still : .postponed (some file.doc) ∈ message :: inbox → .postponed (some file.doc) ∈ inbox :=
      fun mem => (List.mem_cons.1 mem).resolve_left (Ne.symm postponed)
    cases since : server.since file.revision with
    | nil => simp [news_cons postponed, Document.catchUp, since] at heard
    | cons entry rest =>
      obtain ⟨next, followed, there, rest_eq⟩ := here.next since
      rw [news_cons postponed, Document.catchUp_next since rest_eq] at heard
      obtain ⟨rfl, others⟩ := List.cons.inj heard
      rw [since] at unheard
      refine .inr ⟨file, ?_⟩
      by_cases own : entry.origin.session = session
      · rcases unheard with foreign | ⟨sent, waits, before, mine, later, split, _, moved, hb, ha⟩
        · exact absurd own (foreign_cons.1 foreign).1
        cases before with
        | cons first before =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj split
          exact absurd own (foreign_cons.1 hb).1
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj split
          have stamp : entry.stamp =
              { author := entry.origin.author, time := entry.origin.time, effect := .made sent.manner } := by
            rw [Entry.stamp, moved.2]
            rfl
          obtain ⟨pending, send, acknowledged, leads, sends⟩ :=
            Client.acknowledge_spec waits leads (stamp ▸ moved.1 ▸ followed)
          refine ⟨_, rfl, by
            rw [Entry.announce_own own]
            simpa [Client.receive] using acknowledged, ?_⟩
          have fits {message : ClientMessage} (h : Fits server session (some file) message) :
              Fits server session (some { file with
                revision := file.revision + 1, base := next, pending, isPostponed := false
                known := Pending.follow pending file.user next })
                message := by
            refine h.imp (fun has => has) fun carries => ?_
            rcases carries with known | ⟨waiting, eq, has, earlier, split, _⟩
            · exact .inl known
            · obtain rfl := Option.some.inj eq
              refine .inl ⟨has, fun foreign => ?_⟩
              rw [split, since] at foreign
              exact (foreign_cons.1 (foreign_append.1 foreign).2).1 own
          have follows : Follows file.doc server session { file with
              revision := file.revision + 1, base := next, pending, isPostponed := false
              known := Pending.follow pending file.user next } :=
            ⟨rfl, there, leads, fun nothing => by dsimp only [Client.review] at nothing ⊢; rw [nothing, Pending.follow_nil],
              .inl (by rw [← rest_eq] at ha; exact ha)⟩
          rcases sends with ⟨none, rfl⟩ | ⟨edit, new, rfl⟩
          · refine ⟨?_, ?_, ?_, fun message mem => fits (linked.late message mem)⟩
            · intro _ h
              obtain rfl := Option.some.inj h
              exact follows
            · intro _ h
              obtain rfl := Option.some.inj h
              have := Connected.listening (id := file.doc) (server := server) (session := session)
                (edits := edits) (client := { file with
                  revision := file.revision + 1, base := next, pending, isPostponed := false
                  known := Pending.follow pending file.user next })
                (fun _ _ waits => by rw [none] at waits; contradiction) others
              simpa [Connection.send] using this
            · intro _ h message mem
              obtain rfl := Option.some.inj h
              exact fits (linked.outbox rfl message (by simpa [Connection.send] using mem))
          · have awaited : Awaited server session { file with
                revision := file.revision + 1, base := next, pending, isPostponed := false
                known := Pending.follow pending file.user next }
                (file.revision + 1) edit :=
              .now there.has new
            refine ⟨?_, ?_, ?_, fun message mem => fits (linked.late message mem)⟩
            · intro _ h
              obtain rfl := Option.some.inj h
              exact follows
            · intro _ h
              obtain rfl := Option.some.inj h
              have := Connected.listening (id := file.doc) (server := server) (session := session)
                (edits := edits ++ [(file.revision + 1, edit)])
                (client := { file with
                  revision := file.revision + 1, base := next, pending, isPostponed := false
                  known := Pending.follow pending file.user next })
                (fun _ _ _ => .inl ⟨(file.revision + 1, edit), by simp, awaited⟩) others
              simpa [Connection.send, submits] using this
            · intro _ h message mem
              obtain rfl := Option.some.inj h
              rcases List.mem_append.1 mem with mem | mem
              · exact fits (linked.outbox rfl message mem)
              · obtain rfl := List.mem_singleton.1 mem
                exact .submit _ (.inr ⟨_, rfl, awaited⟩)
      · obtain ⟨text, integrated, leads⟩ := Client.integrate_spec leads followed
        refine ⟨_, rfl, by
          rw [Entry.announce_other own]
          simpa [Client.receive] using integrated, ?_⟩
        have shifted := file.pending.sent_integrate entry.op
        have fits {message : ClientMessage} (h : Fits server session (some file) message) :
            Fits server session (some { file with
              revision := file.revision + 1, base := next, text, pending := (file.pending.integrate entry.op).2
              known := (file.pending.integrate entry.op).2.follow file.user next })
              message := by
          refine h.imp (fun has => has) fun carries => ?_
          rcases carries with known | ⟨waiting, eq, awaited⟩
          · exact .inl known
          · obtain rfl := Option.some.inj eq
            exact .inr ⟨_, rfl, awaited.next since rest_eq own⟩
        refine ⟨?_, ?_, ?_, fun message mem => fits (linked.late message mem)⟩
        · intro _ h
          obtain rfl := Option.some.inj h
          refine ⟨rfl, there, leads, fun nothing => by dsimp only [Client.review] at nothing ⊢; rw [nothing, Pending.follow_nil], ?_⟩
          show Foreign session (server.since (file.revision + 1)) ∨ ∃ sent,
            (file.pending.integrate entry.op).2.sent = some sent ∧
              Logged session sent (server.since (file.revision + 1))
          rw [rest_eq]
          rcases unheard with foreign | ⟨sent, waits, before, mine, later, split, mine', moved, hb, ha⟩
          · exact .inl (foreign_cons.1 foreign).2
          · cases before with
            | nil =>
              obtain ⟨rfl, rfl⟩ := List.cons.inj split
              contradiction
            | cons first before =>
              obtain ⟨rfl, rfl⟩ := List.cons.inj split
              exact .inr ⟨_, by rw [shifted, waits]; rfl, before, mine, later, rfl, mine', moved,
                (foreign_cons.1 hb).2, ha⟩
        · intro _ h
          obtain rfl := Option.some.inj h
          have := Connected.listening (id := file.doc) (server := server) (session := session) (edits := edits)
            (inbox := inbox) (client := { file with
              revision := file.revision + 1, base := next, text, pending := (file.pending.integrate entry.op).2
              known := (file.pending.integrate entry.op).2.follow file.user next })
            (by
              intro foreign sent waits
              replace foreign : Foreign session (server.since (file.revision + 1)) := foreign
              replace waits : (file.pending.integrate entry.op).2.sent = some sent := waits
              rw [shifted] at waits
              obtain ⟨old, waits, _⟩ := Option.map_eq_some_iff.1 waits
              rw [rest_eq] at foreign
              rcases sending (by rw [since]; simp [own, foreign]) old waits with ⟨edit, mem, awaited⟩ | late | mem
              · exact .inl ⟨edit, mem, awaited.next since rest_eq own⟩
              · exact .inr (.inl late)
              · exact .inr (.inr (still mem)))
            others
          simpa [Connection.send] using this
        · intro _ h message mem
          obtain rfl := Option.some.inj h
          exact fits (linked.outbox rfl message (by simpa [Connection.send] using mem))

/-- Losing the connection leaves a client linked. -/
theorem Linked.disconnect {live : Connection}
    (linked : Linked id server session client (some live) late) :
    Linked id server session client none (late ++ live.outbox) :=
  ⟨linked.follows, (nomatch ·), (nomatch ·), fun message mem =>
    (List.mem_append.1 mem).elim (linked.late message) (linked.outbox rfl message)⟩

theorem Linked.open (linked : Linked id server session none none late) :
    Linked id server session none (some { outbox := [.openDoc id] }) late := by
  refine ⟨linked.follows, ?_, ?_, linked.late⟩
  · intro _ h
    obtain rfl := Option.some.inj h
    exact .opening
  · intro _ h message mem
    obtain rfl := Option.some.inj h
    obtain rfl := List.mem_singleton.1 mem
    exact .openDoc id

theorem Linked.resume {file : Client} (linked : Linked id server session (some file) none late) :
    Linked id server session (some (file.resume session).1) (some { outbox := [(file.resume session).2] }) late := by
  obtain ⟨rfl, here, leads, settled, unheard⟩ := linked.follows rfl
  unfold Client.resume
  refine ⟨?_, ?_, ?_, fun message mem => (linked.late message mem).mark false⟩
  · intro _ h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, here, leads, settled, unheard⟩
  · intro _ h
    obtain rfl := Option.some.inj h
    refine .resuming (edits := []) (client := { file with isPostponed := false }) fun _ edit waits => ?_
    replace waits : file.pending.sent = some edit := waits
    exact .inl ⟨(file.revision, edit), by simp [waits], .now here.has waits⟩
  · intro _ h message mem
    obtain rfl := Option.some.inj h
    obtain rfl := List.mem_singleton.1 mem
    dsimp only
    cases waits : file.pending.sent with
    | none => exact .resume _ here
    | some edit => exact .resubmit _ here (.inr ⟨_, rfl, .now here.has waits⟩)

/-- What a client sends again is the edit that it waits for. -/
theorem Client.sendAgain_eq_some {file : Client} {message : ClientMessage} (h : file.sendAgain = some message) :
    ∃ sent, file.pending.sent = some sent ∧ .submit file.doc file.revision sent = message := by
  unfold sendAgain at h
  split at h
  · exact Option.map_eq_some_iff.1 h
  · contradiction

/-- Sending an edit again leaves a client linked, however often it does that. -/
theorem Linked.sendAgain {file : Client} (linked : Linked id server session (some file) connection late) :
    Linked id server session (some file) (connection.map (·.send file.sendAgain)) late := by
  obtain ⟨rfl, here, _⟩ := linked.follows rfl
  cases again : file.sendAgain with
  | none => simpa [Connection.send] using linked
  | some message =>
    obtain ⟨sent, waits, rfl⟩ := Client.sendAgain_eq_some again
    have awaited : Awaited server session file file.revision sent := .now here.has waits
    refine ⟨linked.follows, ?_, ?_, linked.late⟩
    · intro _ h
      obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
      cases linked.connected eq with
      | @resuming _ first edits _ =>
        have := Connected.resuming (id := file.doc) (sent := first) (edits := edits ++ [(file.revision, sent)])
          (client := file) fun _ _ _ => .inl ⟨(file.revision, sent), by simp, awaited⟩
        simpa [Connection.send, submits] using this
      | @listening _ edits _ _ heard =>
        have := Connected.listening (id := file.doc) (edits := edits ++ [(file.revision, sent)])
          (client := file) (fun _ _ _ => .inl ⟨(file.revision, sent), by simp, awaited⟩) heard
        simpa [Connection.send, submits] using this
    · intro _ h message mem
      obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
      rcases List.mem_append.1 mem with mem | mem
      · exact linked.outbox eq message mem
      · obtain rfl := List.mem_singleton.1 mem
        exact .submit _ (.inr ⟨_, rfl, awaited⟩)

end Collab
