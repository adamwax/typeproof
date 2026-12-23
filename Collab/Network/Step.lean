import Collab.Network.Linked

namespace Collab

variable {id : DocId} {server after : Document} {session : SessionId} {entry : Entry}
  {client next : Option Client} {connection : Option Connection} {late : List ClientMessage}

theorem Entry.announce_ne (entry : Entry) (revision : Revision) :
    entry.announce id revision session ≠ .postponed (some id) := by
  unfold announce
  split <;> exact ServerMessage.noConfusion

theorem news_catchUp (revision : Revision) :
    news id (server.catchUp id session revision) = server.catchUp id session revision := by
  refine List.filter_eq_self.2 fun message mem => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  exact decide_eq_true (Entry.announce_ne _ _)

theorem Fits.imp {message : ClientMessage} (fits : Fits server session client message)
    (here : ∀ {revision draft}, server.At revision draft → after.At revision draft)
    (carries : ∀ {base edit}, Carries server session client base edit → Carries after session next base edit) :
    Fits after session next message := by
  cases fits with
  | openDoc id => exact .openDoc id
  | submit id h => exact .submit id (carries h)
  | resume id h => exact .resume id (here h)
  | resubmit id h carried => exact .resubmit id (here h) (carries carried)

/-- An edit that the client sends at the revision it has seen. -/
theorem Awaited.now {client : Client} {edit : Submission} (has : server.Has client.revision)
    (waits : client.pending.sent = some edit) : Awaited server session client client.revision edit :=
  ⟨has, [], rfl, foreign_nil, waits⟩

theorem Awaited.accept {client : Client} {base : Revision} {edit : Submission}
    (awaited : Awaited server session client base edit) (accepted : server.accept entry = some after)
    (seen : client.revision ≤ server.revision) : Awaited after session client base edit := by
  obtain ⟨has, earlier, split, foreign, moved⟩ := awaited
  refine ⟨has.accept accepted, earlier, ?_, foreign, moved⟩
  rw [Document.since_accept accepted has.2, Document.since_accept accepted seen, split,
    List.append_assoc]

/-- `entry` is the edit that the client waits for, and the log did not have it. -/
def Answers (server : Document) (session : SessionId) (client : Option Client) (entry : Entry) :
    Prop :=
  ∃ waiting sent, client = some waiting ∧ waiting.pending.sent = some sent ∧
    Foreign session (server.since waiting.revision) ∧ entry.origin.session = session ∧
    entry.Is (sent.past (server.since waiting.revision))

/-- A client stays linked when the server accepts someone else's edit or the one the client waits for. -/
theorem Linked.accept (linked : Linked id server session client connection late)
    (accepted : server.accept entry = some after)
    (whose : entry.origin.session ≠ session ∨ Answers server session client entry) :
    Linked id after session client
      (connection.map (·.hear (entry.announce id after.revision session))) late := by
  have seen {open' : Client} (h : client = some open') : open'.revision ≤ server.revision :=
    (linked.follows h).here.last
  have fits {message : ClientMessage} (h : Fits server session client message) :
      Fits after session client message := by
    refine h.imp (·.accept accepted) fun carries => ?_
    rcases carries with ⟨has, own⟩ | ⟨waiting, eq, awaited⟩
    · refine .inl ⟨has.accept accepted, fun foreign => own ?_⟩
      rw [Document.since_accept accepted has.2] at foreign
      exact (foreign_append.1 foreign).1
    · exact .inr ⟨waiting, eq, awaited.accept accepted (seen eq)⟩
  have sends {open' : Client} {edits : List (Revision × Submission)} {inbox : List ServerMessage} (h : client = some open')
      (sends : Sends id server session open' edits inbox) : Sends id after session open' edits inbox := by
    intro foreign sent waits
    rw [Document.since_accept accepted (seen h)] at foreign
    exact (sends (foreign_append.1 foreign).1 sent waits).imp_left fun ⟨edit, mem, awaited⟩ =>
      ⟨edit, mem, awaited.accept accepted (seen h)⟩
  refine ⟨?_, ?_, ?_, fun message mem => fits (linked.late message mem)⟩
  · intro open' h
    obtain ⟨doc, here, leads, settled, unheard⟩ := linked.follows h
    refine ⟨doc, here.accept accepted, leads, settled, ?_⟩
    rw [Document.since_accept accepted here.last]
    rcases whose with other | ⟨waiting, sent, eq, waits, foreign, own, moved⟩
    · rcases unheard with foreign | ⟨sent, waits, before, own, rest, split, mine, moved, hb, ha⟩
      · exact .inl (by simp [foreign, other])
      · exact .inr ⟨sent, waits, before, own, rest ++ [entry], by simp [split], mine, moved, hb,
          by simp [ha, other]⟩
    · obtain rfl : open' = waiting := Option.some.inj (h.symm.trans eq)
      exact .inr ⟨sent, waits, _, entry, [], rfl, own, moved, foreign, foreign_nil⟩
  · intro live h
    obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
    cases linked.connected eq with
    | opening => exact .opening
    | @loading revision draft here foreign =>
      have other : entry.origin.session ≠ session := by
        rcases whose with other | ⟨_, _, eq, _⟩
        · exact other
        · contradiction
      have := Connected.loading (id := id) (here.accept accepted) (session := session) (by
        rw [Document.since_accept accepted here.last]; simp [foreign, other])
      rw [Document.catchUp_accept accepted here.has] at this
      exact this
    | resuming sending => exact .resuming (sends rfl sending)
    | listening sending heard =>
      refine .listening (fun foreign sent waits => (sends rfl sending foreign sent waits).imp_right
        (·.imp_right (List.mem_append_left _))) ?_
      rw [news_append, heard, news_cons (Entry.announce_ne _ _),
        Document.catchUp_accept accepted (linked.follows rfl).here.has]
      rfl
  · intro live h message mem
    obtain ⟨old, eq, rfl⟩ := Option.map_eq_some_iff.1 h
    refine fits (linked.outbox eq message ?_)
    unfold Connection.hear at mem
    split at mem <;> exact mem

/-- What the server answers to a message, apart from news of the edit that the message may carry. -/
def Document.answer (doc : Document) (id : DocId) (session : SessionId) :
    ClientMessage → List ServerMessage
  | .openDoc _ => [.snapshot id doc.revision doc.text.toString doc.draft.review]
  | .resume _ _ revision _ _ => doc.catchUp id session revision
  | _ => []

/-- If the message carries an edit, the log has it. -/
def Known (server : Document) (session : SessionId) : ClientMessage → Prop
  | .submit _ base _ | .resume _ _ base _ (some _) => ¬ Foreign session (server.since base)
  | _ => True

/--
A client stays linked when the server gets a message that brings no new edit, and also when it could not save the new
one and says so.
-/
theorem Linked.deliver {subscribed : Bool} {message : ClientMessage} {outbox : List ClientMessage}
    {inbox said : List ServerMessage}
    (linked : Linked id server session client
      (some { subscribed, outbox := message :: outbox, inbox }) late)
    (known : said = [] ∧ Known server session message ∨
      said = [.postponed (some id)] ∧ client.isSome) :
    Linked id server session client
      (some {
        subscribed := subscribed || message.subscribes
        outbox
        inbox := inbox ++ (server.answer id session message ++ said) }) late := by
  have quiet : news id said = [] := by rcases known with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [news]
  refine ⟨linked.follows, ?_, ?_, linked.late⟩
  · intro live h
    obtain rfl := Option.some.inj h
    have connected := linked.connected rfl
    generalize eq : ({ subscribed, outbox := message :: outbox, inbox } : Connection) = live
      at connected
    cases connected with
    | opening =>
      injection eq with hs ho hi
      obtain ⟨rfl, rfl⟩ := List.cons.inj ho
      subst hs hi
      obtain rfl : said = [] := known.elim (·.1) fun known => absurd known.2 (by simp)
      have nothing := server.since_revision
      have := Connected.loading (id := id) (session := session) server.at_revision (by simp [nothing])
      simpa [Document.catchUp, nothing, Document.answer, Document.text, ClientMessage.subscribes] using this
    | loading =>
      injection eq with hs ho hi
      contradiction
    | @resuming open' sent edits sends =>
      injection eq with hs ho hi
      obtain ⟨rfl, rfl⟩ := List.cons.inj ho
      subst hs hi
      refine .listening (fun foreign op waits => ?_) (by simp [Document.answer, news_catchUp, quiet])
      rcases known with ⟨rfl, known⟩ | ⟨rfl, _⟩
      · rcases sends foreign op waits with ⟨edit, mem, awaited⟩ | late | mem
        · rcases List.mem_append.1 mem with mem | mem
          · cases sent with
            | none => contradiction
            | some sent => exact absurd foreign known
          · exact .inl ⟨edit, mem, awaited⟩
        · exact .inr (.inl late)
        · contradiction
      · exact .inr (.inr (by simp))
    | @listening open' edits _ sends heard =>
      injection eq with hs ho hi
      subst hs hi
      cases edits with
      | nil => contradiction
      | cons edit edits =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj ho
        refine .listening (fun foreign op waits => ?_) (by simp [Document.answer, heard, quiet])
        rcases known with ⟨rfl, known⟩ | ⟨rfl, _⟩
        · rcases sends foreign op waits with ⟨other, mem, awaited⟩ | late | mem
          · rcases List.mem_cons.1 mem with rfl | mem
            · obtain ⟨_, earlier, split, before, _⟩ := awaited
              refine absurd ?_ known
              rw [split]
              exact foreign_append.2 ⟨before, foreign⟩
            · exact .inl ⟨other, mem, awaited⟩
          · exact .inr (.inl late)
          · exact .inr (.inr (by simp [mem]))
        · exact .inr (.inr (by simp))
  · intro live h other mem
    obtain rfl := Option.some.inj h
    exact linked.outbox rfl other (List.mem_cons_of_mem _ mem)

end Collab
