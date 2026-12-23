import Collab.Client
import Collab.Op.Lemmas

namespace Collab

theorem Submission.op_join? {first second both : Submission} (h : first.join? second = some both) :
    both.op = first.op.compose second.op := by
  unfold join? at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · split at h
    · obtain rfl := Option.some.inj h; rfl
    · contradiction
  · contradiction

namespace Pending

/-- `text` is what `base` becomes with the pending edits. -/
def Leads : Pending → Text → Text → Prop
  | [], base, text => base = text
  | edit :: rest, base, text => ∃ next, edit.op.apply base = some next ∧ Leads rest next text

theorem leads_append {first second : Pending} {base text : Text} :
    Leads (first ++ second) base text ↔ ∃ middle, Leads first base middle ∧ Leads second middle text := by
  induction first generalizing base with
  | nil => simp [Leads]
  | cons edit first ih =>
    simp only [List.cons_append, Leads, ih]
    exact ⟨fun ⟨next, applied, middle, before, after⟩ => ⟨middle, ⟨next, applied, before⟩, after⟩,
      fun ⟨middle, ⟨next, applied, before⟩, after⟩ => ⟨next, applied, middle, before, after⟩⟩

theorem integrate_go (op : Op) (pending done : Pending) :
    integrate.go op pending done =
      ((integrate op pending).1, done.reverse ++ (integrate op pending).2) := by
  unfold integrate
  induction pending generalizing op done with
  | nil => simp [integrate.go]
  | cons edit pending ih =>
    simp only [integrate.go]
    rw [ih, ih (done := [_])]
    simp

@[simp]
theorem integrate_nil (op : Op) : integrate op [] = (op, []) := rfl

theorem integrate_cons (op : Op) (edit : Submission) (rest : Pending) :
    integrate op (edit :: rest) =
      let moved := op.transform edit.op
      ((integrate moved.1 rest).1, { edit with op := moved.2 } :: (integrate moved.1 rest).2) := by
  rw [integrate, integrate.go, integrate_go]
  rfl

theorem integrate_leads {pending : Pending} {base text next : Text} {op : Op}
    (leads : pending.Leads base text) (h : op.apply base = some next) :
    ∃ after, (pending.integrate op).1.apply text = some after ∧
      (pending.integrate op).2.Leads next after := by
  induction pending generalizing op base next with
  | nil =>
    obtain rfl : base = text := leads
    exact ⟨next, h, rfl⟩
  | cons edit rest ih =>
    obtain ⟨middle, first, others⟩ := leads
    obtain ⟨moved, hs, ho⟩ := Op.transform_converges h first
    obtain ⟨after, applied, leads⟩ := ih others ho
    rw [integrate_cons]
    exact ⟨after, applied, moved, hs, leads⟩

theorem sent_integrate (pending : Pending) (op : Op) :
    (pending.integrate op).2.sent = pending.sent.map fun sent => { sent with op := (op.transform sent.op).2 } := by
  cases pending with
  | nil => rfl
  | cons => rw [integrate_cons]; rfl

theorem length_integrate (pending : Pending) (op : Op) : (pending.integrate op).2.length = pending.length := by
  induction pending generalizing op with
  | nil => rfl
  | cons edit rest ih => rw [integrate_cons]; simp [ih]

theorem join_spec {pending joined : Pending} {edit : Submission} {isAsGood : Submission → Bool}
    (h : pending.join? edit isAsGood = some joined) :
    ∃ before sent last whole, pending = before ++ [sent, last] ∧ joined = before ++ [sent, whole] ∧
      whole.op = last.op.compose edit.op := by
  unfold join? at h
  split at h
  · next last sent before eq =>
    obtain ⟨whole, found, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain rfl := List.reverse_eq_iff.1 eq
    exact ⟨before.reverse, sent, last, whole, by simp, by simp, Submission.op_join? (Option.filter_eq_some_iff.1 found).1⟩
  · contradiction

theorem add_leads {pending : Pending} {base text next : Text} {edit : Submission} (leads : pending.Leads base text)
    (h : edit.op.apply text = some next) (isAsGood : Submission → Bool) :
    Leads ((pending.join? edit isAsGood).getD (pending ++ [edit])) base next := by
  cases joined : pending.join? edit isAsGood with
  | none => exact leads_append.2 ⟨text, leads, next, h, rfl⟩
  | some whole =>
    obtain ⟨before, sent, last, whole, rfl, rfl, op⟩ := join_spec joined
    obtain ⟨middle, front, other, first, _, applied, rfl⟩ := leads_append.1 leads
    refine leads_append.2 ⟨middle, front, other, first, next, ?_, rfl⟩
    rw [op, Op.apply_compose, applied]
    exact h

/-- An edit that is on its way stays as it is when somebody goes on writing. -/
theorem sent_add (pending : Pending) (edit : Submission) (isAsGood : Submission → Bool) :
    sent ((pending.join? edit isAsGood).getD (pending ++ [edit])) = (pending.sent <|> some edit) := by
  cases joined : pending.join? edit isAsGood with
  | none => cases pending <;> rfl
  | some whole =>
    obtain ⟨before, sent, last, whole, rfl, rfl, _⟩ := join_spec joined
    cases before <;> rfl

theorem Leads.sent_applies {pending : Pending} {base text : Text} {sent : Submission}
    (leads : pending.Leads base text) (h : pending.sent = some sent) :
    ∃ middle, sent.op.apply base = some middle := by
  cases pending with
  | nil => contradiction
  | cons edit rest =>
    obtain rfl := Option.some.inj h
    obtain ⟨middle, applied, _⟩ := leads
    exact ⟨middle, applied⟩

theorem eq_nil_of_sent {pending : Pending} (h : pending.sent = none) : pending = [] := by
  cases pending with
  | nil => rfl
  | cons => contradiction

@[simp]
theorem follow_nil (user : UserId) (base : Draft) : follow [] user base = (base, base.review) := by simp [follow]

end Pending

namespace Client

variable {client : Client} {next : Draft} {op : Op} {update : Update}

/-- An editor that shows the client's text and applies `change` shows the client's new text. -/
theorem edit_change {edit : Submission} (h : client.edit edit = some update) :
    update.change.apply client.text = some update.client.text := by
  obtain ⟨text, applied, rfl⟩ := Option.map_eq_some_iff.1 h
  exact applied

theorem receive_change {message : ServerMessage} (h : client.receive message = some update) :
    update.change.apply client.text = some update.client.text := by
  have same : Op.apply [] client.text = some client.text := Op.apply_eq_some.2 rfl
  cases message with
  | accepted doc revision author time =>
    simp only [receive, acknowledge] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact same
        · contradiction
    · obtain rfl := Option.some.inj h; exact same
  | remote doc revision op stamp =>
    simp only [receive, integrate] at h
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨text, applied, rfl⟩ := Option.map_eq_some_iff.1 h
        exact applied
      · contradiction
    · obtain rfl := Option.some.inj h; exact same
  | snapshot doc revision text review =>
    simp only [receive] at h
    split at h
    · obtain rfl := Option.some.inj h
      refine Op.apply_eq_some.2 ?_
      have length := client.text.length_eq
      rw [← String.length_toList] at length
      simp [Op.run, length]
    · obtain rfl := Option.some.inj h; exact same
  | postponed doc =>
    obtain rfl := Option.some.inj h
    dsimp only
    split <;> exact same
  | _ => obtain rfl := Option.some.inj h; exact same

theorem edit_spec {edit : Submission} (h : client.edit edit = some update)
    (leads : client.pending.Leads client.base.text client.text) :
    ∃ text pending known, update.client = { client with text, pending, known } ∧
      pending.Leads client.base.text text ∧
      ((client.pending.sent = none ∧ pending.sent = some edit ∧
          update.send = some (.submit client.doc client.revision edit)) ∨
        ∃ sent, client.pending.sent = some sent ∧ pending.sent = some sent ∧ update.send = none) := by
  obtain ⟨text, applied, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨text, _, _, rfl, Pending.add_leads leads applied _, ?_⟩
  rw [Pending.sent_add]
  cases client.pending with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | cons sent rest => exact .inr ⟨sent, rfl, rfl, rfl⟩

theorem integrate_spec {stamp : Stamp} (leads : client.pending.Leads client.base.text client.text)
    (followed : client.base.follow op stamp = some next) :
    ∃ text, client.integrate (client.revision + 1) op stamp =
        some { client := { client with
                 revision := client.revision + 1, base := next, text, pending := (client.pending.integrate op).2
                 known := (client.pending.integrate op).2.follow client.user next }
               change := (client.pending.integrate op).1 } ∧
      (client.pending.integrate op).2.Leads next.text text := by
  obtain ⟨text, moved, leads⟩ := Pending.integrate_leads leads (Draft.text_follow followed)
  exact ⟨text, by simp [integrate, followed, moved], leads⟩

theorem acknowledge_spec {sent : Submission} {author : UserId} {time : Time} (pending : client.pending.sent = some sent)
    (leads : client.pending.Leads client.base.text client.text)
    (followed : client.base.follow sent.op { author, time, effect := .made sent.manner } = some next) :
    ∃ pending send, client.acknowledge (client.revision + 1) author time =
        some { client := { client with
                 revision := client.revision + 1, base := next, pending, isPostponed := false
                 known := Pending.follow pending client.user next }
               send } ∧
      Pending.Leads pending next.text client.text ∧
      ((Pending.sent pending = none ∧ send = none) ∨
        ∃ edit, Pending.sent pending = some edit ∧
          send = some (.submit client.doc (client.revision + 1) edit)) := by
  unfold acknowledge
  cases eq : client.pending with
  | nil => rw [eq] at pending; contradiction
  | cons first rest =>
    rw [eq] at pending leads
    obtain rfl := Option.some.inj pending
    obtain ⟨middle, applied, leads⟩ := leads
    obtain rfl := Option.some.inj ((Draft.text_follow followed).symm.trans applied)
    refine ⟨rest, (Pending.sent rest).map (.submit client.doc (client.revision + 1)), by simp [followed], leads, ?_⟩
    cases rest with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons edit rest => exact .inr ⟨edit, rfl, rfl⟩

end Client

end Collab
