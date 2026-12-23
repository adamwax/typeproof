import Collab.Document
import Collab.Op.Lemmas

namespace Collab

theorem apply_nil (text : Text) : Op.apply [] text = some text := by
  rw [Op.apply_eq_some, Op.run]

namespace Document

variable {doc after : Document} {entry : Entry} {revision : Revision}

theorem rebase_append (op : Op) (first second : List Entry) :
    rebase op (first ++ second) = rebase (rebase op first) second := by
  induction first generalizing op with
  | nil => rfl
  | cons entry first ih => exact ih _

/-- An edit still applies after it is moved past edits of the same text. -/
theorem rebase_applies {op : Op} {draft result : Draft} {applied : Text} {entries : List Entry}
    (ho : op.apply draft.text = some applied) (he : replay draft entries = some result) :
    ∃ final, (rebase op entries).apply result.text = some final := by
  induction entries generalizing op draft applied with
  | nil =>
    obtain rfl := Option.some.inj he
    exact ⟨applied, ho⟩
  | cons entry entries ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨both, second, _⟩ := Op.transform_converges (Draft.text_follow first) ho
    exact ih second rest

theorem since_eq (doc : Document) (revision : Revision) :
    doc.since revision = doc.log.toList.drop (revision - doc.start) := by
  simp [since, List.take_of_length_le]

theorem since_revision (doc : Document) : doc.since doc.revision = [] := by
  simp [since_eq, Document.revision]

theorem accept_spec (h : doc.accept entry = some after) :
    doc.draft.follow entry.op entry.stamp = some after.draft ∧ after.log = doc.log.push entry ∧
      after.start = doc.start ∧ after.base = doc.base := by
  unfold accept at h
  split at h
  · rename_i draft applied
    obtain rfl := Option.some.inj h
    exact ⟨applied, rfl, rfl, rfl⟩
  · contradiction

theorem submit_eq {origin : Origin} {op : Op} {effect : Effect} (first : doc.start ≤ revision)
    (last : revision ≤ doc.revision)
    (h : doc.accept { origin, op := rebase op (doc.since revision), effect } = some after) :
    doc.submit origin revision op effect = (after, some { origin, op := rebase op (doc.since revision), effect }) := by
  unfold accept at h
  unfold submit
  rw [ite_eq_left ⟨first, last⟩]
  dsimp only
  split at h
  · rename_i draft applied
    obtain rfl := Option.some.inj h
    split
    · rename_i other same
      obtain rfl : draft = other := Option.some.inj (applied.symm.trans same)
      rfl
    · rename_i fails
      exact absurd (applied.symm.trans fails) (by simp)
  · contradiction

/-- What a document takes in is in its log from then on. -/
theorem submit_spec (doc : Document) (origin : Origin) (base : Revision) (op : Op) (effect : Effect) :
    doc.submit origin base op effect = (doc, none) ∨
      ∃ after entry, doc.submit origin base op effect = (after, some entry) ∧ doc.accept entry = some after ∧
        entry = { origin, op := rebase op (doc.since base), effect } := by
  by_cases inside : doc.start ≤ base ∧ base ≤ doc.revision
  · cases accepted : doc.accept { origin, op := rebase op (doc.since base), effect } with
    | some after => exact .inr ⟨after, _, submit_eq inside.1 inside.2 accepted, accepted, rfl⟩
    | none =>
      unfold accept at accepted
      split at accepted
      · contradiction
      · rename_i fails
        refine .inl ?_
        unfold submit
        rw [ite_eq_left inside]
        dsimp only
        split
        · rename_i applied
          exact absurd (fails.symm.trans applied) (by simp)
        · rfl
  · exact .inl (by rw [submit, ite_eq_right inside])

/-- What comes of a change that the server makes by itself: nothing, or an edit that belongs to no session. -/
def Amended (doc : Document) (result : Document × Option Entry) : Prop :=
  result = (doc, none) ∨
    ∃ after entry, result = (after, some entry) ∧ doc.accept entry = some after ∧ entry.origin.session = ""

theorem amended_amend (doc : Document) (author : UserId) (time : Time) (op : Op) (effect : Effect) :
    doc.Amended (doc.amend author time op effect) :=
  (doc.submit_spec _ _ _ _).imp_right fun ⟨after, entry, result, accepted, eq⟩ => ⟨after, entry, result, accepted, eq ▸ rfl⟩

theorem amended_restore (doc : Document) (author : UserId) (time : Time) (revision : Revision) :
    doc.Amended (doc.restore author time revision) := by
  unfold restore
  split
  · exact doc.amended_amend ..
  · exact .inl rfl

theorem amended_accept (doc : Document) (author : UserId) (time : Time) (which : List SuggestionId) :
    doc.Amended (doc.acceptSuggestions author time which) := by
  unfold acceptSuggestions
  split
  · exact .inl rfl
  · exact doc.amended_amend ..

theorem amended_reject (doc : Document) (author : UserId) (time : Time) (which : List SuggestionId) :
    doc.Amended (doc.rejectSuggestions author time which) := by
  unfold rejectSuggestions
  split
  · exact .inl rfl
  · exact doc.amended_amend ..

theorem amended_reopen (doc : Document) (author : UserId) (time : Time) (revision : Revision) :
    doc.Amended (doc.reopen author time revision) := by
  unfold reopen
  split
  · exact .inl rfl
  · split
    · exact doc.amended_amend ..
    · exact doc.amended_amend ..
    · exact .inl rfl

theorem accept_of_apply {text : Text} (h : entry.op.apply doc.text = some text) :
    ∃ after, doc.accept entry = some after := by
  obtain ⟨next, followed, _⟩ := Draft.follow_of_apply h entry.stamp
  unfold accept
  split
  · exact ⟨_, rfl⟩
  · rename_i fails
    rw [fails] at followed
    contradiction

theorem revision_accept (h : doc.accept entry = some after) : after.revision = doc.revision + 1 := by
  obtain ⟨_, log, start, _⟩ := accept_spec h
  rw [Document.revision, log, start, Array.size_push, ← Nat.add_assoc]
  rfl

theorem since_accept (h : doc.accept entry = some after) (last : revision ≤ doc.revision) :
    after.since revision = doc.since revision ++ [entry] := by
  obtain ⟨_, log, start, _⟩ := accept_spec h
  have : revision - doc.start ≤ doc.log.toList.length := by
    rw [Array.length_toList]
    exact Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact last)
  rw [since_eq, since_eq, log, start, Array.toList_push, List.drop_append_of_le_length this]

end Document

end Collab
