import Collab.Document.Lemmas

namespace Collab.Document

variable {doc after : Document} {entry : Entry} {revision : Revision}

theorem size_ge (last : revision ≤ doc.revision) : revision - doc.start ≤ doc.log.size :=
  Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact last)

/-- Reading from the nearest checkpoint gives the same as replaying from the start. -/
theorem draftAt_eq (first : doc.start ≤ revision) (last : revision ≤ doc.revision) :
    doc.draftAt revision = replay doc.base (doc.log.toList.take (revision - doc.start)) := by
  have bound := doc.checkpoint_bound (size_ge last)
  have checkpoint := doc.checkpoint_eq _ bound
  have split := List.take_append_drop ((revision - doc.start) / doc.interval * doc.interval)
    (doc.log.toList.take (revision - doc.start))
  rw [List.take_take, Nat.min_eq_left (Nat.div_mul_le_self _ _)] at split
  rw [← split, replay_append, checkpoint, draftAt, dite_eq_left ⟨first, last⟩]
  simp [List.drop_take]

theorem exists_draftAt (first : doc.start ≤ revision) (last : revision ≤ doc.revision) :
    ∃ draft, doc.draftAt revision = some draft := by
  have whole := doc.draft_eq
  rw [← List.take_append_drop (revision - doc.start) doc.log.toList, replay_append,
    ← draftAt_eq first last] at whole
  exact ⟨_, (Option.bind_eq_some_iff.1 whole).choose_spec.1⟩

/-- The history has the file as it is now at the current revision. -/
theorem draftAt_revision (doc : Document) : doc.draftAt doc.revision = some doc.draft := by
  rw [draftAt_eq (revision := doc.revision) (Nat.le_add_right _ _) (Nat.le_refl _),
    Document.revision, Nat.add_sub_cancel_left, List.take_of_length_le (by simp), doc.draft_eq]

/-- Accepting an edit does not change what the history says about earlier revisions. -/
theorem draftAt_accept (h : doc.accept entry = some after) (last : revision ≤ doc.revision) :
    after.draftAt revision = doc.draftAt revision := by
  obtain ⟨_, log, start, base⟩ := accept_spec h
  by_cases first : doc.start ≤ revision
  · rw [draftAt_eq first last, draftAt_eq (start ▸ first)
      (by rw [revision_accept h]; exact Nat.le_succ_of_le last), log, start, base,
      Array.toList_push, List.take_append_of_le_length (by simpa using size_ge last)]
  · rw [draftAt, draftAt, dite_eq_right (by rw [start]; exact fun h => first h.1),
      dite_eq_right (fun h => first h.1)]

/-- `draft` is what the server had at `revision`. -/
structure At (doc : Document) (revision : Revision) (draft : Draft) : Prop where
  first : doc.start ≤ revision
  last : revision ≤ doc.revision
  draftAt : doc.draftAt revision = some draft

theorem at_revision (doc : Document) : doc.At doc.revision doc.draft :=
  ⟨Nat.le_add_right _ _, Nat.le_refl _, doc.draftAt_revision⟩

theorem At.replay_since {draft : Draft} (here : doc.At revision draft) :
    replay draft (doc.since revision) = some doc.draft := by
  have whole := doc.draft_eq
  rw [← List.take_append_drop (revision - doc.start) doc.log.toList, replay_append,
    ← draftAt_eq here.first here.last, here.draftAt] at whole
  rw [since_eq]
  exact whole

theorem At.accept {draft : Draft} (here : doc.At revision draft) (h : doc.accept entry = some after) :
    after.At revision draft where
  first := (accept_spec h).2.2.1 ▸ here.first
  last := revision_accept h ▸ Nat.le_succ_of_le here.last
  draftAt := (draftAt_accept h here.last).trans here.draftAt

theorem At.next {draft : Draft} {rest : List Entry} (here : doc.At revision draft)
    (eq : doc.since revision = entry :: rest) :
    ∃ next, draft.follow entry.op entry.stamp = some next ∧ doc.At (revision + 1) next ∧
      doc.since (revision + 1) = rest := by
  have replayed := here.replay_since
  rw [eq] at replayed
  obtain ⟨next, applied, _⟩ := Option.bind_eq_some_iff.1 replayed
  have first := here.first
  have shifted : revision + 1 - doc.start = revision - doc.start + 1 := Nat.succ_sub first
  rw [since_eq] at eq
  have last : revision < doc.revision := by
    refine Nat.lt_of_le_of_ne here.last fun same => ?_
    rw [← since_eq, same, since_revision] at eq
    contradiction
  refine ⟨next, applied, ⟨Nat.le_succ_of_le first, last, ?_⟩, ?_⟩
  · have found : doc.log.toList[revision - doc.start]? = some entry := by
      rw [← List.head?_drop, eq, List.head?_cons]
    rw [draftAt_eq (Nat.le_succ_of_le first) last, shifted, List.take_add_one, replay_append,
      ← draftAt_eq first here.last, here.draftAt, found]
    simp [replay, applied]
  · rw [since_eq, shifted, ← List.tail_drop, eq, List.tail_cons]

theorem apply_combine {log : Array Entry} {first last : Nat} {draft result : Draft}
    (bound : last ≤ log.size) (h : replay draft (log.extract first last).toList = some result) :
    (combine log first last).apply draft.text = some result.text := by
  fun_induction combine log first last generalizing draft result with
  | case1 first last empty =>
    have : (log.extract first last).toList = [] := by simp [empty]
    rw [this] at h
    obtain rfl := Option.some.inj h
    exact apply_nil draft.text
  | case2 first _ =>
    have : (log.extract first (first + 1)).toList = [log[first]] := by
      simp [List.drop_eq_getElem_cons (show first < log.toList.length by rwa [Array.length_toList])]
    rw [this] at h
    simpa [replay, Array.getElem?_eq_getElem bound] using Draft.text_follow (by simpa [replay] using h)
  | case3 first last nonempty many middle ihFirst ihLast =>
    have : (log.extract first last).toList =
        (log.extract first middle).toList ++ (log.extract middle last).toList := by
      rw [← Array.toList_append, Array.extract_append_extract, Nat.min_eq_left (by omega),
        Nat.max_eq_right (by omega)]
    rw [this, replay_append] at h
    obtain ⟨between, before, after⟩ := Option.bind_eq_some_iff.1 h
    rw [Op.apply_compose, ihFirst (by omega) before]
    exact ihLast bound after

/-- What changed since a revision turns the text as it was then into the text as it is now. -/
theorem apply_changes {draft : Draft} (first : doc.start ≤ revision) (last : revision ≤ doc.revision)
    (old : doc.draftAt revision = some draft) : (doc.changes revision).apply draft.text = some doc.text :=
  apply_combine (Nat.le_refl _) (At.mk first last old).replay_since

/--
Any revision in the log can be restored. Restoring adds one edit, after which the file is what the
history has for that revision, and people suggest what they did then.
-/
theorem restore_spec (author : UserId) (time : Time) (first : doc.start ≤ revision)
    (last : revision ≤ doc.revision) :
    ∃ after entry, doc.restore author time revision = (after, some entry) ∧
      doc.accept entry = some after ∧ entry.isWhole ∧ entry.origin = { author, session := "", time } ∧
      doc.draftAt revision = some after.draft := by
  obtain ⟨draft, old⟩ := exists_draftAt first last
  have back : ((doc.changes revision).invert draft.text).apply doc.draft.text = some draft.text :=
    Op.apply_invert (apply_changes first last old)
  let entry : Entry := {
    origin := { author, session := "", time }, op := (doc.changes revision).invert draft.text
    effect := if doc.draft.review.isEmpty && draft.review.isEmpty then default else .restored draft.review }
  have brings : doc.draft.review.after entry.effect author time entry.op doc.draft.text = draft.review := by
    dsimp only [entry]
    split
    · next plain =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
      rw [plain.1, plain.2]
      rfl
    · rfl
  obtain ⟨after, accepted⟩ := accept_of_apply (entry := entry) back
  refine ⟨after, entry, ?_, accepted, ?_, rfl, ?_⟩
  · have := submit_eq (revision := doc.revision) (origin := entry.origin) (op := entry.op) (effect := entry.effect)
      (Nat.le_add_right _ _) (Nat.le_refl _) (by rw [since_revision]; exact accepted)
    rw [since_revision] at this
    simp only [restore, old]
    exact this
  · dsimp only [Entry.isWhole, entry]
    split <;> rfl
  · have followed := (accept_spec accepted).1
    rw [Draft.follow, show entry.op.apply doc.draft.text = _ from back, Option.map_some] at followed
    simp only [Entry.stamp, entry] at followed brings
    rw [brings, Draft.of_self] at followed
    rw [old, followed]

/--
Restoring adds a version to the history and keeps all others. So it can be taken back by restoring the
version before it.
-/
theorem versions_restore (author : UserId) (time : Time) (first : doc.start ≤ revision)
    (last : revision ≤ doc.revision) :
    (doc.restore author time revision).1.versions =
      doc.versions ++ [{ revision := doc.revision + 1, authors := [author], time }] := by
  obtain ⟨after, entry, restored, accepted, whole, origin, _⟩ := restore_spec author time first last
  obtain ⟨_, log, start, _⟩ := accept_spec accepted
  have heard : entry.isSilent = false := by
    simp only [Entry.isWhole, Bool.and_eq_true, Bool.not_eq_true'] at whole
    simp [Entry.isSilent, whole.2]
  rw [restored, versions, versions, log, start, ← Array.foldl_toList, ← Array.foldl_toList]
  simp only [Array.toList_zipIdx, Array.toList_push, List.zipIdx_append, List.foldl_append,
    List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Array.length_toList]
  generalize List.foldl _ [] (doc.log.toList.zipIdx (doc.start + 1)) = history
  cases history <;> simp [heard, Stretch.push, Stretch.takes, Stretch.of, whole, origin, Document.revision, Nat.add_right_comm]

end Collab.Document
