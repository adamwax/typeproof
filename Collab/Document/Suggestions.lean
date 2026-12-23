import Collab.Account
import Collab.Document.Lemmas

/-!
Whoever may comment but not edit can suggest whatever they like, and nothing of it is there for good: once somebody rejects
everything, the text is what it was.
-/

namespace Collab

namespace Review

/-- Rejecting some suggestions is the same as rejecting all if there are no others. -/
theorem reject_eq_all {which : SuggestionId → Bool} {review : Review} (all : ∀ id ∈ review.ids, which id) :
    review.reject which = review.reject fun _ => true := by
  have same (start : Op × Review) :
      review.foldl (reject.settle which) start = review.foldl (reject.settle fun _ => true) start := by
    induction review generalizing start with
    | nil => rfl
    | cons part review ih =>
      simp only [ids, List.flatMap_cons, List.map_append, List.mem_append] at all
      have one : reject.settle which start part = reject.settle (fun _ => true) start part := by
        have own (suggestion : Suggestion) (mem : suggestion ∈ part.suggestions) : which suggestion.id :=
          all _ (.inl (List.mem_map_of_mem mem))
        cases part with
        | here count added => cases added <;> simp_all [reject.settle, reject.isOut, Part.suggestions]
        | struck words suggestion added => cases added <;> simp_all [reject.settle, reject.isOut, Part.suggestions]
      rw [List.foldl_cons, List.foldl_cons, one, ih fun id mem => all id (.inr mem)]
  rw [reject, reject, same]

/-- If nobody suggests anything, the text without that is the text. -/
theorem before_of_no_ids {review : Review} (none : review.ids = []) (text : List Char) : review.before text = text := by
  induction review generalizing text with
  | nil => rfl
  | cons part review ih =>
    simp only [ids, List.flatMap_cons, List.map_append, List.append_eq_nil_iff] at none
    cases part with
    | here count added =>
      cases added with
      | none => simp [before, ih none.2]
      | some => simp [Part.suggestions] at none
    | struck words suggestion added => simp [Part.suggestions] at none

end Review

namespace Document

variable {doc after : Document} {entry : Entry}

theorem original_submitOnce (doc : Document) (origin : Origin) (base : Revision) {edit : Submission}
    (suggests : edit.manner.onlySuggests) :
    (doc.submitOnce origin base edit).1.draft.original = doc.draft.original := by
  obtain ⟨op, manner⟩ := edit
  cases manner with
  | edit => contradiction
  | suggest name areApart brings =>
    unfold submitOnce
    split
    · rfl
    · rcases doc.submit_spec origin base op (.made (.suggest name areApart brings)) with
        nothing | ⟨after, entry, submitted, accepted, rfl⟩
      · rw [nothing]
      · rw [submitted]
        exact Draft.original_suggest (accept_spec accepted).1

theorem original_rejectSuggestions (doc : Document) (author : UserId) (time : Time) (which : List SuggestionId) :
    (doc.rejectSuggestions author time which).1.draft.original = doc.draft.original := by
  unfold rejectSuggestions
  generalize doc.openOnes which = which
  cases which with
  | nil => rfl
  | cons first others =>
    dsimp only
    generalize first :: others = which
    rcases doc.submit_spec { author, session := "", time } doc.revision (doc.draft.reject which) (.rejected which) with
      nothing | ⟨after, entry, submitted, accepted, rfl⟩
    · rw [amend, nothing]
    · rw [amend, submitted]
      obtain ⟨next, followed, same⟩ := doc.draft.original_reject author time which
      have := (accept_spec accepted).1
      rw [since_revision, rebase] at this
      rw [Option.some.inj (this.symm.trans followed), same]

/-- Nothing that people send who may not edit changes the text without what people suggest. -/
theorem original_receive (doc : Document) (id : DocId) (origin : Origin) (message : ClientMessage)
    (allowed : message.needs origin.author ≠ .editor) :
    (doc.receive id origin message).1.draft.original = doc.draft.original := by
  cases message with
  | submit _ base edit =>
    refine original_submitOnce doc origin base ?_
    simpa [ClientMessage.needs] using allowed
  | resume session _ revision _ sent =>
    cases sent with
    | none => simp only [receive]; split <;> rfl
    | some edit =>
      simp only [receive]
      split
      · refine original_submitOnce doc { origin with session } revision ?_
        simpa [ClientMessage.needs] using allowed
      · rfl
  | reject _ which => exact original_rejectSuggestions ..
  | restore | accept | reopen => exact absurd rfl allowed
  | readChanges => simp only [receive]; split <;> rfl
  | _ => rfl

/-- Once somebody rejects everything, the text is the one without what people suggest. -/
theorem reject_everything (doc : Document) (author : UserId) (time : Time) :
    (doc.rejectSuggestions author time doc.draft.review.ids).1.text.toString.toList = doc.draft.original := by
  have all : doc.openOnes doc.draft.review.ids = doc.draft.review.ids := by simp [openOnes]
  have same : doc.draft.reject doc.draft.review.ids = (doc.draft.review.reject fun _ => true).1 := by
    rw [Draft.reject, Review.reject_eq_all]
    simp
  unfold rejectSuggestions
  rw [all]
  generalize given : doc.draft.review.ids = which at same
  cases which with
  | nil => exact (Review.before_of_no_ids given _).symm
  | cons first others =>
    dsimp only
    generalize first :: others = which at same
    have rejected := Review.apply_reject_all doc.draft.inside
    rw [← same] at rejected
    obtain ⟨text, applied, chars⟩ := Option.map_eq_some_iff.1 rejected
    obtain ⟨after, accepted⟩ := accept_of_apply (doc := doc)
      (entry := { origin := { author, session := "", time }, op := doc.draft.reject which, effect := .rejected which }) applied
    have submitted := submit_eq (revision := doc.revision) (origin := { author, session := "", time })
      (op := doc.draft.reject which) (effect := .rejected which) (Nat.le_add_right _ _) (Nat.le_refl _)
      (by rw [since_revision]; exact accepted)
    rw [amend, submitted]
    have text := Draft.text_follow (accept_spec accepted).1
    rw [show after.text = _ from Option.some.inj (text.symm.trans applied)]
    exact chars

/--
Say nobody suggests anything in a file. Then people who may comment but not edit send any messages about it, in any order. Once
somebody rejects everything that they have suggested, the text is exactly what it was.
-/
theorem suggestions_change_nothing_for_good (doc : Document) (plain : doc.draft.review = []) (id : DocId)
    (messages : List (Origin × ClientMessage)) (allowed : ∀ sent ∈ messages, sent.2.needs sent.1.author ≠ .editor)
    (author : UserId) (time : Time) :
    let after := messages.foldl (fun doc (origin, message) => (doc.receive id origin message).1) doc
    (after.rejectSuggestions author time after.draft.review.ids).1.text = doc.text := by
  intro after
  have same : after.draft.original = doc.draft.original := by
    show (messages.foldl _ doc).draft.original = _
    clear plain after
    induction messages generalizing doc with
    | nil => rfl
    | cons sent messages ih =>
      rw [List.foldl_cons, ih _ fun sent mem => allowed sent (List.mem_cons_of_mem _ mem)]
      exact original_receive doc id sent.1 sent.2 (allowed sent (List.mem_cons_self ..))
  refine Text.toString_injective (String.toList_inj.1 ?_)
  rw [after.reject_everything author time, same, Draft.original, plain]
  rfl

end Document

end Collab
