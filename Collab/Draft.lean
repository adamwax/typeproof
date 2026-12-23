import Collab.Review.Lemmas

/-! A file as people see it: its text, and what they suggest to change in it. -/

namespace Collab

/-- A text, and what people suggest to change in it. The text has all of that already. -/
structure Draft where
  text : Text
  review : Review := []
  inside : review.extent ≤ text.length := by exact Nat.zero_le _
deriving Repr, DecidableEq

namespace Draft

instance : Inhabited Draft := ⟨{ text := default }⟩

/-- A review that is about more than the text says nothing. -/
def of (text : Text) (review : Review) : Draft :=
  if inside : review.extent ≤ text.length then { text, review, inside } else { text }

/-- Edits the file. Fails when the edit reaches past the end of its text. -/
def follow (draft : Draft) (op : Op) (stamp : Stamp) : Option Draft :=
  (op.apply draft.text).map fun text =>
    .of text (draft.review.after stamp.effect stamp.author stamp.time op draft.text)

/-- The length of a text after an edit, unless someone else deletes the same characters first. -/
private def lengthAfter (op : Op) (length : Nat) : Nat :=
  op.foldl (init := length) fun length step =>
    match step with
    | .retain _ => length
    | .insert text => length + text.length
    | .delete count => length - count

/-- Why the file cannot take an edit in, if that is more than a file can have. -/
def excess? (draft : Draft) (edit : Submission) : Option String :=
  let { text, review, .. } := draft
  if max longestText text.length < lengthAfter edit.op text.length then some tooLong
  else if edit.manner.onlySuggests && Review.most < review.length + edit.parts then
    some "This file has too many suggestions. Somebody has to accept or reject some of them first."
  else none

/-- The text without anything that people suggest. -/
def original (draft : Draft) : List Char := draft.review.before draft.text.toString.toList

@[simp]
theorem text_of (text : Text) (review : Review) : (of text review).text = text := by
  unfold of
  split <;> rfl

theorem of_eq {text : Text} {review : Review} (inside : review.extent ≤ text.length) :
    of text review = { text, review, inside } := dite_eq_left inside

@[simp]
theorem of_self (draft : Draft) : of draft.text draft.review = draft := of_eq draft.inside

theorem follow_text (draft : Draft) (op : Op) (stamp : Stamp) : (draft.follow op stamp).map (·.text) = op.apply draft.text := by
  unfold follow
  cases op.apply draft.text <;> simp

theorem text_follow {draft next : Draft} {op : Op} {stamp : Stamp} (h : draft.follow op stamp = some next) :
    op.apply draft.text = some next.text := by
  rw [← follow_text draft op stamp, h, Option.map_some]

/-- An edit fails only because of the text. -/
theorem follow_of_apply {draft : Draft} {op : Op} {text : Text} (h : op.apply draft.text = some text) (stamp : Stamp) :
    ∃ next, draft.follow op stamp = some next ∧ next.text = text := by
  unfold follow
  rw [h]
  exact ⟨_, rfl, text_of ..⟩

/-- Whatever somebody suggests, the text without it stays the same. -/
theorem original_suggest {draft next : Draft} {op : Op} {author : UserId} {time : Time} {name : String} {areApart : Bool}
    {brings : Review} (h : draft.follow op { author, time, effect := .made (.suggest name areApart brings) } = some next) :
    next.original = draft.original := by
  obtain ⟨text, applied, rfl⟩ := Option.map_eq_some_iff.1 h
  dsimp only [Review.after]
  rw [of_eq (Review.extent_follow (Review.fits_suggested _ _ _ _) _ applied draft.inside)]
  exact Review.before_suggest _ _ _ _ draft.review applied

/-- The edit that takes some suggestions out of the text. -/
def reject (draft : Draft) (which : List SuggestionId) : Op :=
  (draft.review.reject (Std.HashSet.ofList which).contains).1

/-- Takes back that somebody has accepted or rejected suggestions. `old` is the file from right before that and `decided` the one from
right after it, `op` what it did to the text, and `since` what has changed in the text from then on. Returns an edit, and what people
suggest once it is made. -/
def reopen (now : Draft) (which : SuggestionId → Bool) (old decided : Draft) (op since : Op) : Op × Review :=
  let since := since.spare fun start stop => ((decided.text.split start).2.split (stop - start)).1.toString
  let (moved, back) := since.transform (op.invert old.text)
  let along (draft : Draft) (op : Op) : Draft := (draft.follow op { author := "", time := 0, effect := .merged }).getD draft
  (back, (along old moved).review.putBack which (along (along decided since) back).review (along now back).review)

/-- Rejecting some suggestions leaves the text without any the same. -/
theorem original_reject (draft : Draft) (author : UserId) (time : Time) (which : List SuggestionId) :
    ∃ next, draft.follow (draft.reject which) { author, time, effect := .rejected which } = some next ∧
      next.original = draft.original := by
  obtain ⟨after, applied, same, inside⟩ := Review.reject_spec (Std.HashSet.ofList which).contains draft.inside
  refine ⟨_, by rw [follow, reject, applied, Option.map_some], ?_⟩
  dsimp only [Review.after]
  rw [of_eq inside]
  exact same

end Draft

end Collab
