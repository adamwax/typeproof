import Collab.Document.History
import Collab.Span

/-!
Texts that lack some of the edits which have led to them. Nobody has ever had such a text. But LaTeX gets it while somebody is in
the middle of a command, so that the others go on seeing what they type.
-/

namespace Collab

namespace Op

/-- Where a character is after an edit, given how many come before it. One that has been deleted is where it was. -/
def move : Op → Nat → Nat
  | [], place => place
  | .retain count :: op, place => if place < count then place else count + move op (place - count)
  | .insert text :: op, place => text.length + move op place
  | .delete count :: op, place => if place < count then 0 else move op (place - count)

/-- Whether a character is still there after an edit. -/
def keeps : Op → Nat → Bool
  | [], _ => true
  | .retain count :: op, place => place < count || keeps op (place - count)
  | .insert _ :: op, place => keeps op place
  | .delete count :: op, place => count ≤ place && keeps op (place - count)

theorem run_move {op : Op} {text result : List Char} (h : run op text = some result) {place : Nat} (kept : op.keeps place) :
    result[op.move place]? = text[place]? := by
  induction op generalizing text result place with
  | nil => simp_all [run, move]
  | cons step op ih =>
    cases step with
    | retain count =>
      have inside := inside_of_run_retain h
      rw [run, ite_eq_left inside] at h
      obtain ⟨rest, h', rfl⟩ := Option.map_eq_some_iff.1 h
      have length := List.length_take_of_le inside
      simp only [keeps, Bool.or_eq_true, decide_eq_true_eq] at kept
      by_cases before : place < count
      · rw [move, ite_eq_left before, List.getElem?_append_left (by omega), List.getElem?_take_of_lt before]
      · rw [move, ite_eq_right before, List.getElem?_append_right (by omega), length, Nat.add_sub_cancel_left,
          ih h' (kept.resolve_left before), List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt before)]
    | insert inserted =>
      obtain ⟨rest, h', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [move, ← String.length_toList, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih h' kept
    | delete count =>
      have inside := inside_of_run_delete h
      rw [run, ite_eq_left inside] at h
      simp only [keeps, Bool.and_eq_true, decide_eq_true_eq] at kept
      rw [move, ite_eq_right (Nat.not_lt.2 kept.1), ih h kept.2, List.getElem?_drop, Nat.add_sub_cancel' kept.1]

/-- A character that an edit keeps is where `move` says. -/
theorem apply_move {op : Op} {text result : Text} (h : op.apply text = some result) {place : Nat} (kept : op.keeps place) :
    result.toString.toList[op.move place]? = text.toString.toList[place]? :=
  run_move (apply_eq_some.1 h) kept

end Op

/-- The text of a revision without some of the edits that have led to it. -/
structure Variant where
  revision : Revision
  /-- Which edits it lacks, by the revisions that they have made. The first one comes first. -/
  lacks : List Revision := []
deriving BEq, Repr, Inhabited

namespace Variant

/-- Whether it has the edit that has made a revision. -/
def has (variant : Variant) (revision : Revision) : Bool :=
  revision ≤ variant.revision && !variant.lacks.contains revision

/-- Up to which revision it has all edits. -/
def completeTo (variant : Variant) : Revision := variant.lacks.head?.elim variant.revision (· - 1)

/-- Whether it has every edit that another one has. -/
def covers (variant other : Variant) : Bool :=
  variant.lacks.all (!other.has ·) &&
    (List.range' (variant.revision + 1) (other.revision - variant.revision)).all other.lacks.contains

/-- What at least one of two has. -/
def join (one other : Variant) : Variant :=
  if one.revision ≤ other.revision then { other with lacks := other.lacks.filter (!one.has ·) }
  else { one with lacks := one.lacks.filter (!other.has ·) }

/-- The same with one more edit. -/
def add (variant : Variant) (edit : Revision) : Variant :=
  { revision := max variant.revision edit
    lacks := variant.lacks.filter (· != edit) ++ List.range' (variant.revision + 1) (edit - variant.revision - 1) }

/-- The same without some more edits. -/
def without (variant : Variant) (edits : List Revision) : Variant :=
  { variant with lacks := (variant.lacks ++ edits.filter variant.has).mergeSort }

/-- The same with the revision of the last edit that it has. So two are equal if they have the same edits. -/
def trim (variant : Variant) : Variant :=
  go variant.revision variant.lacks.reverse
where
  go : Revision → List Revision → Variant
    | revision + 1, last :: lacks =>
      if last = revision + 1 then go revision lacks else { revision := revision + 1, lacks := (last :: lacks).reverse }
    | revision, lacks => { revision, lacks := lacks.reverse }

variable {variant one other : Variant} {revision : Revision}

theorem has_iff : variant.has revision ↔ revision ≤ variant.revision ∧ revision ∉ variant.lacks := by simp [has]

theorem covers_iff : variant.covers other ↔ ∀ revision, other.has revision → variant.has revision := by
  have within (first last revision : Nat) :
      revision ∈ List.range' (first + 1) (last - first) ↔ first < revision ∧ revision ≤ last := by
    rw [List.mem_range'_1]; omega
  simp only [covers, Bool.and_eq_true, List.all_eq_true, within, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, has_iff]
  grind

theorem has_join : (one.join other).has revision = (one.has revision || other.has revision) := by
  unfold join
  split <;> simp only [has, List.contains_eq_mem, List.mem_filter] <;> grind

theorem has_add {edit : Revision} : (variant.add edit).has revision = (variant.has revision || revision == edit) := by
  have between (first last revision : Nat) :
      revision ∈ List.range' (first + 1) (last - first - 1) ↔ first < revision ∧ revision < last := by
    rw [List.mem_range'_1]; omega
  simp only [add, has, List.contains_eq_mem, List.mem_filter, List.mem_append, between]
  grind

theorem has_without {edits : List Revision} :
    (variant.without edits).has revision = (variant.has revision && !edits.contains revision) := by
  simp only [without, has, List.contains_eq_mem, List.mem_mergeSort, List.mem_append, List.mem_filter]
  grind

theorem has_trim : variant.trim.has revision = variant.has revision := by
  obtain ⟨last, lacks⟩ := variant
  have go (last : Nat) (lacks : List Revision) :
      (trim.go last lacks).has revision = ({ revision := last, lacks := lacks.reverse } : Variant).has revision := by
    fun_induction trim.go last lacks <;> simp_all [has] <;> grind
  simpa [trim] using go last lacks.reverse

end Variant

/-- An edit with its places in a later text. -/
structure Placed where
  revision : Revision
  origin : Origin
  /-- What that text has of what the edit has brought. If it has only taken something away, there are no characters in the span
  where this was. -/
  spans : List Span
deriving Repr, Inhabited

/-- Where the text after some more edits has what this one has brought. -/
def Op.spans (op later : Op) : List Span :=
  op.replacements.map fun { place, come, .. } =>
    let start := later.move place
    if come = 0 then { start, stop := start }
    else { start, stop := later.move (place + come - 1) + if later.keeps (place + come - 1) then 1 else 0 }

/-- Some edits in a row, with their places in the text after all of them. -/
def placed (edits : List (Entry × Revision)) : List Placed :=
  (edits.foldr (init := ([], [])) fun ({ origin, op, .. }, revision) (found, later) =>
    ({ revision, origin, spans := op.spans later } :: found, op.compose later)).1

/-- The text after some edits, whatever people suggest with them. -/
def replayText (text : Text) : List Entry → Option Text
  | [] => some text
  | entry :: entries => (entry.op.apply text).bind (replayText · entries)

theorem text_replay (draft : Draft) (entries : List Entry) : (replay draft entries).map (·.text) = replayText draft.text entries := by
  induction entries generalizing draft with
  | nil => rfl
  | cons entry entries ih =>
    rw [replay, replayText, ← Draft.follow_text draft entry.op entry.stamp, Option.map_bind, Option.bind_map]
    exact Option.bind_congr fun next _ => ih next

namespace Document

/-- Goes on from a text through more edits. `back` leads from there to the same text without the edits that are left out, and what
this returns first does so from the text after all of them. Then come the other edits, as they are without those. -/
def leaveOut (lacks : List Revision) (text : Text) (back : Op) :
    List (Entry × Revision) → Option (Op × List (Entry × Revision))
  | [] => some (back, [])
  | (entry, revision) :: entries => do
    let next ← entry.op.apply text
    if lacks.contains revision then leaveOut lacks next ((entry.op.invert text).compose back) entries
    else
      let (back, op) := back.transform entry.op
      let (back, others) ← leaveOut lacks next back entries
      return (back, ({ entry with op }, revision) :: others)

/-- The edits after one revision up to another one, each with the revision that it has made. -/
def between (doc : Document) (first last : Revision) : List (Entry × Revision) :=
  ((doc.since first).take (last - first)).zipIdx (first + 1)

/-- The text of a variant, the edit that adds what it lacks, and at least its own edits after a certain revision. Those are as they
would be if there had never been any others. -/
def read (doc : Document) (variant : Variant) (first : Revision := variant.revision) :
    Option (Text × Op × List (Entry × Revision)) := do
  let text ← doc.textAt variant.revision
  let some lacking := variant.lacks.head? | return (text, [], doc.between first variant.revision)
  let first := min first (lacking - 1)
  let (back, own) ← leaveOut variant.lacks (← doc.textAt first) [] (doc.between first variant.revision)
  return (← back.apply text, back.invert text, own)

variable {doc : Document} {variant : Variant}

/-- With what it lacks, a variant is exactly the text of its revision. -/
theorem read_spec {first : Revision} {part : Text} {missing : Op} {own : List (Entry × Revision)}
    (h : doc.read variant first = some (part, missing, own)) : missing.apply part = doc.textAt variant.revision := by
  simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨text, old, h⟩ := h
  rw [old]
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨back, _⟩, _, _, applied, h⟩ := h
    obtain ⟨rfl, rfl, _⟩ := by simpa using h
    exact Op.apply_invert applied
  · obtain ⟨rfl, rfl, _⟩ := by simpa using h
    exact apply_nil _

/-- One that lacks nothing is that text. -/
theorem read_whole (revision first : Revision) :
    doc.read { revision } first = (doc.textAt revision).map (·, [], doc.between first revision) := by
  simp only [read, List.head?_nil]
  cases doc.textAt revision <;> rfl

/-- The other edits lead to the text without those that are left out. -/
theorem leaveOut_applies {lacks : List Revision} {entries : List (Entry × Revision)} {text last part : Text} {back : Op}
    (replayed : replayText text (entries.map (·.1)) = some last) (h : back.apply text = some part) :
    ∃ final others result, leaveOut lacks text back entries = some (final, others) ∧ final.apply last = some result ∧
      replayText part (others.map (·.1)) = some result := by
  induction entries generalizing text part back with
  | nil =>
    obtain rfl := Option.some.inj replayed
    exact ⟨back, [], part, rfl, h, rfl⟩
  | cons entry entries ih =>
    obtain ⟨entry, revision⟩ := entry
    obtain ⟨next, applied, rest⟩ := Option.bind_eq_some_iff.1 replayed
    simp only [leaveOut, applied, Option.bind_eq_bind, Option.bind_some]
    split
    · exact ih rest (by rw [Op.apply_compose, Op.apply_invert applied, Option.bind_some, h])
    · obtain ⟨both, own, second⟩ := Op.transform_converges h applied
      obtain ⟨final, others, result, found, led, own'⟩ := ih rest second
      exact ⟨final, _, result, by rw [found]; rfl, led, by simp [replayText, own, own']⟩

theorem exists_textAt {revision : Revision} (first : doc.start ≤ revision) (last : revision ≤ doc.revision) :
    ∃ text, doc.textAt revision = some text := by
  obtain ⟨draft, old⟩ := exists_draftAt first last
  exact ⟨draft.text, by rw [textAt, old]; rfl⟩

theorem replay_between {first last : Revision} {text : Text} (start : doc.start ≤ first) (order : first ≤ last)
    (stop : last ≤ doc.revision) (old : doc.textAt first = some text) :
    replayText text ((doc.between first last).map (·.1)) = doc.textAt last := by
  obtain ⟨draft, before, rfl⟩ := Option.map_eq_some_iff.1 old
  rw [draftAt_eq start (Nat.le_trans order stop)] at before
  rw [between, List.zipIdx_map_fst, textAt, draftAt_eq (Nat.le_trans start order) stop, since_eq,
    ← Nat.sub_add_sub_cancel order start, Nat.add_comm, List.take_add, replay_append, before, Option.bind_some, text_replay]

/-- Any edits in the log can be left out. The others lead to that text all by themselves. -/
theorem exists_read {first : Revision} (start : doc.start ≤ first) (order : first ≤ variant.revision)
    (stop : variant.revision ≤ doc.revision) (inside : ∀ lacking ∈ variant.lacks.head?, doc.start < lacking) :
    ∃ part missing own, doc.read variant first = some (part, missing, own) ∧
      ∃ before ≤ first, (doc.textAt before).bind (replayText · (own.map (·.1))) = some part := by
  obtain ⟨text, old⟩ := exists_textAt (Nat.le_trans start order) stop
  simp only [read, old, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i lacking is
    have before := Nat.min_le_left first (lacking - 1)
    have after : doc.start ≤ min first (lacking - 1) := Nat.le_min.2 ⟨start, Nat.le_sub_one_of_lt (inside lacking is)⟩
    obtain ⟨early, earlier⟩ := exists_textAt after (Nat.le_trans before (Nat.le_trans order stop))
    have replayed := replay_between after (Nat.le_trans before order) stop earlier
    obtain ⟨back, own, part, found, applied, led⟩ :=
      leaveOut_applies (lacks := variant.lacks) (replayed.trans old) (apply_nil early)
    exact ⟨part, back.invert text, own, by simp [earlier, found, applied], _, before, by simp [earlier, led]⟩
  · obtain ⟨early, earlier⟩ := exists_textAt start (Nat.le_trans order stop)
    exact ⟨text, [], _, rfl, first, Nat.le_refl _, by rw [earlier, Option.bind_some, replay_between start order stop earlier, old]⟩

end Document

end Collab
