import Collab.Op.Lemmas

/-! Places in a text that stay where they are while others edit it. -/

namespace Collab

/-- Characters that stand next to each other: those from `start` up to `stop`, without the one at `stop`. -/
structure Span where
  start : Nat
  stop : Nat
deriving Repr, DecidableEq, Inhabited

/-- Characters that make way for others. -/
structure Replacement where
  /-- Where that is, once everything before it has been replaced. -/
  place : Nat
  gone : Nat
  come : Nat
deriving Repr, DecidableEq, Inhabited

def Replacement.isNothing (replacement : Replacement) : Bool :=
  replacement.gone + replacement.come == 0

namespace Op

/-- What an edit does, from the start of the text to its end. -/
def replacements (op : Op) : List Replacement :=
  go op { place := 0, gone := 0, come := 0 } []
where
  go : Op → Replacement → List Replacement → List Replacement
    | [], last, done => (add last done).reverse
    | .retain count :: op, last, done =>
      go op { place := last.place + last.come + count, gone := 0, come := 0 } (add last done)
    | .insert text :: op, last, done => go op { last with come := last.come + text.length } done
    | .delete count :: op, last, done => go op { last with gone := last.gone + count } done
  add (last : Replacement) (done : List Replacement) : List Replacement :=
    if last.isNothing then done else last :: done

/-- `replacements` without its accumulator, and with those that do nothing, which is easier to reason about. -/
def stretches : Op → Replacement → List Replacement
  | [], last => [last]
  | .retain count :: op, last => last :: stretches op { place := last.place + last.come + count, gone := 0, come := 0 }
  | .insert text :: op, last => stretches op { last with come := last.come + text.length }
  | .delete count :: op, last => stretches op { last with gone := last.gone + count }

theorem replacements_go (op : Op) (last : Replacement) (done : List Replacement) :
    replacements.go op last done = done.reverse ++ (stretches op last).filter (!·.isNothing) := by
  induction op generalizing last done with
  | nil => simp only [replacements.go, replacements.add, stretches, List.filter_cons, List.filter_nil]; split <;> simp_all
  | cons step op ih =>
    cases step with
    | retain count =>
      simp only [replacements.go, replacements.add, stretches, List.filter_cons, ih]
      split <;> simp_all
    | insert text => simp only [replacements.go, stretches, ih]
    | delete count => simp only [replacements.go, stretches, ih]

theorem replacements_eq (op : Op) :
    op.replacements = (op.stretches { place := 0, gone := 0, come := 0 }).filter (!·.isNothing) :=
  replacements_go op _ []

end Op

namespace Span

def length (span : Span) : Nat := span.stop - span.start

/-- Where a span is after a replacement. What comes between two of its characters, or in place of some of them, belongs to it. -/
def replace (span : Span) (replacement : Replacement) : Span :=
  let { place, gone, come } := replacement
  let last := place + gone
  if span.stop ≤ place then span
  else if last ≤ span.start then { start := span.start + come - gone, stop := span.stop + come - gone }
  else if last < span.stop then
    { start := if place < span.start then place + come else span.start, stop := span.stop + come - gone }
  else if place ≤ span.start then { start := place, stop := place + come }
  else { span with stop := if last = span.stop then place + come else place }

/-- Whether a replacement changes anything in it. -/
def meets (span : Span) (replacement : Replacement) : Bool :=
  let { place, gone, .. } := replacement
  !replacement.isNothing && place < span.stop && span.start < place + gone

end Span

/-- The characters of a span. -/
def Text.slice (text : Text) (span : Span) : String :=
  ((text.split span.start).2.split span.length).1.toString

/-- Where some words of a text are. -/
structure Mark where
  /-- The words or, once they are gone, what has been written in their place since. -/
  span : Span
  /-- Whether all of their characters have been deleted. -/
  isGone : Bool := false
deriving Repr, DecidableEq, Inhabited

namespace Mark

def replace (mark : Mark) (replacement : Replacement) : Mark :=
  let { place, gone, come } := replacement
  let { span, isGone } := mark
  if isGone && gone == 0 && place == span.stop then { mark with span := { span with stop := place + come } }
  else
    let isLost := 0 < gone && place ≤ span.start && span.stop ≤ place + gone
    { span := span.replace replacement, isGone := isGone || isLost }

/-- Where the words are after an edit that does this. -/
def follow (mark : Mark) (replacements : List Replacement) : Mark :=
  replacements.foldl replace mark

/-- Whether an edit that does this changes any of the words. -/
def isTouched (mark : Mark) : List Replacement → Bool
  | [] => false
  | first :: rest => mark.span.meets first || (mark.replace first).isTouched rest

end Mark

/-! ### What does nothing -/

theorem Span.replace_nothing {span : Span} {replacement : Replacement} (nothing : replacement.isNothing) :
    span.replace replacement = span := by
  obtain ⟨place, gone, come⟩ := replacement
  obtain ⟨start, stop⟩ := span
  simp only [Replacement.isNothing, beq_iff_eq] at nothing
  obtain rfl : gone = 0 := by omega
  obtain rfl : come = 0 := by omega
  simp only [replace]
  grind

namespace Mark

theorem replace_nothing {mark : Mark} {replacement : Replacement} (nothing : replacement.isNothing) :
    mark.replace replacement = mark := by
  obtain ⟨span, isGone⟩ := mark
  have same := Span.replace_nothing (span := span) nothing
  obtain ⟨place, gone, come⟩ := replacement
  simp only [Replacement.isNothing, beq_iff_eq] at nothing
  obtain rfl : gone = 0 := by omega
  obtain rfl : come = 0 := by omega
  simp only [replace, same]
  split <;> simp_all

theorem follow_filter (mark : Mark) (replacements : List Replacement) :
    mark.follow (replacements.filter (!·.isNothing)) = mark.follow replacements := by
  induction replacements generalizing mark with
  | nil => rfl
  | cons first rest ih =>
    simp only [follow, List.filter_cons, List.foldl_cons] at ih ⊢
    split
    · exact ih _
    · next nothing =>
      rw [replace_nothing (by simpa using nothing)]
      exact ih _

/-! ### No edit takes a mark out of the text -/

/-- Whether a text of this length has all of it. Words that are not gone have at least one character. -/
def Within (mark : Mark) (length : Nat) : Prop :=
  mark.span.start ≤ mark.span.stop ∧ mark.span.stop ≤ length ∧ (mark.isGone ∨ mark.span.start < mark.span.stop)

theorem replace_within {mark : Mark} {place gone come rest : Nat} (within : mark.Within (place + gone + rest)) :
    (mark.replace { place, gone, come }).Within (place + come + rest) := by
  obtain ⟨⟨start, stop⟩, isGone⟩ := mark
  simp only [Within] at within
  simp only [replace, Span.replace, Within]
  grind

theorem follow_go_within {op : Op} {text after : List Char} (applied : op.run text = some after) {mark : Mark}
    {place gone come : Nat} (within : mark.Within (place + gone + text.length)) :
    (mark.follow (Op.stretches op { place, gone, come })).Within (place + come + after.length) := by
  induction op generalizing text after mark place gone come with
  | nil =>
    obtain rfl : text = after := by simpa [Op.run] using applied
    exact replace_within within
  | cons step op ih =>
    cases step with
    | retain count =>
      have inside := Op.inside_of_run_retain applied
      simp only [Op.run, inside, ↓reduceIte, Option.map_eq_some_iff] at applied
      obtain ⟨rest, applied, rfl⟩ := applied
      have next := ih (mark := mark.replace { place, gone, come }) (place := place + come + count) (gone := 0) (come := 0)
        applied (by
          obtain ⟨ordered, last, sound⟩ := replace_within (come := come) within
          exact ⟨ordered, by rw [List.length_drop]; omega, sound⟩)
      simp only [Op.stretches, follow, List.foldl_cons, List.length_append, List.length_take, Nat.min_eq_left inside]
      simpa [follow, Nat.add_assoc] using next
    | insert text =>
      simp only [Op.run, Option.map_eq_some_iff] at applied
      obtain ⟨rest, applied, rfl⟩ := applied
      have next := ih (come := come + text.length) applied within
      simpa [Op.stretches, Nat.add_assoc, String.length_toList] using next
    | delete count =>
      have inside := Op.inside_of_run_delete applied
      simp only [Op.run, inside, ↓reduceIte] at applied
      have next := ih (mark := mark) (place := place) (gone := gone + count) (come := come) applied (by
        obtain ⟨ordered, last, sound⟩ := within
        exact ⟨ordered, by rw [List.length_drop]; omega, sound⟩)
      simpa [Op.stretches] using next

/-- After an edit, everything that a mark is about is in the text, and it is about something unless its words are gone. -/
theorem follow_within {op : Op} {text after : Text} (applied : op.apply text = some after) {mark : Mark}
    (within : mark.Within text.length) : (mark.follow op.replacements).Within after.length := by
  rw [Op.apply_eq_some] at applied
  rw [Text.length_eq, ← String.length_toList] at within ⊢
  have := follow_go_within applied (place := 0) (gone := 0) (come := 0) (by simpa using within)
  simpa [Op.replacements_eq, follow_filter] using this

/-! ### Edits elsewhere leave a mark at the same words -/

theorem isTouched_filter (mark : Mark) (replacements : List Replacement) :
    mark.isTouched (replacements.filter (!·.isNothing)) = mark.isTouched replacements := by
  induction replacements generalizing mark with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.filter_cons]
    split
    · simp only [isTouched, ih]
    · next nothing =>
      have nothing : first.isNothing := by simpa using nothing
      have : mark.span.meets first = false := by simp [Span.meets, nothing]
      simp only [isTouched, ih, this, replace_nothing nothing, Bool.false_or]

/-- The characters of a span, in a list of them. -/
private def of (span : Span) (text : List Char) : List Char :=
  (text.drop span.start).take span.length

private theorem replace_of {mark : Mark} (alive : mark.isGone = false) {front gone come rest : List Char}
    {length : Nat} (within : mark.Within length)
    (untouched : mark.span.meets { place := front.length, gone := gone.length, come := come.length } = false) :
    let next := mark.replace { place := front.length, gone := gone.length, come := come.length }
    of next.span (front ++ come ++ rest) = of mark.span (front ++ gone ++ rest) ∧ next.isGone = false := by
  obtain ⟨⟨start, stop⟩, isGone⟩ := mark
  obtain rfl : isGone = false := alive
  obtain ⟨_, _, sound⟩ := within
  simp only [Bool.false_eq_true, false_or] at sound
  simp only [Span.meets, Replacement.isNothing, Bool.and_eq_false_iff, decide_eq_false_iff_not] at untouched
  simp only [replace, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  refine ⟨?_, by grind⟩
  simp only [Span.replace, of, Span.length]
  apply List.ext_getElem?
  intro index
  split
  · simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append]
    grind
  · split
    · simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append]
      grind
    · have nothing : gone.length + come.length = 0 := by grind
      obtain rfl : gone = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : come = [] := List.length_eq_zero_iff.1 (by omega)
      grind

private theorem follow_go_of {op : Op} {text after : List Char} (applied : op.run text = some after) {mark : Mark}
    (alive : mark.isGone = false) {front gone come : List Char}
    (within : mark.Within (front.length + gone.length + text.length))
    (untouched : mark.isTouched
      (Op.stretches op { place := front.length, gone := gone.length, come := come.length }) = false) :
    let next := mark.follow (Op.stretches op { place := front.length, gone := gone.length, come := come.length })
    of next.span (front ++ come ++ after) = of mark.span (front ++ gone ++ text) ∧ next.isGone = false := by
  induction op generalizing text after mark front gone come with
  | nil =>
    obtain rfl : text = after := by simpa [Op.run] using applied
    simp only [Op.stretches, isTouched, Bool.or_false] at untouched
    exact replace_of alive within untouched
  | cons step op ih =>
    cases step with
    | retain count =>
      have inside := Op.inside_of_run_retain applied
      simp only [Op.run, inside, ↓reduceIte, Option.map_eq_some_iff] at applied
      obtain ⟨rest, applied, rfl⟩ := applied
      simp only [Op.stretches, isTouched, Bool.or_eq_false_iff] at untouched
      obtain ⟨same, alive'⟩ := replace_of (rest := text) alive within untouched.1
      have within' := replace_within (come := come.length) within
      have length : (front ++ come ++ text.take count).length + ([] : List Char).length + (text.drop count).length =
          front.length + come.length + text.length := by
        simp only [List.length_append, List.length_take, List.length_drop, List.length_nil]
        omega
      have next := ih (front := front ++ come ++ text.take count) (gone := []) (come := []) applied alive' (length ▸ within')
        (by simpa [Nat.min_eq_left inside, Nat.add_assoc] using untouched.2)
      rw [Op.stretches, follow, List.foldl_cons, ← same]
      simpa [follow, Nat.min_eq_left inside, Nat.add_assoc] using next
    | insert text =>
      simp only [Op.run, Option.map_eq_some_iff] at applied
      obtain ⟨rest, applied, rfl⟩ := applied
      have next := ih (come := come ++ text.toList) applied alive within
        (by simpa [Op.stretches, String.length_toList] using untouched)
      simpa [Op.stretches, String.length_toList] using next
    | delete count =>
      have inside := Op.inside_of_run_delete applied
      simp only [Op.run, inside, ↓reduceIte] at applied
      obtain ⟨ordered, last, sound⟩ := within
      have next := ih (front := front) (gone := gone ++ text.take count) (come := come) applied alive
        ⟨ordered, by simp [Nat.min_eq_left inside]; omega, sound⟩
        (by simpa [Op.stretches, Nat.min_eq_left inside] using untouched)
      simpa [Op.stretches, Nat.min_eq_left inside] using next

private theorem toList_slice (text : Text) (span : Span) : (text.slice span).toList = of span text.toString.toList := by
  simp [Text.slice, of, Text.toList_split]

/-- An edit elsewhere leaves a mark at the same words. -/
theorem slice_follow {op : Op} {text after : Text} (applied : op.apply text = some after) {mark : Mark}
    (alive : mark.isGone = false) (within : mark.Within text.length) (untouched : mark.isTouched op.replacements = false) :
    after.slice (mark.follow op.replacements).span = text.slice mark.span ∧
      (mark.follow op.replacements).isGone = false := by
  rw [Op.apply_eq_some] at applied
  rw [Text.length_eq, ← String.length_toList] at within
  rw [Op.replacements_eq, isTouched_filter] at untouched
  rw [Op.replacements_eq, follow_filter, ← String.toList_inj, toList_slice, toList_slice]
  simpa using follow_go_of applied alive (front := []) (gone := []) (come := []) (by simpa using within) untouched

end Mark

end Collab
