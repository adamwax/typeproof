import Collab.Op

namespace Collab.Op

/-- What an op means: `apply` on a plain list of characters. -/
def run : Op → List Char → Option (List Char)
  | [], rest => some rest
  | .retain count :: op, rest =>
    if count ≤ rest.length then (run op (rest.drop count)).map (rest.take count ++ ·) else none
  | .insert text :: op, rest => (run op rest).map (text.toList ++ ·)
  | .delete count :: op, rest => if count ≤ rest.length then run op (rest.drop count) else none

theorem run_go (op : Op) (done rest : Text) :
    (apply.go op done rest).map (·.toString.toList) =
      (run op rest.toString.toList).map (done.toString.toList ++ ·) := by
  induction op generalizing done rest with
  | nil => simp [apply.go, run]
  | cons step op ih =>
    cases step with
    | retain count =>
      have length := rest.length_eq
      rw [← String.length_toList] at length
      have parts := rest.toList_split count
      simp only [apply.go, run, length]
      split
      · simp [ih, parts, Function.comp_def]
      · rfl
    | insert text => simp [apply.go, run, ih, Function.comp_def]
    | delete count =>
      have length := rest.length_eq
      rw [← String.length_toList] at length
      have parts := rest.toList_split count
      simp only [apply.go, run, length]
      split
      · simp [ih, parts]
      · rfl

/-- `apply` does to the rope what `run` does to its characters. -/
theorem apply_eq_run (op : Op) (text : Text) :
    (op.apply text).map (·.toString.toList) = run op text.toString.toList := by
  simp [apply, run_go]

theorem apply_eq_some {op : Op} {text result : Text} :
    op.apply text = some result ↔ run op text.toString.toList = some result.toString.toList := by
  rw [← apply_eq_run]
  constructor
  · intro h; simp [h]
  · intro h
    obtain ⟨other, eq, same⟩ := Option.map_eq_some_iff.1 h
    rw [eq, Text.toString_injective (String.toList_inj.1 same)]

theorem run_append_congr {a b : Op} (same : ∀ text, run a text = run b text) (front : Op)
    (text : List Char) : run (front ++ a) text = run (front ++ b) text := by
  induction front generalizing text with
  | nil => exact same text
  | cons step front ih => cases step <;> simp only [List.cons_append, run, ih]

theorem run_retain_add (m n : Nat) (op : Op) (text : List Char) :
    run (.retain (m + n) :: op) text = run (.retain m :: .retain n :: op) text := by
  simp only [run, List.length_drop, List.drop_drop]
  by_cases hm : m ≤ text.length <;> by_cases hn : n ≤ text.length - m
  · rw [ite_eq_left (by omega), ite_eq_left hm, ite_eq_left hn]
    simp [List.take_add, Function.comp_def]
  · rw [ite_eq_right (by omega), ite_eq_left hm, ite_eq_right hn]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right hm]
  · rw [ite_eq_right (by omega), ite_eq_right hm]

theorem run_delete_add (m n : Nat) (op : Op) (text : List Char) :
    run (.delete (m + n) :: op) text = run (.delete m :: .delete n :: op) text := by
  simp only [run, List.length_drop, List.drop_drop]
  by_cases hm : m ≤ text.length <;> by_cases hn : n ≤ text.length - m
  · rw [ite_eq_left (by omega), ite_eq_left hm, ite_eq_left hn]
  · rw [ite_eq_right (by omega), ite_eq_left hm, ite_eq_right hn]
  · rw [ite_eq_right (by omega), ite_eq_right hm]
  · rw [ite_eq_right (by omega), ite_eq_right hm]

theorem run_push (done : Op) (step : Step) (rest : Op) (text : List Char) :
    run ((push done step).reverse ++ rest) text = run (done.reverse ++ step :: rest) text := by
  fun_cases push done step
  · exact run_append_congr (fun text => by simp [run]) _ text
  · exact run_append_congr (fun text => by simp [run]) _ text
  · exact run_append_congr (fun text => by simp [run]) _ text
  · simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact run_append_congr (run_retain_add _ _ _) _ text
  · simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact run_append_congr (fun text => by simp [run, Function.comp_def]) _ text
  · simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact run_append_congr (run_delete_add _ _ _) _ text
  · simp

theorem run_finish (done rest : Op) (text : List Char) :
    run (finish done rest) text = run (done.reverse ++ rest) text := by
  induction rest generalizing done with
  | nil => simp [finish]
  | cons step rest ih => rw [← run_push, ← ih]; rfl

/-- Splits a retain in two. The first part is all taken from the text. -/
theorem run_retain_split {count m : Nat} (le : count ≤ m) (op : Op) (text : List Char)
    (inside : count ≤ text.length) :
    run (.retain m :: op) text =
      (run (retainMore (m - count) op) (text.drop count)).map (text.take count ++ ·) := by
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_retain_add, run, ite_eq_left inside, Nat.add_sub_cancel_left]
  congr 1
  simp only [retainMore]
  split
  · rename_i h; simp [h, run]
  · rfl

theorem run_delete_split {count m : Nat} (le : count ≤ m) (op : Op) (text : List Char)
    (inside : count ≤ text.length) :
    run (.delete m :: op) text = run (deleteMore (m - count) op) (text.drop count) := by
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_delete_add, run, ite_eq_left inside, Nat.add_sub_cancel_left]
  simp only [deleteMore]
  split
  · rename_i h; simp [h, run]
  · rfl

theorem run_insertMore (text : String) (op : Op) (rest : List Char) :
    run (insertMore text op) rest = (run op rest).map (text.toList ++ ·) := by
  simp only [insertMore]
  split
  · rename_i h; simp [String.length_eq_zero_iff.1 h]
  · rfl

/-- `transform` without its accumulators, which is easier to reason about. -/
def cross : Op → Op → Op × Op
  | .insert text :: left, right =>
    let next := cross left right
    (.insert text :: next.1, .retain text.length :: next.2)
  | left, .insert text :: right =>
    let next := cross left right
    (.retain text.length :: next.1, .insert text :: next.2)
  | [], right => ([], right)
  | left, [] => (left, [])
  | .retain m :: left, .retain n :: right =>
    let count := min m n
    let next := cross (retainMore (m - count) left) (retainMore (n - count) right)
    (.retain count :: next.1, .retain count :: next.2)
  | .delete m :: left, .delete n :: right =>
    let count := min m n
    cross (deleteMore (m - count) left) (deleteMore (n - count) right)
  | .delete m :: left, .retain n :: right =>
    let count := min m n
    let next := cross (deleteMore (m - count) left) (retainMore (n - count) right)
    (.delete count :: next.1, next.2)
  | .retain m :: left, .delete n :: right =>
    let count := min m n
    let next := cross (retainMore (m - count) left) (deleteMore (n - count) right)
    (next.1, .delete count :: next.2)
termination_by left right => left.length + right.length
decreasing_by all_goals grind [length_retainMore, length_deleteMore]

theorem run_transform_go (left right left' right' : Op) (text : List Char) :
    run (transform.go left right left' right').1 text = run (left'.reverse ++ (cross left right).1) text ∧
      run (transform.go left right left' right').2 text =
        run (right'.reverse ++ (cross left right).2) text := by
  fun_induction transform.go left right left' right' <;> rw [cross] <;>
    simp_all [run_push, run_finish] <;> exact ⟨rfl, rfl⟩

theorem run_retain_front {count : Nat} {front : List Char} (length : front.length = count) (op : Op)
    (rest : List Char) :
    run (.retain count :: op) (front ++ rest) = (run op rest).map (front ++ ·) := by
  subst length
  simp [run]

theorem run_delete_front {count : Nat} {front : List Char} (length : front.length = count) (op : Op)
    (rest : List Char) : run (.delete count :: op) (front ++ rest) = run op rest := by
  subst length
  simp [run]

theorem inside_of_run_retain {count : Nat} {op : Op} {text out : List Char}
    (h : run (.retain count :: op) text = some out) : count ≤ text.length := by
  simp only [run] at h
  split at h
  · assumption
  · contradiction

theorem inside_of_run_delete {count : Nat} {op : Op} {text out : List Char}
    (h : run (.delete count :: op) text = some out) : count ≤ text.length := by
  simp only [run] at h
  split at h
  · assumption
  · contradiction

theorem run_cross {left right : Op} {text x y : List Char} (hx : run left text = some x)
    (hy : run right text = some y) :
    ∃ both, run (cross left right).2 x = some both ∧ run (cross left right).1 y = some both := by
  fun_induction cross left right generalizing text x y with
  | case1 inserted left right next ih =>
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨both, h2, h1⟩ := ih hx' hy
    exact ⟨inserted.toList ++ both, by rw [run_retain_front String.length_toList, h2]; rfl,
      by rw [run, h1]; rfl⟩
  | case2 left inserted right _ next ih =>
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨both, h2, h1⟩ := ih hx hy'
    exact ⟨inserted.toList ++ both, by rw [run, h2]; rfl,
      by rw [run_retain_front String.length_toList, h1]; rfl⟩
  | case3 right =>
    obtain rfl : text = x := by simpa [run] using hx
    exact ⟨y, hy, rfl⟩
  | case4 left =>
    obtain rfl : text = y := by simpa [run] using hy
    exact ⟨x, rfl, hx⟩
  | case5 m left n right count next ih =>
    have inside := Nat.le_trans (Nat.min_le_left m n) (inside_of_run_retain hx)
    rw [run_retain_split (Nat.min_le_left m n) _ _ inside] at hx
    rw [run_retain_split (Nat.min_le_right m n) _ _ inside] at hy
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨both, h2, h1⟩ := ih hx' hy'
    have length := List.length_take_of_le inside
    exact ⟨text.take count ++ both, by rw [run_retain_front length, h2]; rfl,
      by rw [run_retain_front length, h1]; rfl⟩
  | case6 m left n right count ih =>
    have inside := Nat.le_trans (Nat.min_le_left m n) (inside_of_run_delete hx)
    rw [run_delete_split (Nat.min_le_left m n) _ _ inside] at hx
    rw [run_delete_split (Nat.min_le_right m n) _ _ inside] at hy
    exact ih hx hy
  | case7 m left n right count next ih =>
    have inside := Nat.le_trans (Nat.min_le_left m n) (inside_of_run_delete hx)
    rw [run_delete_split (Nat.min_le_left m n) _ _ inside] at hx
    rw [run_retain_split (Nat.min_le_right m n) _ _ inside] at hy
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨both, h2, h1⟩ := ih hx hy'
    exact ⟨both, h2, by rw [run_delete_front (List.length_take_of_le inside), h1]⟩
  | case8 m left n right count next ih =>
    have inside := Nat.le_trans (Nat.min_le_left m n) (inside_of_run_retain hx)
    rw [run_retain_split (Nat.min_le_left m n) _ _ inside] at hx
    rw [run_delete_split (Nat.min_le_right m n) _ _ inside] at hy
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨both, h2, h1⟩ := ih hx' hy
    exact ⟨both, by rw [run_delete_front (List.length_take_of_le inside), h2], h1⟩

/--
Edits of the same text can be applied in either order: `left` then the rewritten `right` gives the
same text as `right` then the rewritten `left`.
-/
theorem transform_converges {left right : Op} {text afterLeft afterRight : Text}
    (hl : left.apply text = some afterLeft) (hr : right.apply text = some afterRight) :
    ∃ both, (transform left right).2.apply afterLeft = some both ∧
      (transform left right).1.apply afterRight = some both := by
  obtain ⟨both, h2, h1⟩ := run_cross (apply_eq_some.1 hl) (apply_eq_some.1 hr)
  have go := run_transform_go left right [] []
  refine ⟨.ofString (.ofList both), apply_eq_some.2 ?_, apply_eq_some.2 ?_⟩ <;>
    simp [transform, go, h1, h2]

/-- `compose` without its accumulator. -/
def chain : Op → Op → Op
  | first, .insert text :: second => .insert text :: chain first second
  | .delete count :: first, second => .delete count :: chain first second
  | [], second => second
  | first, [] => first
  | .retain m :: first, .retain n :: second =>
    let count := min m n
    .retain count :: chain (retainMore (m - count) first) (retainMore (n - count) second)
  | .retain m :: first, .delete n :: second =>
    let count := min m n
    .delete count :: chain (retainMore (m - count) first) (deleteMore (n - count) second)
  | .insert text :: first, .retain n :: second =>
    let parts := cut text n
    .insert parts.1 :: chain (insertMore parts.2 first) (retainMore (n - text.length) second)
  | .insert text :: first, .delete n :: second =>
    chain (insertMore (cut text n).2 first) (deleteMore (n - text.length) second)
termination_by first second => first.length + second.length
decreasing_by all_goals grind [length_retainMore, length_deleteMore, length_insertMore, length_cut]

theorem run_compose_go (first second done : Op) (text : List Char) :
    run (compose.go first second done) text = run (done.reverse ++ chain first second) text := by
  fun_induction compose.go first second done <;> rw [chain] <;>
    simp_all [run_push, run_finish] <;> rfl

/-- What follows an insert reads the inserted text first, then what comes after it. -/
theorem run_retain_inserted (text : String) (n : Nat) (op : Op) (rest : List Char) :
    run (.retain n :: op) (text.toList ++ rest) =
      (run (retainMore (n - text.length) op) ((cut text n).2.toList ++ rest)).map
        ((cut text n).1.toList ++ ·) := by
  simp only [toList_cut]
  by_cases h : n ≤ text.length
  · have length : (text.toList.take n).length = n :=
      List.length_take_of_le (by rwa [String.length_toList])
    rw [Nat.sub_eq_zero_of_le h, retainMore, ite_eq_left rfl, ← run_retain_front length,
      ← List.append_assoc, List.take_append_drop]
  · have short : text.toList.length ≤ n := by rw [String.length_toList]; omega
    rw [run_retain_split (count := text.length) (by omega) _ _ (by simp [String.length_toList]),
      List.drop_of_length_le short,
      List.take_of_length_le short, ← String.length_toList]
    simp

theorem run_delete_inserted (text : String) (n : Nat) (op : Op) (rest : List Char) :
    run (.delete n :: op) (text.toList ++ rest) =
      run (deleteMore (n - text.length) op) ((cut text n).2.toList ++ rest) := by
  simp only [toList_cut]
  by_cases h : n ≤ text.length
  · have length : (text.toList.take n).length = n :=
      List.length_take_of_le (by rwa [String.length_toList])
    rw [Nat.sub_eq_zero_of_le h, deleteMore, ite_eq_left rfl]
    conv => lhs; rw [← List.take_append_drop n text.toList, List.append_assoc]
    exact run_delete_front length _ _
  · have short : text.toList.length ≤ n := by rw [String.length_toList]; omega
    rw [run_delete_split (count := text.length) (by omega) _ _ (by simp [String.length_toList]),
      List.drop_of_length_le short,
      ← String.length_toList]
    simp

theorem run_retain_take {count n : Nat} (le : count ≤ n) (op : Op) (text rest : List Char)
    (inside : count ≤ text.length) :
    run (.retain n :: op) (text.take count ++ rest) =
      (run (retainMore (n - count) op) rest).map (text.take count ++ ·) := by
  have length : (text.take count).length = count := List.length_take_of_le inside
  rw [run_retain_split le _ _ (by simp [length])]
  simp [length]

theorem run_delete_take {count n : Nat} (le : count ≤ n) (op : Op) (text rest : List Char)
    (inside : count ≤ text.length) :
    run (.delete n :: op) (text.take count ++ rest) = run (deleteMore (n - count) op) rest := by
  have length : (text.take count).length = count := List.length_take_of_le inside
  rw [run_delete_split le _ _ (by simp [length])]
  simp [length]

theorem run_chain (first second : Op) (text : List Char) :
    run (chain first second) text = (run first text).bind (run second) := by
  fun_induction chain first second generalizing text with
  | case1 first inserted second ih =>
    simp only [run, ih]
    cases run first text <;> rfl
  | case2 count first second _ ih =>
    simp only [run]
    split
    · exact ih _
    · rfl
  | case3 second => rfl
  | case4 first => simp [run]
  | case5 m first n second count ih =>
    by_cases inside : count ≤ text.length
    · rw [run, ite_eq_left inside, run_retain_split (Nat.min_le_left m n) _ _ inside, ih]
      cases run (retainMore (m - count) first) (text.drop count) with
      | none => rfl
      | some middle => exact (run_retain_take (Nat.min_le_right m n) _ _ _ inside).symm
    · rw [run, ite_eq_right inside, run, ite_eq_right (by omega)]
      rfl
  | case6 m first n second count ih =>
    by_cases inside : count ≤ text.length
    · rw [run_delete_split (Nat.le_refl count) _ _ inside, Nat.sub_self, deleteMore, ite_eq_left rfl,
        run_retain_split (Nat.min_le_left m n) _ _ inside, ih]
      cases run (retainMore (m - count) first) (text.drop count) with
      | none => rfl
      | some middle => exact (run_delete_take (Nat.min_le_right m n) _ _ _ inside).symm
    · simp only [run]
      rw [ite_eq_right inside, ite_eq_right (by omega)]
      rfl
  | case7 inserted first n second parts ih =>
    simp only [run, ih, run_insertMore]
    cases run first text with
    | none => rfl
    | some middle => exact (run_retain_inserted inserted n second middle).symm
  | case8 inserted first n second ih =>
    simp only [run, ih, run_insertMore]
    cases run first text with
    | none => rfl
    | some middle => exact (run_delete_inserted inserted n second middle).symm

/-- Applying a composed edit is applying the two edits in turn, and it fails exactly when they would. -/
theorem apply_compose (first second : Op) (text : Text) :
    (compose first second).apply text = (first.apply text).bind (second.apply ·) := by
  refine Option.ext fun result => ?_
  rw [apply_eq_some, compose, run_compose_go, List.reverse_nil, List.nil_append, run_chain,
    ← apply_eq_run, Option.bind_eq_some_iff, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_, h, hs⟩
    obtain ⟨middle, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨middle, hf, apply_eq_some.2 hs⟩
  · rintro ⟨middle, hf, hs⟩
    exact ⟨_, Option.map_eq_some_iff.2 ⟨middle, hf, rfl⟩, apply_eq_some.1 hs⟩

/-- `invert` without its accumulator. -/
def undo : Op → List Char → Op
  | [], _ => []
  | .retain count :: op, rest => .retain count :: undo op (rest.drop count)
  | .insert text :: op, rest => .delete text.length :: undo op rest
  | .delete count :: op, rest => .insert (.ofList (rest.take count)) :: undo op (rest.drop count)

theorem run_invert_go (op : Op) (rest : Text) (done : Op) (text : List Char) :
    run (invert.go op rest done) text = run (done.reverse ++ undo op rest.toString.toList) text := by
  induction op generalizing rest done with
  | nil => simp [invert.go, undo]
  | cons step op ih =>
    cases step with
    | retain count => simp [invert.go, undo, ih, run_push, Text.toList_split]
    | insert inserted => simp [invert.go, undo, ih, run_push]
    | delete count =>
      have : (rest.split count).1.toString = .ofList (rest.toString.toList.take count) := by
        rw [← String.toList_inj, (rest.toList_split count).1, String.toList_ofList]
      simp [invert.go, undo, ih, run_push, Text.toList_split, this]

theorem run_undo {op : Op} {text result : List Char} (h : run op text = some result) :
    run (undo op text) result = some text := by
  induction op generalizing text result with
  | nil => simpa [run, undo, eq_comm] using h
  | cons step op ih =>
    cases step with
    | retain count =>
      have inside := inside_of_run_retain h
      rw [run, ite_eq_left inside] at h
      obtain ⟨rest, h', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [undo, run_retain_front (List.length_take_of_le inside), ih h']
      simp
    | insert inserted =>
      obtain ⟨rest, h', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [undo, run_delete_front String.length_toList, ih h']
    | delete count =>
      have inside := inside_of_run_delete h
      rw [run, ite_eq_left inside] at h
      rw [undo, run, ih h]
      simp

/-- Undoing an edit gives back the text it was applied to. -/
theorem apply_invert {op : Op} {text result : Text} (h : op.apply text = some result) :
    (op.invert text).apply result = some text := by
  rw [apply_eq_some, invert, run_invert_go]
  exact run_undo (apply_eq_some.1 h)

end Collab.Op
