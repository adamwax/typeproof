import Pdf.Inflate
import Store.Bytes

/-! Copies of earlier bytes, which may reach into what they append. -/

namespace Pdf.Flate

/-! ## Bytes -/

theorem get!_eq (data : ByteArray) (i : Nat) : data.get! i = data[i]! := by
  by_cases h : i < data.size
  · rw [getElem!_pos data i h, ByteArray.getElem_eq_getElem_data]
    exact getElem!_pos data.data i h
  · rw [getElem!_neg data i h]
    exact getElem!_neg data.data i h

theorem getElem!_append (one other : ByteArray) (i : Nat) :
    (one ++ other)[i]! = if i < one.size then one[i]! else other[i - one.size]! := by
  split
  · next less =>
    rw [getElem!_pos one i less, getElem!_pos (one ++ other) i (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_left less]
  · next more =>
    by_cases inside : i < (one ++ other).size
    · rw [getElem!_pos _ i inside, ByteArray.getElem_append_right (by omega)]
      exact (getElem!_pos other _ _).symm
    · rw [getElem!_neg _ i inside, getElem!_neg other]
      rw [ByteArray.size_append] at inside
      omega

theorem getElem!_extract (data : ByteArray) {start stop i : Nat} (less : start + i < stop) :
    (data.extract start stop)[i]! = data[start + i]! := by
  by_cases inside : start + i < data.size
  · rw [getElem!_pos (data.extract start stop) i (by rw [ByteArray.size_extract]; omega), ByteArray.getElem_extract, getElem!_pos data _ inside]
  · rw [getElem!_neg data _ inside, getElem!_neg]
    rw [ByteArray.size_extract]
    omega

theorem ext_getElem! {one other : ByteArray} (size : one.size = other.size) (same : ∀ i, i < one.size → one[i]! = other[i]!) : one = other :=
  ByteArray.ext_getElem size fun i inside inside' => by
    rw [← getElem!_pos one i inside, ← getElem!_pos other i inside', same i inside]

/-! ## Copies -/

/-- `all` is `out` and `count` more bytes, each of which is the same as the one that stands as far before it as `source` before the end
of `out`. -/
structure Repeats (out : ByteArray) (source count : Nat) (all : ByteArray) : Prop where
  size : all.size = out.size + count
  kept : ∀ i, i < out.size → all[i]! = out[i]!
  same : ∀ i, i < count → all[out.size + i]! = all[source + i]!

theorem Repeats.unique {out one other : ByteArray} {source count : Nat} (first : Repeats out source count one)
    (second : Repeats out source count other) (inside : source < out.size) : one = other := by
  refine ext_getElem! (first.size.trans second.size.symm) fun i less => ?_
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have := first.size
    by_cases early : i < out.size
    · rw [first.kept i early, second.kept i early]
    · obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      rw [first.same more (by omega), second.same more (by omega), ih _ (by omega) (by omega)]

/-- A copy can be made in two steps, if the first one ends where the bytes start again. -/
theorem Repeats.trans {out first all : ByteArray} {source count times : Nat} (begun : Repeats out source (times * (out.size - source)) first)
    (rest : Repeats first source (count - times * (out.size - source)) all) (inside : source < out.size)
    (enough : times * (out.size - source) ≤ count) : Repeats out source count all := by
  have size := begun.size
  refine ⟨by rw [rest.size]; omega, fun i less => by rw [rest.kept i (by omega), begun.kept i less], fun i less => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i < times * (out.size - source)
    · rw [rest.kept _ (by omega), begun.same i early, rest.kept _ (by omega)]
    · obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      have again (step : Nat) (few : step ≤ times) : all[source + (step * (out.size - source) + more)]! = all[source + more]! := by
        induction step with
        | zero => simp
        | succ step ih' =>
          have less := Nat.mul_lt_mul_of_pos_right (show step < times by omega) (show 0 < out.size - source by omega)
          rw [← ih' (by omega), ← ih (step * (out.size - source) + more) (by omega) (by omega), Nat.succ_mul]
          congr 1
          omega
      rw [again times (Nat.le_refl _), ← rest.same more (by omega), size, Nat.add_assoc]

theorem repeats_copyBytewise {out : ByteArray} {source : Nat} (count : Nat) (inside : source < out.size) :
    Repeats out source count (copyBytewise out source count) := by
  induction count generalizing out source with
  | zero => exact ⟨rfl, fun _ _ => rfl, fun _ less => absurd less (Nat.not_lt_zero _)⟩
  | succ count ih =>
    obtain ⟨size, kept, same⟩ := ih (out := out.push (out.get! source)) (source := source + 1) (by rw [ByteArray.size_push]; omega)
    rw [ByteArray.size_push] at size kept same
    rw [copyBytewise]
    refine ⟨by omega, fun i less => by rw [kept i (by omega), ByteArray.getElem!_push_lt _ _ _ less], fun i less => ?_⟩
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [kept _ (Nat.lt_succ_self _), kept _ (by omega), ByteArray.getElem!_push_eq,
        ByteArray.getElem!_push_lt _ _ _ inside, get!_eq]
    | succ i =>
      rw [show out.size + (i + 1) = out.size + 1 + i by omega, same i (by omega)]
      congr 1
      omega

theorem repeats_append {out : ByteArray} {source count : Nat} (enough : source + count ≤ out.size) :
    Repeats out source count (out ++ out.extract source (source + count)) := by
  refine ⟨by rw [ByteArray.size_append, ByteArray.size_extract]; omega, fun i less => by rw [getElem!_append, ite_eq_left less], fun i less => ?_⟩
  rw [getElem!_append, getElem!_append, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, getElem!_extract _ (by omega)]

theorem repeats_copyBack {out : ByteArray} {source : Nat} (count : Nat) (inside : source < out.size) :
    Repeats out source count (copyBack out source count) := by
  fun_induction copyBack out source count with
  | case1 out count there few => exact repeats_copyBytewise count inside
  | case2 out count there many enough => exact repeats_append (by omega)
  | case3 out count there many past near size ih =>
    have begun := repeats_copyBytewise size inside
    replace ih := ih (by rw [begun.size]; omega)
    by_cases enough : 4 * there ≤ count
    · rw [show size = 4 * (out.size - source) by omega] at begun ih ⊢
      exact begun.trans ih inside enough
    · rw [show size = count by omega] at begun ih ⊢
      rw [Nat.sub_self] at ih ⊢
      rwa [ext_getElem! (one := copyBack _ source 0) ih.size fun i less => ih.kept i (by rw [ih.size] at less; exact less)]
  | case4 out count there many past far ih =>
    have begun := repeats_append (out := out) (source := source) (count := there) (by omega)
    rw [show source + there = out.size by omega] at begun
    replace ih := ih (by rw [begun.size]; omega)
    rw [show there = 1 * (out.size - source) by omega] at begun ih ⊢
    exact begun.trans ih inside (by omega)

end Pdf.Flate
