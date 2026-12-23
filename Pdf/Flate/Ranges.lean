import Pdf.Deflate

/-! Lengths and distances of copies have a code for each range, and bits that tell which one of the range it is. -/

namespace Pdf.Flate

/-- Where numbers grow, those up to `value` come first. -/
private theorem le_iff_lt_countP {numbers : List Nat} (grows : numbers.Pairwise (· < ·)) (value : Nat) {place : Nat}
    (inside : place < numbers.length) : numbers[place] ≤ value ↔ place < numbers.countP (· ≤ value) := by
  induction numbers generalizing place with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨least, grows⟩ := List.pairwise_cons.1 grows
    rw [List.countP_cons]
    by_cases small : first ≤ value
    · cases place with
      | zero => simp [small]
      | succ place => simp [small, ih grows (by simpa using inside)]
    · have none : rest.countP (· ≤ value) = 0 := by
        rw [List.countP_eq_zero]
        intro other here
        have := least other here
        simp only [decide_eq_true_eq]
        omega
      cases place with
      | zero => simp [small, none]
      | succ place =>
        have := least _ (List.getElem_mem (show place < rest.length by simpa using inside))
        simp only [List.getElem_cons_succ, small, none, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

/-- `rangeOf` finds the last range that starts at `value` or before. -/
theorem rangeOf_spec {bases : Array UInt16} (grows : (bases.toList.map (·.toNat)).Pairwise (· < ·)) (few : bases.size ≤ 256)
    (some : 0 < bases.size) {value : Nat} (least : bases[0]!.toNat ≤ value) :
    let range := (rangeOf bases value).toNat
    range < bases.size ∧ bases[range]!.toNat ≤ value ∧ ∀ next, range < next → next < bases.size → value < bases[next]!.toNat := by
  have place {i : Nat} (inside : i < bases.size) : bases[i]!.toNat ≤ value ↔ i < bases.countP (·.toNat ≤ value) := by
    have := le_iff_lt_countP grows value (place := i) (by simpa using inside)
    rw [List.countP_map] at this
    rw [getElem!_pos bases i inside, ← Array.countP_toList]
    simpa [Function.comp_def] using this
  have first := (place some).1 least
  have most : bases.countP (·.toNat ≤ value) ≤ bases.size := Array.countP_le_size
  have range : (rangeOf bases value).toNat = bases.countP (·.toNat ≤ value) - 1 := by
    rw [rangeOf, UInt8.toNat_ofNat']
    omega
  dsimp only
  rw [range]
  refine ⟨by omega, (place (by omega)).2 (by omega), fun next more inside => ?_⟩
  have := place (i := next) inside
  omega

/-- The code for a copy's length, and the bits after it. -/
theorem lengthRange_spec {length : Nat} (least : 3 ≤ length) (most : length ≤ 258) :
    let range := lengthRange length
    range ≤ 28 ∧ lengthBase[range]!.toNat ≤ length ∧ length - lengthBase[range]!.toNat < 2 ^ lengthExtra[range]!.toNat := by
  have same : lengthRange length = (rangeOf lengthBase length).toNat := by
    rw [lengthRange, lengthRanges, getElem!_pos _ _ (by simp [longestCopy]; omega), Array.getElem_ofFn]
  obtain ⟨inside, low, high⟩ := rangeOf_spec (bases := lengthBase) (by decide) (by decide) (by decide) (value := length) least
  dsimp only
  rw [same]
  generalize (rangeOf lengthBase length).toNat = range at *
  refine ⟨Nat.le_of_lt_succ inside, low, ?_⟩
  by_cases last : range = 28
  · subst last
    exact Nat.lt_of_le_of_lt (show length - 258 ≤ 0 by omega) (Nat.two_pow_pos _)
  · have less : range < 28 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) last
    have next := (show ∀ range, range < 28 → lengthBase[range + 1]!.toNat ≤ lengthBase[range]!.toNat + 2 ^ lengthExtra[range]!.toNat by decide) range less
    have := high (range + 1) (Nat.lt_succ_self _) (Nat.succ_lt_succ less)
    omega

/-- The code for a copy's distance, and the bits after it. -/
theorem distanceRange_spec {distance : Nat} (least : 1 ≤ distance) (most : distance ≤ 32768) :
    let range := distanceRange distance
    range ≤ 29 ∧ distanceBase[range]!.toNat ≤ distance ∧ distance - distanceBase[range]!.toNat < 2 ^ distanceExtra[range]!.toNat := by
  let value := if distance - 1 < 256 then distance else (distance - 1) / 128 * 128 + 1
  have same : distanceRange distance = (rangeOf distanceBase value).toNat := by
    have shift : (distance - 1) >>> 7 = (distance - 1) / 128 := Nat.shiftRight_eq_div_pow _ 7
    rw [distanceRange, distanceRanges]
    dsimp only
    rw [shift, getElem!_pos _ _ (by simp only [Array.size_ofFn]; split <;> omega), Array.getElem_ofFn]
    dsimp only [value]
    split
    · rw [Nat.sub_add_cancel least]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have some : 1 ≤ value := by dsimp only [value]; split <;> omega
  obtain ⟨inside, low, high⟩ := rangeOf_spec (bases := distanceBase) (by decide) (by decide) (by decide) (value := value) some
  dsimp only
  rw [same]
  generalize (rangeOf distanceBase value).toNat = range at *
  replace high (next : Nat) (more : range < next) (inside : next < 30) : distance < distanceBase[next]!.toNat := by
    have := high next more inside
    have starts := (show ∀ next, next < 30 → distanceBase[next]!.toNat ≤ 257 ∨ distanceBase[next]!.toNat % 128 = 1 by decide) next inside
    dsimp only [value] at this
    split at this <;> omega
  have : value ≤ distance := by dsimp only [value]; split <;> omega
  refine ⟨Nat.le_of_lt_succ inside, by omega, ?_⟩
  by_cases last : range = 29
  · subst last
    exact show distance - 24577 < 8192 by omega
  · have less : range < 29 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) last
    have next := (show ∀ range, range < 29 →
      distanceBase[range + 1]!.toNat ≤ distanceBase[range]!.toNat + 2 ^ distanceExtra[range]!.toNat by decide) range less
    have := high (range + 1) (Nat.lt_succ_self _) (Nat.succ_lt_succ less)
    omega

end Pdf.Flate
