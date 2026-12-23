import Init.Internal.Order.While

/-!
Loops, and the arrays that they change. What holds before a loop, and what every step of it keeps, holds at the end.
-/

namespace Pdf.Flate

/-- A loop over numbers. -/
theorem forIn_range {β : Type} {start stop : Nat} {init : β} {f : Nat → β → Id (ForInStep β)} (motive : Nat → β → Prop)
    (first : motive start init)
    (step : ∀ i state, start ≤ i → i < stop → motive i state → ∃ next, f i state = pure (.yield next) ∧ motive (i + 1) next) :
    motive (max start stop) (forIn [start:stop] init f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have size : ([start:stop] : Std.Legacy.Range).size = stop - start := by simp [Std.Legacy.Range.size]
  rw [size, show max start stop = start + (stop - start) by omega]
  have inside : start + (stop - start) ≤ stop ∨ stop - start = 0 := by omega
  generalize stop - start = count at *
  clear size
  induction count generalizing start init with
  | zero => simpa using first
  | succ count ih =>
    obtain ⟨next, same, holds⟩ := step start init (Nat.le_refl _) (by omega) first
    rw [List.range'_succ, List.forIn_cons, same]
    have := ih (start := start + 1) (first := holds) (step := fun i state _ _ => step i state (by omega) (by omega)) (by omega)
    rwa [show start + 1 + count = start + (count + 1) by omega] at this

/-- A loop over what is in an array. -/
theorem forIn_array {α β : Type} {items : Array α} {init : β} {f : α → β → Id (ForInStep β)} (motive : Nat → β → Prop)
    (first : motive 0 init)
    (step : ∀ i (inside : i < items.size) state, motive i state →
      ∃ next, f items[i] state = pure (.yield next) ∧ motive (i + 1) next) :
    motive items.size (forIn items init f).run := by
  have go (rest : List α) (i : Nat) (state : β) (same : items.toList.drop i = rest) (inside : i ≤ items.size)
      (holds : motive i state) : motive items.size (forIn rest state f).run := by
    induction rest generalizing i state with
    | nil =>
      have : items.size ≤ i := by simpa using List.drop_eq_nil_iff.1 same
      have : i = items.size := by omega
      subst this
      exact holds
    | cons item rest ih =>
      have less : i < items.size := by
        apply Nat.lt_of_not_le
        intro more
        rw [List.drop_eq_nil_of_le (by simpa using more)] at same
        cases same
      rw [List.drop_eq_getElem_cons (by simpa using less), List.cons.injEq] at same
      obtain ⟨here, same⟩ := same
      obtain ⟨next, step, holds⟩ := step i less state holds
      rw [List.forIn_cons, ← here, Array.getElem_toList, step]
      exact ih (i + 1) next same less holds
  rw [← Array.forIn_toList]
  exact go _ 0 init rfl (Nat.zero_le _) first

/-- A loop over the places of an array, which knows that they are inside. -/
theorem forIn'_range {β : Type} {stop : Nat} {init : β}
    {f : (i : Nat) → i ∈ ([:stop] : Std.Legacy.Range) → β → Id (ForInStep β)} (motive : Nat → β → Prop) (first : motive 0 init)
    (step : ∀ i (inside : i ∈ ([:stop] : Std.Legacy.Range)) state, motive i state →
      ∃ next, f i inside state = pure (.yield next) ∧ motive (i + 1) next) :
    motive stop (forIn' [:stop] init f).run := by
  have go (count i : Nat) (state : β) (g : (i' : Nat) → i' ∈ List.range' i count → β → Id (ForInStep β)) (all : i + count = stop)
      (same : ∀ i' inside inside' state, g i' inside state = f i' inside' state) (holds : motive i state) :
      motive stop (forIn' (List.range' i count) state g).run := by
    induction count generalizing i state with
    | zero =>
      subst all
      exact holds
    | succ count ih =>
      have inside : i ∈ ([:stop] : Std.Legacy.Range) := ⟨Nat.zero_le _, (by omega : i < stop), Nat.mod_one _⟩
      obtain ⟨next, step, holds⟩ := step i inside state holds
      simp only [List.range'_succ, List.forIn'_cons]
      rw [same i _ inside, step]
      exact ih (i + 1) next _ (by omega) (fun i' inside inside' state => same i' _ inside' state) holds
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  refine go _ 0 init _ ?_ (fun i' inside inside' state => rfl) first
  simp [Std.Legacy.Range.size]

/-- A `while` loop, if every step of it makes something smaller. -/
theorem forIn_loop {β : Type} {init : β} {f : Unit → β → Id (ForInStep β)} (measure : β → Nat) (motive goal : β → Prop)
    (first : motive init)
    (step : ∀ state, motive state →
      (∃ next, f () state = pure (.yield next) ∧ motive next ∧ measure next < measure state) ∨
        ∃ last, f () state = pure (.done last) ∧ goal last) :
    goal (forIn Lean.Loop.mk init f).run := by
  have go (most : Nat) (state : β) (small : measure state < most) (holds : motive state) :
      goal (Lean.Loop.forIn Lean.Loop.mk state f).run := by
    induction most generalizing state with
    | zero => omega
    | succ most ih =>
      rw [Lean.Loop.forIn_eq_of_monadTail]
      rcases step state holds with ⟨next, same, holds, less⟩ | ⟨last, same, reached⟩
      · rw [same]
        exact ih next (by omega) holds
      · rw [same]
        exact reached
  exact go _ init (Nat.lt_succ_self _) first

/-! ## Arrays -/

theorem getElem!_modify {α : Type} [Inhabited α] {items : Array α} {place : Nat} (inside : place < items.size) (change : α → α)
    (other : Nat) : (items.modify place change)[other]! = if other = place then change items[place]! else items[other]! := by
  grind

theorem getElem!_set! {α : Type} [Inhabited α] {items : Array α} {place : Nat} (inside : place < items.size) (item : α)
    (other : Nat) : (items.set! place item)[other]! = if other = place then item else items[other]! := by
  grind

theorem getElem!_push {α : Type} [Inhabited α] (items : Array α) (item : α) (other : Nat) :
    (items.push item)[other]! = if other = items.size then item else items[other]! := by
  grind

theorem getElem!_replicate {α : Type} [Inhabited α] (count : Nat) (item : α) (place : Nat) :
    (Array.replicate count item)[place]! = if place < count then item else default := by
  grind

end Pdf.Flate
