import Pdf.Flate.Codes

/-!
How long the codes of a block are. Whatever symbols it has, each of them gets a code, and the codes fit beside each other. Nothing here
says that they are the best ones.
-/

namespace Pdf.Flate

/-! ## How many codes there are of each length -/

/-- What changing one of the counts does. -/
theorem before_change (base : Nat) {counts counts' : Nat → Nat} {place : Nat} (some : 0 < place)
    (same : ∀ other, other ≠ place → counts other = counts' other) {length : Nat} (less : place < length) :
    before base counts length + counts' place * base ^ (length - place) =
      before base counts' length + counts place * base ^ (length - place) := by
  induction length with
  | zero => contradiction
  | succ length ih =>
    rw [before_succ base counts (by omega), before_succ base counts' (by omega)]
    by_cases last : place = length
    · subst last
      rw [before_congr base fun shorter _ less => same shorter (by omega), Nat.add_sub_cancel_left, Nat.pow_one]
      simp only [Nat.add_mul]
      omega
    · have := ih (by omega)
      rw [same length (Ne.symm last), Nat.succ_sub (by omega), Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
      simp only [← Nat.add_mul, Nat.add_right_comm _ (counts' length)]
      rw [this]

theorem before_none (base : Nat) {counts : Nat → Nat} {length : Nat} (none : ∀ shorter, 0 < shorter → shorter < length → counts shorter = 0) :
    before base counts length = 0 := by
  rw [before_congr base none]
  clear none
  induction length with
  | zero => rfl
  | succ length ih =>
    cases length with
    | zero => rfl
    | succ length => rw [before_succ base _ (Nat.succ_pos length), ih, Nat.add_zero, Nat.zero_mul]

/-- `counts` are for so many symbols, whose codes stand for so many codes of `limit` bits. -/
structure Codes (counts : Array Nat) (limit symbols codes : Nat) : Prop where
  size : counts.size = limit + 1
  symbols : before 1 (counts[·]!) (limit + 1) = symbols
  codes : before 2 (counts[·]!) (limit + 1) = 2 * codes

/-- What changing how many codes there are of one length does. -/
theorem Codes.modify {counts : Array Nat} {limit symbols codes symbols' codes' place : Nat} (known : Codes counts limit symbols codes)
    (some : 0 < place) (inside : place ≤ limit) (change : Nat → Nat)
    (ofSymbols : symbols' + counts[place]! = symbols + change counts[place]!)
    (ofCodes : codes' + counts[place]! * 2 ^ (limit - place) = codes + change counts[place]! * 2 ^ (limit - place)) :
    Codes (counts.modify place change) limit symbols' codes' := by
  have size := known.size
  have changed (other : Nat) : (counts.modify place change)[other]! = if other = place then change counts[place]! else counts[other]! :=
    getElem!_modify (by omega) _ _
  have same (other : Nat) (differs : other ≠ place) : counts[other]! = (counts.modify place change)[other]! := by
    rw [changed, ite_eq_right differs]
  have here : (counts.modify place change)[place]! = change counts[place]! := by rw [changed, ite_eq_left rfl]
  have one := before_change 1 (counts := (counts[·]!)) (counts' := ((counts.modify place change)[·]!)) some same (length := limit + 1) (by omega)
  have two := before_change 2 (counts := (counts[·]!)) (counts' := ((counts.modify place change)[·]!)) some same (length := limit + 1) (by omega)
  rw [here] at one two
  refine ⟨by simp [size], ?_, ?_⟩
  · have := known.symbols
    simp only [Nat.one_pow, Nat.mul_one] at one
    omega
  · have := known.codes
    rw [Nat.succ_sub inside, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at two
    omega

/-- Codes that there are. -/
theorem Codes.some {counts : Array Nat} {limit symbols codes place : Nat} (known : Codes counts limit symbols codes) (some : 0 < place)
    (inside : place ≤ limit) : counts[place]! ≤ symbols ∧ counts[place]! * 2 ^ (limit - place) ≤ codes := by
  have one := le_before 1 (counts[·]!) some (show place < limit + 1 by omega)
  have two := le_before 2 (counts[·]!) some (show place < limit + 1 by omega)
  rw [known.symbols, Nat.one_pow, Nat.mul_one] at one
  rw [known.codes, Nat.succ_sub inside, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul] at two
  omega

theorem splitCode_spec {counts : Array Nat} {limit symbols codes : Nat} (known : Codes counts limit symbols codes) {length : Nat}
    (less : length < limit) (some : ∃ place, 0 < place ∧ place ≤ length ∧ counts[place]! ≠ 0) :
    Codes (splitCode counts length) limit (symbols + 1) codes ∧ counts[limit]! ≤ (splitCode counts length)[limit]! := by
  have size := known.size
  induction length with
  | zero =>
    obtain ⟨place, some, none, -⟩ := some
    omega
  | succ length ih =>
    rw [splitCode]
    split
    · next here =>
      clear some ih
      have some : 0 < length + 1 := Nat.succ_pos length
      obtain ⟨symbols', codes'⟩ := known.some some (Nat.le_of_lt less)
      have double : 2 ^ (limit - (length + 1)) = 2 * 2 ^ (limit - (length + 2)) := by
        rw [show limit - (length + 1) = limit - (length + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      obtain ⟨count, same⟩ : ∃ count, counts[length + 1]! = count + 1 := ⟨counts[length + 1]! - 1, by omega⟩
      rw [same, Nat.add_mul] at codes'
      have once := known.modify (symbols' := symbols - 1) (codes' := codes - 2 ^ (limit - (length + 1))) some (Nat.le_of_lt less) (· - 1)
        (by omega) (by rw [same, Nat.add_sub_cancel, Nat.add_mul]; omega)
      refine ⟨once.modify (place := length + 2) (by omega) less (· + 2) (by omega) (by rw [Nat.add_mul]; omega), ?_⟩
      rw [getElem!_modify (by simp; omega)]
      split
      · next last =>
        subst last
        rw [getElem!_modify (by omega), ite_eq_right (by omega)]
        omega
      · rw [getElem!_modify (by omega), ite_eq_right (by omega)]
        exact Nat.le_refl _
    · next none =>
      obtain ⟨place, some, small, used⟩ := some
      refine ih (by omega) ⟨place, some, ?_, used⟩
      refine Nat.le_of_lt_succ (Nat.lt_of_le_of_ne small fun same => ?_)
      subst same
      exact used (Nat.eq_zero_of_not_pos none)

theorem fitCounts_spec {counts : Array Nat} {limit symbols excess : Nat} (known : Codes counts limit symbols (2 ^ limit + excess))
    (some : 0 < limit) (few : symbols ≤ 2 ^ limit) (enough : excess ≤ counts[limit]!) :
    Codes (fitCounts counts limit excess) limit symbols (2 ^ limit) := by
  induction excess generalizing counts with
  | zero => exact known
  | succ excess ih =>
    have size := known.size
    have here := (known.some some (Nat.le_refl _)).1
    have once := known.modify (symbols' := symbols - 1) (codes' := 2 ^ limit + excess) some (Nat.le_refl _) (· - 1) (by omega)
      (by rw [Nat.sub_self, Nat.pow_zero]; omega)
    have shorter : ∃ place, 0 < place ∧ place ≤ limit - 1 ∧ (counts.modify limit (· - 1))[place]! ≠ 0 := by
      apply Classical.byContradiction
      intro none
      have none : ∀ place, 0 < place → place < limit → (counts.modify limit (· - 1))[place]! = 0 := fun place some less =>
        Classical.byContradiction fun used => none ⟨place, some, by omega, used⟩
      have one := once.symbols
      have two := once.codes
      rw [before_succ 1 _ some, before_none 1 none] at one
      rw [before_succ 2 _ some, before_none 2 none] at two
      omega
    obtain ⟨known, more⟩ := splitCode_spec once (show limit - 1 < limit by omega) shorter
    rw [show symbols - 1 + 1 = symbols by omega] at known
    refine ih known (Nat.le_trans ?_ more)
    rw [getElem!_modify (by omega), ite_eq_left rfl]
    omega

/-! ## Huffman's algorithm -/

namespace Huffman

def leaves : Huffman → Nat
  | .leaf => 1
  | .join one other => one.leaves + other.leaves

theorem leaves_pos (tree : Huffman) : 0 < tree.leaves := by
  induction tree with
  | leaf => exact Nat.one_pos
  | join one other ih _ => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-- How many leaves the trees from `next` on have. -/
def leavesFrom (joined : Array (Nat × Huffman)) (next : Nat) : Nat :=
  ((joined.toList.drop next).map (·.2.leaves)).sum

theorem take_spec {weights : Array Nat} {joined : Array (Nat × Huffman)} {leaf next : Nat} (inside : leaf ≤ weights.size)
    (inside' : next ≤ joined.size) (some : 0 < (weights.size - leaf) + (joined.size - next)) :
    let taken := take weights joined leaf next
    (taken.2.1 ≤ weights.size ∧ taken.2.2 ≤ joined.size) ∧
      (weights.size - taken.2.1) + (joined.size - taken.2.2) + 1 = (weights.size - leaf) + (joined.size - next) ∧
      taken.1.2.leaves + ((weights.size - taken.2.1) + leavesFrom joined taken.2.2) = (weights.size - leaf) + leavesFrom joined next := by
  intro taken
  simp only [taken, take]
  split
  · next here =>
    have less : leaf < weights.size := by simp at here; exact here.1
    refine ⟨⟨less, inside'⟩, ?_, ?_⟩ <;> dsimp only [leaves] <;> omega
  · next here =>
    have less : next < joined.size := by
      apply Classical.byContradiction
      intro last
      simp [show joined.size ≤ next by omega] at here
      omega
    have : leavesFrom joined next = joined[next]!.2.leaves + leavesFrom joined (next + 1) := by
      rw [leavesFrom, List.drop_eq_getElem_cons (by simpa using less), List.map_cons, List.sum_cons, getElem!_pos joined next less]
      rfl
    refine ⟨⟨inside, less⟩, ?_, ?_⟩ <;> dsimp only <;> omega

theorem leavesFrom_push {joined : Array (Nat × Huffman)} {next : Nat} (inside : next ≤ joined.size) (tree : Nat × Huffman) :
    leavesFrom (joined.push tree) next = leavesFrom joined next + tree.2.leaves := by
  simp [leavesFrom, List.drop_append_of_le_length (show next ≤ joined.toList.length by simpa using inside)]

theorem build_succ (weights : Array Nat) (joined : Array (Nat × Huffman)) (leaf next count : Nat) :
    build weights joined leaf next (count + 1) =
      let one := take weights joined leaf next
      let other := take weights joined one.2.1 one.2.2
      build weights (joined.push (one.1.1 + other.1.1, .join one.1.2 other.1.2)) other.2.1 other.2.2 count := rfl

theorem leaves_build {weights : Array Nat} {joined : Array (Nat × Huffman)} {leaf next count : Nat} (inside : leaf ≤ weights.size)
    (inside' : next ≤ joined.size) (all : (weights.size - leaf) + (joined.size - next) = count + 1) :
    (build weights joined leaf next count).leaves = (weights.size - leaf) + leavesFrom joined next := by
  induction count generalizing joined leaf next with
  | zero =>
    obtain ⟨⟨done, done'⟩, none, same⟩ := take_spec inside inside' (by omega)
    have : leavesFrom joined (take weights joined leaf next).2.2 = 0 := by
      rw [leavesFrom, List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    rw [build]
    omega
  | succ count ih =>
    obtain ⟨⟨done, done'⟩, less, same⟩ := take_spec inside inside' (by omega)
    obtain ⟨⟨twice, twice'⟩, less', same'⟩ := take_spec done done' (by omega)
    rw [build_succ]
    dsimp only
    rw [ih twice (by simp; omega) (by simp; omega), leavesFrom_push twice']
    simp only [leaves]
    omega

/-- The leaves of a tree at some depth. Those that are deeper than `limit` count there, and then the codes are too many by `excess`. -/
theorem countLeaves_spec (tree : Huffman) {counts : Array Nat} {limit symbols codes depth : Nat} (known : Codes counts limit symbols codes)
    (some : 0 < limit) (inside : 0 < depth) :
    ∃ excess, Codes (tree.countLeaves counts depth) limit (symbols + tree.leaves) (codes + 2 ^ (limit - depth) + excess) ∧
      counts[limit]! + excess + (if limit ≤ depth then 1 else 0) ≤ (tree.countLeaves counts depth)[limit]! := by
  induction tree generalizing counts symbols codes depth with
  | leaf =>
    have size := known.size
    rw [countLeaves, size, Nat.add_sub_cancel]
    refine ⟨0, known.modify (by omega) (Nat.min_le_right _ _) (· + 1) (by simp only [leaves]; omega) ?_, ?_⟩
    · rw [show limit - min depth limit = limit - depth by omega, Nat.add_mul]
      omega
    · rw [getElem!_modify (by omega)]
      by_cases deep : limit ≤ depth
      · rw [Nat.min_eq_right deep, ite_eq_left deep, ite_eq_left rfl]
        omega
      · rw [ite_eq_right deep, ite_eq_right (by omega)]
        omega
  | join one other ih ih' =>
    obtain ⟨excess, known, more⟩ := ih known (show 0 < depth + 1 by omega)
    obtain ⟨excess', known, more'⟩ := ih' known (show 0 < depth + 1 by omega)
    rw [countLeaves, leaves, ← Nat.add_assoc]
    by_cases deep : limit ≤ depth
    · rw [show limit - (depth + 1) = 0 by omega, Nat.pow_zero] at known
      rw [ite_eq_left (by omega)] at more more'
      refine ⟨excess + excess' + 1, ?_, ?_⟩
      · rw [show limit - depth = 0 by omega, Nat.pow_zero]
        rwa [show codes + 1 + excess + 1 + excess' = codes + 1 + (excess + excess' + 1) by omega] at known
      · rw [ite_eq_left deep]
        omega
    · refine ⟨excess + excess', ?_, ?_⟩
      · have double : 2 ^ (limit - depth) = 2 * 2 ^ (limit - (depth + 1)) := by
          rw [show limit - depth = limit - (depth + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rwa [show codes + 2 ^ (limit - (depth + 1)) + excess + 2 ^ (limit - (depth + 1)) + excess' =
          codes + 2 ^ (limit - depth) + (excess + excess') by omega] at known
      · rw [ite_eq_right deep]
        omega

end Huffman

theorem countCodes_spec {weights : Array Nat} {limit : Nat} (some : 0 < limit) (several : 2 ≤ weights.size)
    (few : weights.size ≤ 2 ^ limit) : Codes (countCodes weights limit) limit weights.size (2 ^ limit) := by
  have all := Huffman.leaves_build (weights := weights) (joined := #[]) (leaf := 0) (next := 0) (count := weights.size - 1)
    (Nat.zero_le _) (Nat.le_refl _) (by simp; omega)
  rw [show Huffman.leavesFrom #[] 0 = 0 from rfl, Nat.sub_zero, Nat.add_zero] at all
  unfold countCodes
  simp only [Id.run, bind_pure_comp]
  generalize Huffman.build weights #[] 0 0 (weights.size - 1) = tree at all
  cases tree with
  | leaf => simp only [Huffman.leaves] at all; omega
  | join one other =>
    have none : Codes (.replicate (limit + 1) 0) limit 0 0 := by
      have zero (length : Nat) : (Array.replicate (limit + 1) 0)[length]! = 0 := by rw [getElem!_replicate]; split <;> rfl
      exact ⟨by simp, before_none 1 fun _ _ _ => zero _, before_none 2 fun _ _ _ => zero _⟩
    obtain ⟨excess, known, more⟩ := one.countLeaves_spec none some Nat.one_pos
    obtain ⟨excess', known, more'⟩ := other.countLeaves_spec known some Nat.one_pos
    rw [show Huffman.countLeaves _ 0 (.join one other) = other.countLeaves (one.countLeaves (.replicate (limit + 1) 0) 1) 1 from rfl]
    rw [Huffman.leaves] at all
    have double : 2 ^ limit = 2 * 2 ^ (limit - 1) := by
      rw [show limit = limit - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm, Nat.add_sub_cancel]
    rw [show 0 + one.leaves + other.leaves = weights.size by omega,
      show 0 + 2 ^ (limit - 1) + excess + 2 ^ (limit - 1) + excess' = 2 ^ limit + (excess + excess') by omega] at known
    generalize other.countLeaves (one.countLeaves (.replicate (limit + 1) 0) 1) 1 = counts at known more'
    have total := forIn_range (start := 1) (stop := limit + 1) (init := 0)
      (f := fun length total => pure (.yield (total * 2 + counts[length]!)))
      (motive := fun length total => before 2 (counts[·]!) length = 2 * total) rfl fun length total some _ same =>
        ⟨_, rfl, by rw [before_succ 2 _ some, same]; omega⟩
    rw [show max 1 (limit + 1) = limit + 1 by omega, known.codes] at total
    change Codes (fitCounts counts limit (Id.run _ - 2 ^ limit)) limit weights.size (2 ^ limit)
    rw [← Nat.eq_of_mul_eq_mul_left Nat.two_pos total, Nat.add_sub_cancel_left]
    exact fitCounts_spec known some few (by omega)

/-! ## The symbols that occur -/

/-- The symbols of entries that also have a weight. -/
def symbolsOf (entries : Array Nat) : List Nat := entries.toList.map (· % 512)

theorem symbolsOf_push (entries : Array Nat) (entry : Nat) : symbolsOf (entries.push entry) = symbolsOf entries ++ [entry % 512] := by
  simp [symbolsOf]

theorem nodup_push {symbols : List Nat} {symbol : Nat} (nodup : symbols.Nodup) (new : symbol ∉ symbols) : (symbols ++ [symbol]).Nodup := by
  rw [List.nodup_append]
  exact ⟨nodup, by simp, fun one inside other same => by
    rw [List.mem_singleton] at same
    rintro rfl
    exact new (same ▸ inside)⟩

private theorem two_le_length {symbols : List Nat} (zero : 0 ∈ symbols) (one : 1 ∈ symbols) : 2 ≤ symbols.length := by
  match symbols with
  | [] => contradiction
  | [symbol] => simp only [List.mem_singleton] at zero one; omega
  | _ :: _ :: _ => simp

/-- `symbols` are those that occur, and at least two. -/
structure Used (frequencies : Array Nat) (symbols : List Nat) : Prop where
  nodup : symbols.Nodup
  inside : ∀ symbol ∈ symbols, symbol < frequencies.size
  all : ∀ symbol : Nat, frequencies[symbol]! ≠ 0 → symbol ∈ symbols
  several : 2 ≤ symbols.length
  few : symbols.length ≤ frequencies.size

theorem usedSymbols_spec {frequencies : Array Nat} (several : 2 ≤ frequencies.size) (few : frequencies.size ≤ 512) :
    Used frequencies (symbolsOf (usedSymbols frequencies)) := by
  unfold usedSymbols
  simp only [Id.run]
  have first := forIn'_range (stop := frequencies.size) (init := (#[] : Array Nat))
    (f := fun symbol _ used => if frequencies[symbol] > 0 then pure (.yield (used.push (frequencies[symbol] * 512 + symbol))) else pure (.yield used))
    (motive := fun i used => (symbolsOf used).Nodup ∧ (∀ symbol ∈ symbolsOf used, symbol < i ∧ frequencies[symbol]! ≠ 0) ∧
      (∀ symbol, symbol < i → frequencies[symbol]! ≠ 0 → symbol ∈ symbolsOf used) ∧ (symbolsOf used).length ≤ i) ?_ ?_
  · generalize (forIn' [:frequencies.size] (#[] : Array Nat) _ : Id (Array Nat)) = used at first
    change Array Nat at used
    obtain ⟨nodup, within, all, size⟩ := first
    have last := forIn_range (start := 0) (stop := 2) (init := used)
      (f := fun symbol used => if (decide (used.size < 2) && frequencies[symbol]! == 0) = true
        then pure (.yield (used.push (512 + symbol))) else pure (.yield used))
      (motive := fun i used => (symbolsOf used).Nodup ∧
        (∀ symbol ∈ symbolsOf used, symbol < frequencies.size ∧ (frequencies[symbol]! ≠ 0 ∨ symbol < i)) ∧
        (∀ symbol, frequencies[symbol]! ≠ 0 → symbol ∈ symbolsOf used) ∧ (symbolsOf used).length ≤ frequencies.size ∧
        ∀ symbol, symbol < i → symbol ∈ symbolsOf used ∨ 2 ≤ (symbolsOf used).length) ?_ ?_
    · obtain ⟨nodup, within, all, size, both⟩ := last
      refine ⟨nodup, fun symbol here => (within symbol here).1, all, ?_, size⟩
      rcases both 0 (by decide) with zero | enough
      · rcases both 1 (by decide) with one | enough
        · exact two_le_length zero one
        · exact enough
      · exact enough
    · refine ⟨nodup, fun symbol here => ⟨(within symbol here).1, .inl (within symbol here).2⟩, fun symbol some => all symbol ?_ some, size,
        fun _ less => absurd less (Nat.not_lt_zero _)⟩
      apply Nat.lt_of_not_le
      intro outside
      rw [getElem!_neg frequencies symbol (by omega)] at some
      exact some rfl
    · rintro i used - less ⟨nodup, within, all, size, both⟩
      have length : (symbolsOf used).length = used.size := by simp [symbolsOf]
      by_cases missing : used.size < 2 ∧ frequencies[i]! = 0
      · refine ⟨_, ite_eq_left (by simpa using missing), ?_⟩
        rw [symbolsOf_push, show (512 + i) % 512 = i by omega]
        refine ⟨nodup_push nodup fun here => ?_, ?_, fun symbol some => List.mem_append_left _ (all symbol some), ?_, ?_⟩
        · have := (within i here).2
          omega
        · intro symbol here
          rw [List.mem_append, List.mem_singleton] at here
          rcases here with here | rfl
          · have := within symbol here
            exact ⟨this.1, by omega⟩
          · exact ⟨by omega, .inr (Nat.lt_succ_self _)⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · intro symbol less
          rw [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton]
          by_cases same : symbol = i
          · exact .inl (.inr same)
          · rcases both symbol (by omega) with here | enough
            · exact .inl (.inl here)
            · exact .inr (by omega)
      · refine ⟨_, ite_eq_right (by simpa using missing), nodup, fun symbol here => ?_, all, size, fun symbol less => ?_⟩
        · have := within symbol here
          exact ⟨this.1, by omega⟩
        · by_cases same : symbol = i
          · subst same
            by_cases enough : 2 ≤ used.size
            · exact .inr (by omega)
            · exact .inl (all symbol fun none => missing ⟨by omega, none⟩)
          · exact both symbol (by omega)
  · refine ⟨List.nodup_nil, fun _ none => absurd none List.not_mem_nil, fun _ less => absurd less (Nat.not_lt_zero _), Nat.le_refl _⟩
  · rintro i inside used ⟨nodup, within, all, size⟩
    have inside : i < frequencies.size := inside.2.1
    have value := getElem!_pos frequencies i inside
    by_cases occurs : frequencies[i] > 0
    · refine ⟨_, ite_eq_left occurs, ?_⟩
      rw [symbolsOf_push, show (frequencies[i] * 512 + i) % 512 = i by omega]
      refine ⟨nodup_push nodup fun here => absurd (within i here).1 (Nat.lt_irrefl _), ?_, ?_, ?_⟩
      · intro symbol here
        rw [List.mem_append, List.mem_singleton] at here
        rcases here with here | rfl
        · exact ⟨Nat.lt_succ_of_lt (within symbol here).1, (within symbol here).2⟩
        · exact ⟨Nat.lt_succ_self _, by omega⟩
      · intro symbol less some
        rw [List.mem_append, List.mem_singleton]
        by_cases same : symbol = i
        · exact .inr same
        · exact .inl (all symbol (by omega) some)
      · simp only [List.length_append, List.length_singleton]
        omega
    · refine ⟨_, ite_eq_right occurs, nodup, fun symbol here => ⟨Nat.lt_succ_of_lt (within symbol here).1, (within symbol here).2⟩, ?_, by omega⟩
      intro symbol less some
      refine all symbol (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ less) fun same => ?_) some
      subst same
      omega

/-! ## The length of each code -/

theorem among_set! {lengths : Array UInt8} {symbol : Nat} (inside : symbol < lengths.size) (none : lengths[symbol]!.toNat = 0)
    {length : Nat} (some : 0 < length) (given : UInt8) (stop : Nat) :
    among (lengths.set! symbol given) length stop = among lengths length stop + if symbol < stop ∧ given.toNat = length then 1 else 0 := by
  induction stop with
  | zero => simp [among]
  | succ stop ih =>
    rw [among, among, ih, getElem!_set! inside]
    by_cases same : stop = symbol
    · subst same
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, false_and, true_and, ↓reduceIte, Nat.add_zero, none, Nat.ne_of_lt some]
    · simp only [same, ↓reduceIte, show symbol < stop + 1 ↔ symbol < stop by omega]
      omega

/-- The first `next` of the symbols have a length already, and so many symbols have each. -/
structure Given (symbols : List Nat) (size next : Nat) (counts : Nat → Nat) (lengths : Array UInt8) : Prop where
  all : lengths.size = size
  given : ∀ place, (inside : place < symbols.length) → (lengths[symbols[place]]!.toNat = 0 ↔ next ≤ place)
  counted : ∀ length, 0 < length → among lengths length size = counts length

theorem Given.set! {symbols : List Nat} {size next length : Nat} {counts : Nat → Nat} {lengths : Array UInt8}
    (known : Given symbols size next counts lengths) (nodup : symbols.Nodup) (inside : ∀ symbol ∈ symbols, symbol < size)
    (less : next < symbols.length) (some : 0 < length) (small : length < 256) :
    Given symbols size (next + 1) (fun other => counts other + if other = length then 1 else 0)
      (lengths.set! symbols[next] length.toUInt8) := by
  have within : symbols[next] < lengths.size := by rw [known.all]; exact inside _ (List.getElem_mem less)
  have value : length.toUInt8.toNat = length := by simp; omega
  refine ⟨by simp [known.all], fun place here => ?_, fun other some' => ?_⟩
  · rw [getElem!_set! within]
    split
    · next same =>
      have := nodup.getElem_inj.1 same
      omega
    · next differs =>
      have : place ≠ next := fun same => differs (nodup.getElem_inj.2 same)
      rw [known.given place here]
      omega
  · rw [among_set! within ((known.given next less).2 (Nat.le_refl _)) some', known.counted other some', value]
    simp only [inside _ (List.getElem_mem less), true_and, eq_comm]

theorem among_replicate (count stop : Nat) {length : Nat} (some : 0 < length) : among (.replicate count 0) length stop = 0 := by
  induction stop with
  | zero => rfl
  | succ stop ih =>
    rw [among, ih, getElem!_replicate, ite_eq_right]
    split <;> exact Nat.ne_of_lt some

theorem Given.congr {symbols : List Nat} {size next : Nat} {counts counts' : Nat → Nat} {lengths : Array UInt8}
    (known : Given symbols size next counts lengths) (same : ∀ length, counts length = counts' length) :
    Given symbols size next counts' lengths :=
  ⟨known.all, known.given, fun length some => (known.counted length some).trans (same length)⟩

/-- What the lengths have to be. -/
structure Suit (frequencies : Array Nat) (limit : Nat) (lengths : Array UInt8) : Prop where
  size : lengths.size = frequencies.size
  short : ∀ symbol : Nat, lengths[symbol]!.toNat ≤ limit
  beside : ∀ length, 0 < length → before 2 (among lengths · lengths.size) length + among lengths length lengths.size ≤ 2 ^ length
  used : ∀ symbol : Nat, frequencies[symbol]! ≠ 0 → lengths[symbol]!.toNat ≠ 0

theorem suit_lengthsFor {frequencies : Array Nat} {limit : Nat} (several : 2 ≤ frequencies.size) (few : frequencies.size ≤ 512)
    (some : 0 < limit) (small : limit < 256) (enough : frequencies.size ≤ 2 ^ limit) :
    Suit frequencies limit (lengthsFor frequencies limit) := by
  obtain ⟨nodup, inside, all, several', few'⟩ := usedSymbols_spec several few
  unfold lengthsFor
  simp only [Id.run]
  generalize same : (usedSymbols frequencies).mergeSort = sorted
  have perm : (symbolsOf sorted).Perm (symbolsOf (usedSymbols frequencies)) := by
    rw [← same]
    exact (Array.perm_iff_toList_perm.1 Array.mergeSort_perm).map _
  replace nodup := perm.nodup_iff.2 nodup
  replace inside : ∀ symbol ∈ symbolsOf sorted, symbol < frequencies.size := fun symbol here => inside symbol (perm.mem_iff.1 here)
  replace all : ∀ symbol : Nat, frequencies[symbol]! ≠ 0 → symbol ∈ symbolsOf sorted := fun symbol some => perm.mem_iff.2 (all symbol some)
  rw [← perm.length_eq] at several' few'
  clear perm same
  have length : (symbolsOf sorted).length = sorted.size := by simp [symbolsOf]
  have codes := countCodes_spec (weights := sorted.map (· / 512)) some (by simp; omega) (by simp; omega)
  generalize countCodes (sorted.map (· / 512)) limit = counts at codes
  rw [Array.size_map, ← length] at codes
  have here {next : Nat} (less : next < (symbolsOf sorted).length) : sorted[next]! % 512 = (symbolsOf sorted)[next] := by
    rw [getElem!_pos sorted next (by omega)]
    simp [symbolsOf]
  generalize symbolsOf sorted = symbols at *
  have shorter {length : Nat} (less : length < limit + 1) (some : 0 < length) :
      before 1 (counts[·]!) length + counts[length]! ≤ symbols.length := by
    rw [← codes.symbols]
    exact le_before_one _ some less
  change Suit frequencies limit (forIn [:limit] (Array.replicate frequencies.size 0, 0) _ : Id (Array UInt8 × Nat)).run.1
  have last := forIn_range (start := 0) (stop := limit) (init := (Array.replicate frequencies.size (0 : UInt8), 0))
    (f := fun step state => do
      let state ← forIn [:counts[limit - step]!] state fun _ state =>
        pure (.yield (state.1.set! (sorted[state.2]! % 512) (limit - step).toUInt8, state.2 + 1))
      pure (.yield state))
    (motive := fun step state => state.2 = symbols.length - before 1 (counts[·]!) (limit - step + 1) ∧
      Given symbols frequencies.size state.2 (fun other => if limit - step < other then counts[other]! else 0) state.1) ?_ ?_
  · rw [show max 0 limit = limit by omega] at last
    revert last
    generalize (forIn [:limit] (Array.replicate frequencies.size (0 : UInt8), 0) _ : Id (Array UInt8 × Nat)).run = state
    obtain ⟨lengths, next⟩ := state
    rintro ⟨done, known⟩
    rw [Nat.sub_self, show before 1 (counts[·]!) (0 + 1) = 0 from rfl] at done
    dsimp only at done known ⊢
    have counted {length : Nat} (some : 0 < length) : among lengths length lengths.size = counts[length]! := by
      rw [known.all, known.counted length some, ite_eq_left (by omega)]
    have outside {length : Nat} (long : limit < length) : counts[length]! = 0 :=
      getElem!_neg counts length (by rw [codes.size]; omega)
    refine ⟨known.all, fun symbol => ?_, fun length some' => ?_, fun symbol occurs => ?_⟩
    · apply Classical.byContradiction
      intro long
      have within : symbol < lengths.size := by
        apply Nat.lt_of_not_le
        intro past
        rw [getElem!_neg lengths symbol (by omega)] at long
        exact long (Nat.zero_le _)
      have := among_lt lengths within
      rw [counted (by omega), outside (by omega)] at this
      omega
    · rw [before_congr 2 (fun shorter some _ => counted some), counted some']
      by_cases long : limit < length
      · obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_lt long
        rw [outside long, Nat.add_zero]
        clear some' long
        induction more with
        | zero => rw [Nat.add_zero, codes.codes, Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _
        | succ more ih =>
          rw [before_succ 2 _ (by omega), outside (by omega), Nat.pow_succ]
          exact Nat.mul_le_mul_right 2 ih
      · have := le_before 2 (counts[·]!) some' (show length < limit + 1 by omega)
        have split : 2 * 2 ^ limit = 2 ^ length * 2 ^ (limit + 1 - length) := by
          rw [← Nat.pow_add, ← Nat.pow_succ']
          congr 1
          omega
        rw [codes.codes, split] at this
        exact Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos _)
    · obtain ⟨place, less, same⟩ := List.getElem_of_mem (all symbol occurs)
      rw [← same]
      intro none
      have := (known.given place less).1 none
      omega
  · refine ⟨by rw [Nat.sub_zero, codes.symbols, Nat.sub_self], by simp, fun place less => ?_, fun length some' => ?_⟩
    · simp [inside _ (List.getElem_mem less)]
    · rw [among_replicate _ _ some']
      split
      · exact (getElem!_neg counts length (by rw [codes.size]; omega)).symm
      · rfl
  · rintro step ⟨lengths, next⟩ - less ⟨done, known⟩
    dsimp only at done known
    have most := shorter (length := limit - step) (by omega) (by omega)
    rw [before_one_succ _ (by omega)] at done
    have inner := forIn_range (start := 0) (stop := counts[limit - step]!) (init := (lengths, next))
      (f := fun _ state => pure (.yield (state.1.set! (sorted[state.2]! % 512) (limit - step).toUInt8, state.2 + 1)))
      (motive := fun j state => state.2 = next + j ∧ Given symbols frequencies.size state.2
        (fun other => (if limit - step < other then counts[other]! else 0) + if other = limit - step then j else 0) state.1) ?_ ?_
    · refine ⟨_, rfl, ?_⟩
      revert inner
      rw [show max 0 counts[limit - step]! = counts[limit - step]! by omega, show limit - (step + 1) + 1 = limit - step by omega]
      generalize (forIn [:counts[limit - step]!] (lengths, next) _ : Id (Array UInt8 × Nat)) = state
      intro ⟨done', known'⟩
      refine ⟨done'.trans (by omega), known'.congr fun other => ?_⟩
      by_cases same : other = limit - step
      · subst same
        simp only [Nat.lt_irrefl, ↓reduceIte, show limit - (step + 1) < limit - step by omega, Nat.zero_add]
      · simp only [same, ↓reduceIte, Nat.add_zero, show limit - (step + 1) < other ↔ limit - step < other by omega]
    · exact ⟨rfl, known.congr fun other => by split <;> simp⟩
    · rintro j ⟨lengths, next⟩ - less' ⟨rfl, known⟩
      refine ⟨_, rfl, rfl, ?_⟩
      dsimp only at known ⊢
      rw [here (by omega)]
      refine (known.set! nodup inside (by omega) (by omega) (by omega)).congr fun other => ?_
      by_cases same : other = limit - step <;> simp only [same, ↓reduceIte] <;> omega

end Pdf.Flate
