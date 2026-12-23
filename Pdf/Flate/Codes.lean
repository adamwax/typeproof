import Pdf.Flate.Bits
import Pdf.Flate.Loops

/-!
Canonical Huffman codes. Whatever symbol a code from `codesFor` stands for, `Decoder` finds it again, if all codes of these lengths
fit beside each other.
-/

namespace Pdf.Flate

/-! ## The order of bits -/

theorem testBit_reversed (bits count i : Nat) :
    (reversed bits count).testBit i = (decide (i < count) && bits.testBit (count - 1 - i)) := by
  induction count generalizing bits with
  | zero => simp [reversed]
  | succ count ih =>
    rw [reversed, Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases low : i < count
    · have : ¬ count ≤ i := by omega
      simp [low, this, show i < count + 1 by omega]
      congr 1
      omega
    · by_cases same : i = count
      · subst same
        simp
      · have : (1 : Nat).testBit (i - count) = false :=
          Bool.eq_false_iff.2 fun one => by have := Nat.testBit_one_eq_true_iff_self_eq_zero.1 one; omega
        simp [low, show ¬ i < count + 1 by omega, this]

theorem reversed_lt (bits count : Nat) : reversed bits count < 2 ^ count := by
  apply Nat.lt_pow_two_of_testBit
  intro i high
  simp [testBit_reversed, show ¬ i < count by omega]

/-! ## Finding a symbol -/

/-- How many codes of `length` bits the shorter ones stand for, if each of them stands for `base` codes that are one bit longer. `counts`
tells how many codes there are of each length. With 2 this is the first code of `length` bits, and with 1 it is how many symbols have
shorter codes. -/
def before (base : Nat) (counts : Nat → Nat) : (length : Nat) → Nat
  | 0 | 1 => 0
  | length + 2 => (before base counts (length + 1) + counts (length + 1)) * base

theorem before_succ (base : Nat) (counts : Nat → Nat) {length : Nat} (some : 0 < length) :
    before base counts (length + 1) = (before base counts length + counts length) * base := by
  cases length with
  | zero => contradiction
  | succ length => rfl

theorem before_one_succ (counts : Nat → Nat) {length : Nat} (some : 0 < length) :
    before 1 counts (length + 1) = before 1 counts length + counts length := by
  rw [before_succ 1 counts some, Nat.mul_one]

theorem le_before (base : Nat) (counts : Nat → Nat) {one other : Nat} (some : 0 < one) (less : one < other) :
    (before base counts one + counts one) * base ^ (other - one) ≤ before base counts other := by
  induction other with
  | zero => contradiction
  | succ other ih =>
    rw [before_succ base counts (by omega)]
    by_cases same : one = other
    · subst same
      rw [Nat.add_sub_cancel_left, Nat.pow_one]
      exact Nat.le_refl _
    · rw [Nat.succ_sub (by omega), Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _))

theorem le_before_one (counts : Nat → Nat) {one other : Nat} (some : 0 < one) (less : one < other) :
    before 1 counts one + counts one ≤ before 1 counts other := by
  simpa using le_before 1 counts some less

theorem before_congr (base : Nat) {counts counts' : Nat → Nat} {length : Nat}
    (same : ∀ shorter, 0 < shorter → shorter < length → counts shorter = counts' shorter) :
    before base counts length = before base counts' length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    cases length with
    | zero => rfl
    | succ length =>
      rw [before_succ base counts (Nat.succ_pos length), before_succ base counts' (Nat.succ_pos length),
        ih fun shorter some less => same shorter some (by omega), same (length + 1) (by omega) (by omega)]

namespace Code

/-- How many symbols have codes of so many bits. -/
abbrev count (code : Code) (length : Nat) : Nat := code.counts[length]!.toNat

/-- Reading one more bit of a code. -/
private theorem next_bit {value left : Nat} {bits : UInt32} (same : bits.toNat.testBit 0 = value.testBit left) :
    value / 2 ^ (left + 1) * 2 + (bits &&& 1).toNat = value / 2 ^ left := by
  have : (bits &&& 1).toNat = value / 2 ^ left % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at same
    rw [UInt32.toNat_and, UInt32.toNat_one, Nat.and_one_is_mod]
    simp only [Nat.pow_zero, Nat.div_one, decide_eq_decide] at same
    omega
  rw [this, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

private theorem find_go (code : Code) {place left value : Nat} {bits : UInt32} (some : 0 < place)
    (small : place + left ≤ maxCodeLength) (low : before 2 code.count (place + left) ≤ value)
    (high : value < before 2 code.count (place + left) + code.count (place + left))
    (same : ∀ i, i ≤ left → bits.toNat.testBit i = value.testBit (left - i)) :
    find.go code place (value / 2 ^ (left + 1) * 2) (before 2 code.count place) (before 1 code.count place) bits =
      code.symbols[before 1 code.count (place + left) + (value - before 2 code.count (place + left))]! <<< 4 ||| (place + left).toUInt16 := by
  induction left generalizing place bits with
  | zero =>
    have all := next_bit (left := 0) (same 0 (Nat.le_refl _))
    rw [find.go]
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at *
    simp only [small, all, high, ↓reduceIte]
  | succ left ih =>
    have past : ¬ value / 2 ^ (left + 1) < before 2 code.count place + code.count place := by
      have := le_before 2 code.count some (other := place + (left + 1)) (by omega)
      rw [Nat.add_sub_cancel_left] at this
      rw [Nat.not_lt, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
      omega
    have all := next_bit (left := left + 1) (same 0 (Nat.zero_le _))
    rw [find.go]
    simp only [show place ≤ maxCodeLength by omega, all, past, ↓reduceIte]
    rw [← before_succ 2 code.count some, ← before_one_succ code.count some, show place + (left + 1) = place + 1 + left by omega]
    rw [show place + (left + 1) = place + 1 + left by omega] at small low high
    refine ih (by omega) small low high fun i less => ?_
    rw [UInt32.toNat_shiftRight, Nat.testBit_shiftRight, UInt32.toNat_one, Nat.add_comm, same _ (by omega)]
    congr 1
    omega

/-- Whatever comes after a code, it is found. -/
theorem find_eq (code : Code) {length value : Nat} {bits : UInt32} (some : 0 < length) (small : length ≤ maxCodeLength)
    (low : before 2 code.count length ≤ value) (high : value < before 2 code.count length + code.count length)
    (fits : value < 2 ^ length) (same : bits.toNat % 2 ^ length = reversed value length) :
    code.find bits = code.symbols[before 1 code.count length + (value - before 2 code.count length)]! <<< 4 ||| length.toUInt16 := by
  obtain ⟨left, rfl⟩ := Nat.exists_eq_add_of_le some
  have := code.find_go (bits := bits) Nat.one_pos small low high fun i less => by
    have : (bits.toNat % 2 ^ (1 + left)).testBit i = bits.toNat.testBit i := by
      simp [Nat.testBit_mod_two_pow, show i < 1 + left by omega]
    rw [← this, same, testBit_reversed]
    simp [show i < 1 + left by omega]
  rw [show left + 1 = 1 + left by omega, Nat.div_eq_of_lt fits] at this
  exact this

end Code

/-- What the table of a decoder has to be. -/
private def IsTable (code : Code) (table : Array UInt16) : Prop :=
  table.size = 2 ^ tableBits ∧
    ∀ bits : UInt32, table[bits.toNat % 2 ^ tableBits]! = 0 ∨ table[bits.toNat % 2 ^ tableBits]! = code.find bits

private theorem IsTable.set {code : Code} {table : Array UInt16} (isTable : IsTable code table) {place : Nat} {entry : UInt16}
    (right : ∀ bits : UInt32, bits.toNat % 2 ^ tableBits = place → entry = code.find bits) :
    IsTable code (table.set! place entry) := by
  refine ⟨by simp [isTable.1], fun bits => ?_⟩
  have inside : bits.toNat % 2 ^ tableBits < table.size := by
    rw [isTable.1]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases same : bits.toNat % 2 ^ tableBits = place
  · right
    rw [← right bits same, ← same]
    simp [inside]
  · have := isTable.2 bits
    simpa [inside, Ne.symm same, Array.getElem?_setIfInBounds] using this

theorem Decoder.find_ofLengths (lengths : Array UInt8) (bits : UInt32) :
    (Decoder.ofLengths lengths).find bits = (Code.ofLengths lengths).find bits := by
  have right : IsTable (Code.ofLengths lengths) (Decoder.ofLengths lengths).table := by
    unfold Decoder.ofLengths
    generalize Code.ofLengths lengths = code
    refine (forIn_range (stop := tableBits + 1) (motive := fun length (state : Array UInt16 × Nat × Nat) =>
      IsTable code state.1 ∧ state.2.1 = before 2 code.count length ∧ state.2.2 = before 1 code.count length) ?_ ?_).1
    · refine ⟨⟨by simp, fun bits => .inl ?_⟩, rfl, rfl⟩
      simp [Nat.mod_lt _ (Nat.two_pow_pos tableBits)]
    · rintro length ⟨table, first, index⟩ some small ⟨isTable, rfl, rfl⟩
      refine ⟨_, rfl, ?_, (before_succ 2 code.count some).symm, (before_one_succ code.count some).symm⟩
      refine forIn_range (motive := fun _ table => IsTable code table) isTable ?_
      intro value table low high isTable
      dsimp only at low high
      have high : value < min (before 2 code.count length + code.count length) (2 ^ length) := high
      refine ⟨_, rfl, forIn_range (motive := fun _ table => IsTable code table) isTable ?_⟩
      intro rest table _ _ isTable
      refine ⟨_, rfl, isTable.set fun bits same => (code.find_eq some ?_ low ?_ ?_ ?_).symm⟩
      · have : tableBits < maxCodeLength := by decide
        omega
      · omega
      · omega
      · have divides : 2 ^ length ∣ 2 ^ tableBits := Nat.pow_dvd_pow 2 (by omega)
        rw [← Nat.mod_mod_of_dvd _ divides, same, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (reversed_lt value length)]
  have place : (bits &&& 1023).toNat = bits.toNat % 2 ^ tableBits := by
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod bits.toNat 10
  have code : (Decoder.ofLengths lengths).code = Code.ofLengths lengths := rfl
  rw [Decoder.find, place, code]
  rcases right.2 bits with none | some
  · simp [none]
  · simp only [some]
    split <;> rfl

/-! ## The codes of a list of lengths -/

/-- How many of the first `stop` symbols have codes of so many bits. -/
def among (lengths : Array UInt8) (length : Nat) : (stop : Nat) → Nat
  | 0 => 0
  | stop + 1 => among lengths length stop + if lengths[stop]!.toNat = length then 1 else 0

theorem among_le (lengths : Array UInt8) (length stop : Nat) : among lengths length stop ≤ stop := by
  induction stop with
  | zero => exact Nat.le_refl _
  | succ stop ih => rw [among]; split <;> omega

theorem among_mono (lengths : Array UInt8) (length : Nat) {one other : Nat} (less : one ≤ other) :
    among lengths length one ≤ among lengths length other := by
  induction less with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [among]; omega

theorem among_lt (lengths : Array UInt8) {symbol stop : Nat} (less : symbol < stop) :
    among lengths lengths[symbol]!.toNat symbol < among lengths lengths[symbol]!.toNat stop := by
  have := among_mono lengths lengths[symbol]!.toNat less
  rw [among] at this
  simp at this
  omega

private theorem ne_zero {length : UInt8} : (length != 0) = true ↔ length.toNat ≠ 0 := by simp [← UInt8.toNat_inj]

/-- How many symbols have codes of each length. -/
private def Counts (lengths : Array UInt8) (stop : Nat) (counts : Array UInt32) : Prop :=
  (counts.size = 16 ∧ counts[0]! = 0) ∧ ∀ length, 0 < length → length ≤ maxCodeLength → counts[length]!.toNat = among lengths length stop

/-- The place for the next symbol of each length. -/
private def Places (lengths : Array UInt8) (counts : Nat → Nat) (stop : Nat) (next : Array Nat) : Prop :=
  next.size = 16 ∧ ∀ length, 0 < length → length ≤ maxCodeLength → next[length]! = before 1 counts length + among lengths length stop

/-- The symbols in the order of their codes. -/
private def Ordered (lengths : Array UInt8) (counts : Nat → Nat) (stop : Nat) (symbols : Array UInt16) : Prop :=
  before 1 counts 16 ≤ symbols.size ∧ ∀ symbol : Nat, symbol < stop → lengths[symbol]!.toNat ≠ 0 →
    symbols[before 1 counts lengths[symbol]!.toNat + among lengths lengths[symbol]!.toNat symbol]! = symbol.toUInt16

private theorem shorter_le_foldl (counts : Array UInt32) {length : Nat} (small : length ≤ counts.size) :
    before 1 (fun length => counts[length]!.toNat) length ≤ counts.foldl (· + ·.toNat) 0 := by
  rw [← Array.foldl_toList, ← List.take_append_drop length counts.toList, List.foldl_append]
  have more (rest : List UInt32) (start : Nat) : start ≤ rest.foldl (· + ·.toNat) start := by
    induction rest generalizing start with
    | nil => exact Nat.le_refl _
    | cons count rest ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _)
  refine Nat.le_trans ?_ (more _ _)
  induction length with
  | zero => exact Nat.zero_le _
  | succ length ih =>
    have ih := ih (by omega)
    rw [List.take_add_one, List.foldl_append]
    cases length with
    | zero => exact Nat.zero_le _
    | succ length =>
      rw [before_one_succ _ (by omega)]
      simp [show length + 1 < counts.size by omega] at ih ⊢
      omega

theorem Code.ofLengths_spec {lengths : Array UInt8} (few : lengths.size < 2 ^ 32)
    (short : ∀ symbol : Nat, lengths[symbol]!.toNat ≤ maxCodeLength) :
    Counts lengths lengths.size (Code.ofLengths lengths).counts ∧
      Ordered lengths (Code.ofLengths lengths).count lengths.size (Code.ofLengths lengths).symbols := by
  unfold Code.ofLengths
  simp only [Id.run, bind_pure_comp]
  have counted := forIn_array (items := lengths) (init := Array.replicate (maxCodeLength + 1) (0 : UInt32))
    (f := fun length counts => if (length != 0) = true then pure (.yield (counts.modify length.toNat (· + 1))) else pure (.yield counts))
    (motive := Counts lengths) ⟨⟨rfl, rfl⟩, fun length _ small => by simp [among, Nat.lt_succ_iff.2 small]⟩ ?_
  · refine ⟨counted, ?_⟩
    generalize (forIn lengths (Array.replicate (maxCodeLength + 1) (0 : UInt32)) _ : Id (Array UInt32)) = counts at counted
    replace counted : Counts lengths lengths.size (show Array UInt32 from counts) := counted
    change Array UInt32 at counts
    let count (length : Nat) : Nat := counts[length]!.toNat
    refine (forIn'_range (stop := lengths.size) (motive := fun i (state : Array Nat × Array UInt16) =>
      Places lengths count i state.1 ∧ Ordered lengths count i state.2) ⟨?_, ?_⟩ ?_).2
    · have := forIn_range (start := 1) (stop := maxCodeLength) (init := #[0, 0])
        (f := fun length next => pure (.yield (next.push (next[length]! + counts[length]!.toNat))))
        (motive := fun i (next : Array Nat) => next.size = i + 1 ∧ ∀ length, length ≤ i → next[length]! = before 1 count length)
        ?_ ?_
      · refine ⟨this.1, fun length _ small => ?_⟩
        rw [among, Nat.add_zero]
        exact this.2 length small
      · refine ⟨rfl, fun length small => ?_⟩
        match length, small with
        | 0, _ | 1, _ => rfl
      · intro i next some small ⟨size, right⟩
        refine ⟨_, rfl, by simp [size], fun length small => ?_⟩
        rw [getElem!_push, size]
        split
        · next last => rw [last, right i (Nat.le_refl _), before_one_succ count some]
        · exact right length (by omega)
    · refine ⟨?_, fun symbol less => absurd less (Nat.not_lt_zero _)⟩
      rw [Array.size_replicate]
      exact shorter_le_foldl counts (Nat.le_of_eq counted.1.1.symm)
    · rintro i inside ⟨next, symbols⟩ ⟨⟨size, placed⟩, enough, ordered⟩
      dsimp only at size placed enough ordered ⊢
      have inside : i < lengths.size := inside.2.1
      have here := short i
      have value := getElem!_pos lengths i inside
      rw [← value]
      by_cases none : lengths[i]!.toNat = 0
      · refine ⟨_, ite_eq_right (by simp [none]), ⟨size, fun length some small => ?_⟩, enough, fun symbol less some => ?_⟩
        · rw [among, ite_eq_right (by omega), Nat.add_zero]
          exact placed length some small
        · refine ordered symbol (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ less) fun same => ?_) some
          rw [same] at some
          exact some none
      · have within : lengths[i]!.toNat < next.size := by simp only [maxCodeLength] at here; omega
        refine ⟨_, ite_eq_left (by simp [none]), ⟨by simp [size], fun length some small => ?_⟩, by simpa using enough, fun symbol less some => ?_⟩
        · rw [among, getElem!_modify within, placed _ (by omega) here]
          split
          · next same => rw [ite_eq_left same.symm, same]; rfl
          · next other => rw [ite_eq_right (Ne.symm other), Nat.add_zero]; exact placed length some small
        · have shorter_lt := among_lt lengths inside
          rw [← counted.2 _ (by omega) here] at shorter_lt
          have most := le_before_one count (show 0 < lengths[i]!.toNat by omega) (show lengths[i]!.toNat < 16 by simp only [maxCodeLength] at here; omega)
          dsimp only
          rw [placed _ (by omega) here, getElem!_set! (by simp only [count] at *; omega)]
          by_cases same : symbol = i
          · subst same
            exact ite_eq_left rfl
          · have less : symbol < i := by omega
            rw [ite_eq_right, ordered symbol less some]
            have before := among_lt lengths (show symbol < lengths.size by omega)
            rw [← counted.2 _ (by omega) (short symbol)] at before
            have closer := among_lt lengths less
            rcases Nat.lt_trichotomy lengths[symbol]!.toNat lengths[i]!.toNat with sooner | equal | later
            · have := le_before_one count (by omega) sooner
              simp only [count] at *
              omega
            · rw [equal] at closer ⊢
              omega
            · have := le_before_one count (by omega) later
              simp only [count] at *
              omega
  · intro i inside counts ⟨⟨size, zero⟩, right⟩
    refine ⟨if (lengths[i] != 0) = true then counts.modify lengths[i].toNat (· + 1) else counts, by split <;> rfl, ?_, ?_⟩
    · split
      · next some =>
        have := short i
        rw [ne_zero] at some
        rw [getElem!_pos lengths i inside] at this
        rw [getElem!_modify (by simp only [maxCodeLength] at this; omega), ite_eq_right (Ne.symm some)]
        exact ⟨by simp [size], zero⟩
      · exact ⟨size, zero⟩
    · intro length some small
      have before := right length some small
      have bound := among_le lengths length i
      have more : (counts[length]! + 1).toNat = counts[length]!.toNat + 1 := by
        rw [UInt32.toNat_add]
        exact Nat.mod_eq_of_lt (by have : (1 : UInt32).toNat = 1 := rfl; omega)
      have here := short i
      rw [getElem!_pos lengths i inside] at here
      rw [among, getElem!_pos lengths i inside]
      split
      · rw [getElem!_modify (by simp only [maxCodeLength] at here; omega)]
        by_cases same : length = lengths[i].toNat
        · rw [ite_eq_left same, ite_eq_left same.symm, ← same, more, before]
        · rw [ite_eq_right same, ite_eq_right (Ne.symm same), before]
          rfl
      · next none =>
        rw [ne_zero, Decidable.not_not] at none
        rw [ite_eq_right (by omega), before]
        rfl

/-! ## Writing a code -/

theorem toNat_reverseBits (bits begun : UInt32) {count : Nat} (small : begun.toNat < 2 ^ (32 - count)) (few : count ≤ 32) :
    (reverseBits bits begun count).toNat = begun.toNat <<< count ||| reversed bits.toNat count := by
  induction count generalizing bits begun with
  | zero => simp [reverseBits, reversed]
  | succ count ih =>
    have bound : begun.toNat * 2 < 2 ^ (32 - count) := by
      rw [show 32 - count = 32 - (count + 1) + 1 by omega, Nat.pow_succ]
      omega
    have : 2 ^ (32 - count) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have next : (begun <<< 1 ||| (bits &&& 1)).toNat = begun.toNat <<< 1 ||| bits.toNat &&& 1 := by
      rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_and, UInt32.toNat_one, Nat.mod_eq_of_lt (a := 1) (by decide),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    have low : bits.toNat &&& 1 < 2 ^ 1 := by rw [Nat.and_one_is_mod]; omega
    have small : (begun <<< 1 ||| (bits &&& 1)).toNat < 2 ^ (32 - count) := by
      rw [next, Nat.or_comm, or_shiftLeft low, Nat.and_one_is_mod]
      rw [show 32 - count = 32 - (count + 1) + 1 by omega, Nat.pow_succ] at *
      omega
    rw [reverseBits, ih _ _ small (by omega), next, reversed, UInt32.toNat_shiftRight, UInt32.toNat_one, Nat.shiftLeft_or_distrib,
      ← Nat.shiftLeft_add, Nat.add_comm 1 count, Nat.or_assoc]

/-- A code and its length are packed into one number. -/
private theorem packed {code length : UInt32} (small : code.toNat < 2 ^ 28) (short : length.toNat < 16) :
    ((code <<< 4 ||| length) &&& 15).toNat = length.toNat ∧ ((code <<< 4 ||| length) >>> 4).toNat = code.toNat := by
  have all : (code <<< 4 ||| length).toNat = length.toNat + 2 ^ 4 * code.toNat := by
    rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 from rfl,
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, or_shiftLeft short]
  constructor
  · rw [UInt32.toNat_and, all, show (15 : UInt32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [UInt32.toNat_shiftRight, all, show (4 : UInt32).toNat % 32 = 4 from rfl, Nat.shiftRight_eq_div_pow]
    omega

/-- Codes of these lengths fit beside each other, and each symbol into an entry of a table. -/
structure Fits (lengths : Array UInt8) : Prop where
  few : lengths.size ≤ 4096
  short : ∀ symbol : Nat, lengths[symbol]!.toNat ≤ maxCodeLength
  beside : ∀ length, 0 < length → length ≤ maxCodeLength →
    before 2 (among lengths · lengths.size) length + among lengths length lengths.size ≤ 2 ^ length

/-- The writer's code for a symbol, whose length is in the lowest four bits. The reader finds the symbol by it, whatever comes after it. -/
structure IsCode (code : UInt32) (find : UInt32 → UInt16) (symbol : Nat) : Prop where
  some : 0 < (code &&& 15).toNat
  clean : (code >>> 4).toNat < 2 ^ (code &&& 15).toNat
  found : ∀ bits : UInt32, bits.toNat % 2 ^ (code &&& 15).toNat = (code >>> 4).toNat →
    find bits = symbol.toUInt16 <<< 4 ||| (code &&& 15).toNat.toUInt16

/-- What `codesFor` has for a symbol. -/
private def Coded (lengths : Array UInt8) (symbol : Nat) (code : UInt32) : Prop :=
  let length := lengths[symbol]!.toNat
  (code &&& 15).toNat = length ∧
    (code >>> 4).toNat = reversed (before 2 (among lengths · lengths.size) length + among lengths length symbol) length

theorem codesFor_spec {lengths : Array UInt8} (fits : Fits lengths) {symbol : Nat} (used : lengths[symbol]!.toNat ≠ 0) :
    Coded lengths symbol (codesFor lengths)[symbol]! := by
  obtain ⟨few, short, beside⟩ := fits
  obtain ⟨⟨⟨size, zero⟩, counted⟩, -⟩ := Code.ofLengths_spec (Nat.lt_of_le_of_lt few (by decide)) short
  have inside : symbol < lengths.size := by
    apply Nat.lt_of_not_le
    intro outside
    rw [getElem!_neg lengths symbol (by omega)] at used
    exact used rfl
  unfold codesFor
  simp only [Id.run, bind_pure_comp]
  generalize (Code.ofLengths lengths).counts = counts at size zero counted
  let starts (length : Nat) : Nat := before 2 (among lengths · lengths.size) length
  have started := forIn_range (start := 1) (stop := maxCodeLength + 1) (init := #[(0 : UInt32)])
    (f := fun length next => pure (.yield (next.push ((next[length - 1]! + counts[length - 1]!) * 2))))
    (motive := fun i next => next.size = i ∧ ∀ length, length < i → next[length]!.toNat = starts length)
    ⟨rfl, fun length small => by rw [show length = 0 by omega]; rfl⟩ ?_
  · refine (forIn_array (motive := fun i (state : Array UInt32 × Array UInt32) =>
      (state.1.size = 16 ∧ ∀ length, 0 < length → length ≤ maxCodeLength → state.1[length]!.toNat = starts length + among lengths length i) ∧
        state.2.size = i ∧ ∀ symbol, symbol < i → lengths[symbol]!.toNat ≠ 0 → Coded lengths symbol state.2[symbol]!) ?_ ?_).2.2 symbol inside used
    · refine ⟨⟨started.1, fun length some small => ?_⟩, rfl, fun symbol less => absurd less (Nat.not_lt_zero _)⟩
      rw [among, Nat.add_zero]
      exact started.2 length (by simp only [maxCodeLength] at *; omega)
    · rintro i inside ⟨next, codes⟩ ⟨⟨size, right⟩, size', coded⟩
      dsimp only at size right size' coded ⊢
      have here := short i
      rw [getElem!_pos lengths i inside] at here
      by_cases none : lengths[i].toNat = 0
      · refine ⟨_, ite_eq_left (by simpa [← UInt8.toNat_inj] using none), ⟨size, fun length some small => ?_⟩, by simp [size'], fun symbol less some => ?_⟩
        · rw [among, getElem!_pos lengths i inside, ite_eq_right (by omega), Nat.add_zero]
          exact right length some small
        · dsimp only
          rw [getElem!_push, size', ite_eq_right]
          · refine coded symbol (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ less) fun same => ?_) some
            subst same
            exact some (by rwa [getElem!_pos lengths symbol inside])
          · intro same
            subst same
            exact some (by rwa [getElem!_pos lengths symbol inside])
      · have place := right _ (by omega) here
        have bound := beside _ (by omega) here
        have less := among_lt lengths inside
        rw [getElem!_pos lengths i inside] at less
        have most : 2 ^ lengths[i].toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) here
        have more : (next[lengths[i].toNat]! + 1).toNat = next[lengths[i].toNat]!.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
          simp only [starts] at place
          omega
        refine ⟨_, ite_eq_right (by simpa [← UInt8.toNat_inj] using none), ⟨by simp [size], fun length some small => ?_⟩, by simp [size'], fun symbol less some => ?_⟩
        · rw [among, getElem!_pos lengths i inside, getElem!_modify (by simp only [maxCodeLength] at here; omega)]
          split
          · next same => rw [more, right _ (by omega) here, ite_eq_left same.symm, same]; rfl
          · next other => rw [ite_eq_right (Ne.symm other), Nat.add_zero]; exact right length some small
        · dsimp only
          rw [getElem!_push, size']
          split
          · next same =>
            subst same
            have code : (reverseBits next[lengths[symbol].toNat]! 0 lengths[symbol].toNat).toNat =
                reversed next[lengths[symbol].toNat]!.toNat lengths[symbol].toNat := by
              rw [toNat_reverseBits _ _ (Nat.two_pow_pos _) (by simp only [maxCodeLength] at here; omega)]
              simp
            have bounded := reversed_lt next[lengths[symbol].toNat]!.toNat lengths[symbol].toNat
            have := packed (code := reverseBits next[lengths[symbol].toNat]! 0 lengths[symbol].toNat) (length := lengths[symbol].toUInt32)
              (by rw [code]; omega) (by simp only [maxCodeLength] at here; rw [UInt8.toNat_toUInt32]; omega)
            rw [Coded, getElem!_pos lengths symbol inside]
            exact ⟨this.1.trans (UInt8.toNat_toUInt32 _), by rw [this.2, code, place]⟩
          · exact coded symbol (by omega) some
  · intro i next low high ⟨size, right⟩
    refine ⟨_, rfl, by simp [size], fun length small => ?_⟩
    rw [getElem!_push, size]
    split
    · next last =>
      subst last
      have one : (2 : UInt32).toNat = 2 := rfl
      obtain ⟨shorter, rfl⟩ : ∃ shorter, length = shorter + 1 := ⟨length - 1, by omega⟩
      rw [Nat.add_sub_cancel, UInt32.toNat_mul, UInt32.toNat_add, right shorter (by omega), one]
      by_cases none : shorter = 0
      · subst none
        rw [zero]
        rfl
      · have bound := beside shorter (by omega) (by omega)
        have most : 2 ^ shorter ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by simp only [maxCodeLength] at *; omega)
        rw [counted shorter (by omega) (by omega), show starts (shorter + 1) = _ from before_succ 2 _ (by omega)]
        simp only [starts]
        omega
    · exact right length (by omega)

theorem isCode_codesFor {lengths : Array UInt8} (fits : Fits lengths) {symbol : Nat} (used : lengths[symbol]!.toNat ≠ 0) :
    IsCode (codesFor lengths)[symbol]! (Code.ofLengths lengths).find symbol := by
  obtain ⟨length, code⟩ := codesFor_spec fits used
  obtain ⟨⟨-, counted⟩, -, ordered⟩ := Code.ofLengths_spec (Nat.lt_of_le_of_lt fits.few (by decide)) fits.short
  have inside : symbol < lengths.size := by
    apply Nat.lt_of_not_le
    intro outside
    rw [getElem!_neg lengths symbol (by omega)] at used
    exact used rfl
  have short := fits.short symbol
  have bound := fits.beside _ (by omega) short
  have less := among_lt lengths inside
  have same : before 2 (among lengths · lengths.size) lengths[symbol]!.toNat = before 2 (Code.ofLengths lengths).count lengths[symbol]!.toNat :=
    before_congr 2 fun shorter some less => (counted shorter some (by omega)).symm
  rw [same] at code bound
  refine ⟨by omega, by rw [length, code]; exact reversed_lt _ _, fun bits start => ?_⟩
  rw [length, code] at start
  rw [length, Code.find_eq _ (by omega) short (Nat.le_add_right _ _) (by rw [Code.count, counted _ (by omega) short]; omega) (by omega) start,
    Nat.add_sub_cancel_left, ordered symbol inside used]

end Pdf.Flate
