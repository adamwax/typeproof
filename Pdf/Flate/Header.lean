import Pdf.Flate.Lengths
import Pdf.Flate.Tokens

/-! The header of a block that has codes of its own. -/

namespace Pdf.Flate

/-! ## Runs of lengths -/

/-- The steps lead from some lengths to `all`. -/
inductive Lead (all : Array UInt8) : List LengthStep → Array UInt8 → Prop
  | done : Lead all [] all
  | one {lengths : Array UInt8} {steps : List LengthStep} {length : UInt8} (short : length.toNat ≤ 15)
      (rest : Lead all steps (lengths.push length)) : Lead all ({ symbol := length.toNat } :: steps) lengths
  | same {lengths : Array UInt8} {steps : List LengthStep} {length : UInt8} {more : Nat} (last : lengths.back? = some length) (few : more < 4)
      (rest : Lead all steps (lengths ++ .replicate (more + 3) length)) : Lead all ({ symbol := 16, value := more, bits := 2 } :: steps) lengths
  | zeros {lengths : Array UInt8} {steps : List LengthStep} {more : Nat} (few : more < 8)
      (rest : Lead all steps (lengths ++ .replicate (more + 3) 0)) : Lead all ({ symbol := 17, value := more, bits := 3 } :: steps) lengths
  | many {lengths : Array UInt8} {steps : List LengthStep} {more : Nat} (few : more < 128)
      (rest : Lead all steps (lengths ++ .replicate (more + 11) 0)) : Lead all ({ symbol := 18, value := more, bits := 7 } :: steps) lengths

private theorem push_replicate (lengths : Array UInt8) (length : UInt8) (run : Nat) :
    lengths.push length ++ .replicate run length = lengths ++ .replicate (run + 1) length := by
  rw [← Array.append_singleton, show #[length] = .replicate 1 length from rfl, Array.append_assoc, Array.replicate_append_replicate,
    Nat.add_comm]

theorem lead_runSteps {all lengths : Array UInt8} {length : UInt8} {run : Nat} {steps : List LengthStep} (short : length.toNat ≤ 15)
    (before : length = 0 ∨ lengths.back? = some length) (rest : Lead all steps (lengths ++ .replicate run length)) :
    Lead all (runSteps length run ++ steps) lengths := by
  fun_induction runSteps length run generalizing lengths with
  | case1 => simpa using rest
  | case2 run some many ih =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at many
    obtain ⟨rfl, many⟩ := many
    refine .many (by omega) (ih (.inl rfl) ?_)
    rwa [Array.append_assoc, Array.replicate_append_replicate, show min run 138 - 11 + 11 + (run - 138) = run by omega]
  | case3 run some few many =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at few many
    obtain ⟨rfl, many⟩ := many
    refine .zeros (Nat.lt_of_not_le fun long => few ⟨rfl, by omega⟩) ?_
    rwa [show run - 3 + 3 = run by omega]
  | case4 run some few few' many ih =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at many
    refine .same (before.resolve_left many.1) (by omega) (ih (.inr (by simp [Array.back?_replicate])) ?_)
    rwa [Array.append_assoc, Array.replicate_append_replicate, show min run 6 - 3 + 3 + (run - 6) = run by omega]
  | case5 run some few few' few'' ih =>
    refine .one short (ih (.inr (by simp)) ?_)
    rwa [push_replicate, show run - 1 + 1 = run by omega]

theorem lead_lengthSteps {lengths : List UInt8} (short : ∀ length ∈ lengths, length.toNat ≤ 15) (before : Array UInt8) :
    Lead (before ++ lengths.toArray) (lengthSteps lengths) before := by
  fun_induction lengthSteps lengths generalizing before with
  | case1 => simpa using Lead.done
  | case2 length rest run steps ih =>
    have here := short length List.mem_cons_self
    have same : rest.takeWhile (· == length) = .replicate run length := by
      rw [List.eq_replicate_iff]
      exact ⟨rfl, fun other inside => by simpa using List.all_eq_true.1 List.all_takeWhile other inside⟩
    have all : rest = .replicate run length ++ rest.dropWhile (· == length) := by rw [← same, List.takeWhile_append_dropWhile]
    replace ih := ih (fun other inside => short other (List.mem_cons_of_mem _ ((List.dropWhile_sublist _).mem inside)))
      (before ++ .replicate (run + 1) length)
    have whole : before ++ (length :: rest).toArray = before ++ .replicate (run + 1) length ++ (rest.dropWhile (· == length)).toArray := by
      rw [show length :: rest = .replicate (run + 1) length ++ rest.dropWhile (· == length) by
        rw [List.replicate_succ, List.cons_append, ← all], Array.append_assoc]
      congr 1
      rw [Array.replicate_eq_toArray_replicate, List.append_toArray]
    rw [whole]
    dsimp only [steps]
    split
    · next zero => exact lead_runSteps here (.inl (by simpa using zero)) ih
    · exact .one here (lead_runSteps here (.inr (by simp)) (by rwa [push_replicate]))

theorem Lead.size_le {all lengths : Array UInt8} {steps : List LengthStep} (lead : Lead all steps lengths) :
    lengths.size + steps.length ≤ all.size := by
  induction lead with
  | done => exact Nat.le_refl _
  | one _ _ ih => simp only [Array.size_push, List.length_cons] at ih ⊢; omega
  | same _ _ _ ih | zeros _ _ ih | many _ _ ih => simp only [Array.size_append, Array.size_replicate, List.length_cons] at ih ⊢; omega

theorem Lead.few {all lengths : Array UInt8} {steps : List LengthStep} (lead : Lead all steps lengths) : ∀ step ∈ steps, step.symbol < 19 := by
  induction lead with
  | done => exact fun _ none => absurd none List.not_mem_nil
  | one short _ ih => exact List.forall_mem_cons.2 ⟨Nat.lt_of_le_of_lt short (by decide), ih⟩
  | same _ _ _ ih | zeros _ _ ih | many _ _ ih => exact List.forall_mem_cons.2 ⟨by dsimp only; decide, ih⟩

/-! ## Reading them again -/

theorem putStep_spec {codes : Array UInt32} {step : LengthStep} {find : UInt32 → UInt16} {writer : BitWriter} {data : ByteArray}
    (sound : writer.IsSound) (coded : IsCode codes[step.symbol]! find step.symbol) (few : step.symbol < 19) (short : step.bits ≤ 7)
    (small : step.value < 2 ^ step.bits) :
    (putStep codes writer step).IsSound ∧ ((putStep codes writer step).IsIn data → writer.IsIn data ∧
      let length := (find (peek data writer.length) &&& 15).toNat
      find (peek data writer.length) >>> 4 = step.symbol.toUInt16 ∧ 0 < length ∧ length < 16 ∧
        bitsAt data (writer.length + length) step.bits = step.value ∧
        (putStep codes writer step).length = writer.length + length + step.bits ∧ writer.length + length + step.bits ≤ 8 * data.size) := by
  unfold putStep
  generalize codes[step.symbol]! = code at coded
  have short' := length_lt code
  have count : (code &&& 15).toUInt64.toNat = (code &&& 15).toNat := UInt32.toNat_toUInt64 _
  have bits : (code >>> 4).toUInt64.toNat = (code >>> 4).toNat := UInt32.toNat_toUInt64 _
  have count' : step.bits.toUInt64.toNat = step.bits := by simp; omega
  have most : 2 ^ step.bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) short
  have bits' : step.value.toUInt64.toNat = step.value := by simp; omega
  have clean : (code >>> 4).toUInt64.toNat < 2 ^ (code &&& 15).toUInt64.toNat := by rw [count, bits]; exact coded.clean
  have clean' : step.value.toUInt64.toNat < 2 ^ step.bits.toUInt64.toNat := by rw [count', bits']; exact small
  obtain ⟨sound', -, length⟩ := BitWriter.put_spec sound (by omega) clean
  obtain ⟨sound'', -, length'⟩ := BitWriter.put_spec sound' (by omega) clean'
  refine ⟨sound'', fun isIn => ?_⟩
  obtain ⟨isIn, there, inside'⟩ := isIn.of_put sound' (by omega) clean'
  obtain ⟨isIn, here, inside⟩ := isIn.of_put sound (by omega) clean
  rw [count, bits] at here
  rw [count] at length
  rw [length, count', bits'] at there
  rw [length, count'] at length' inside'
  obtain ⟨read, read'⟩ := coded.read (by omega) here
  dsimp only
  rw [read]
  exact ⟨isIn, read', coded.some, short', there, length', inside'⟩

/-- What `codeLengths` does with a step, once its code is read. -/
theorem codeLengths_step {all lengths : Array UInt8} {step : LengthStep} {steps : List LengthStep} (lead : Lead all (step :: steps) lengths)
    (code : Code) (data : ByteArray) (position : Nat) :
    ∃ next, Lead all steps next ∧ ∀ length, (code.find (peek data position) &&& 15).toNat = length →
      code.find (peek data position) >>> 4 = step.symbol.toUInt16 → 0 < length → length < 16 →
      bitsAt data (position + length) step.bits = step.value → position + length + step.bits ≤ 8 * data.size →
      codeLengths code data (data.size * 8) all.size position lengths =
        codeLengths code data (data.size * 8) all.size (position + length + step.bits) next := by
  have less := lead.size_le
  rw [List.length_cons] at less
  have extra (length : Nat) (width : UInt8) (small : length < 16) (narrow : width.toNat ≤ 7) :=
    toNat_lowBits_peek data position (length := length) (extra := width) (by omega)
  cases lead with
  | @one _ _ next short rest =>
    refine ⟨_, rest, fun length read symbol some _ _ inside => ?_⟩
    rw [codeLengths, ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only
    rw [read, ite_eq_left some, symbol, ite_eq_left (by rw [UInt16.lt_iff_toNat_lt]; simp; omega), show next.toNat.toUInt16.toUInt8 = next by simp]
    rfl
  | same last few rest =>
    refine ⟨_, rest, fun length read symbol some small value inside => ?_⟩
    rw [codeLengths, ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only at symbol value ⊢
    rw [read, ite_eq_left some, symbol, ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [last]
    rw [extra length 2 small (by decide), show (2 : UInt8).toNat = 2 from rfl, value]
  | zeros few rest =>
    refine ⟨_, rest, fun length read symbol some small value inside => ?_⟩
    rw [codeLengths, ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only at symbol value ⊢
    rw [read, ite_eq_left some, symbol, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
      extra length 3 small (by decide), show (3 : UInt8).toNat = 3 from rfl, value]
  | many few rest =>
    refine ⟨_, rest, fun length read symbol some small value inside => ?_⟩
    rw [codeLengths, ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only at symbol value ⊢
    rw [read, ite_eq_left some, symbol, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      extra length 7 small (by decide), show (7 : UInt8).toNat = 7 from rfl, value]

theorem codeLengths_steps {codes : Array UInt32} {code : Code} {all lengths : Array UInt8} {steps : List LengthStep} {data : ByteArray}
    {writer : BitWriter} (lead : Lead all steps lengths) (sound : writer.IsSound)
    (coded : ∀ step ∈ steps, IsCode codes[step.symbol]! code.find step.symbol) :
    (steps.foldl (putStep codes) writer).IsSound ∧ ((steps.foldl (putStep codes) writer).IsIn data →
      writer.IsIn data ∧ codeLengths code data (data.size * 8) all.size writer.length lengths =
        .ok ((steps.foldl (putStep codes) writer).length, all)) := by
  induction steps generalizing writer lengths with
  | nil =>
    cases lead
    refine ⟨sound, fun isIn => ⟨isIn, ?_⟩⟩
    rw [codeLengths, ite_eq_left (Nat.le_refl _), ite_eq_left (by simp)]
    rfl
  | cons step steps ih =>
    obtain ⟨few, short, small⟩ : step.symbol < 19 ∧ step.bits ≤ 7 ∧ step.value < 2 ^ step.bits := by
      cases lead with
      | one short => exact ⟨Nat.lt_of_le_of_lt short (by decide), Nat.zero_le _, Nat.one_pos⟩
      | same _ few | zeros few | many few => exact ⟨by dsimp only; decide, by dsimp only; decide, few⟩
    obtain ⟨next, rest, step_eq⟩ := codeLengths_step lead code data writer.length
    obtain ⟨sound, read⟩ := putStep_spec (data := data) sound (coded step List.mem_cons_self) few short small
    obtain ⟨sound, read'⟩ := ih rest sound fun step here => coded step (List.mem_cons_of_mem _ here)
    refine ⟨sound, fun isIn => ?_⟩
    obtain ⟨isIn, same⟩ := read' isIn
    obtain ⟨isIn, symbol, some, short, value, position, inside⟩ := read isIn
    rw [position] at same
    exact ⟨isIn, (step_eq _ rfl symbol some short value inside).trans same⟩

/-! ## Lengths without the zeros at the end -/

theorem dropTrailingZeros_spec {lengths : Array UInt8} {least : Nat} (enough : least ≤ lengths.size) :
    (least ≤ (dropTrailingZeros lengths least).size ∧ (dropTrailingZeros lengths least).size ≤ lengths.size) ∧
      ∀ i : Nat, (dropTrailingZeros lengths least)[i]! = lengths[i]! := by
  fun_induction dropTrailingZeros lengths least with
  | case1 lengths more ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at more
    obtain ⟨inside, same⟩ := ih (by rw [Array.size_pop]; omega)
    rw [Array.size_pop] at inside
    refine ⟨by omega, fun i => (same i).trans ?_⟩
    have last := more.2
    rw [Array.back?_eq_getElem?] at last
    by_cases here : i = lengths.size - 1
    · subst here
      rw [getElem!_neg _ _ (by rw [Array.size_pop]; omega), getElem!_def, last]
      rfl
    · by_cases inside : i < lengths.size
      · rw [getElem!_pos _ i (by rw [Array.size_pop]; omega), getElem!_pos lengths i inside, Array.getElem_pop]
      · rw [getElem!_neg _ i (by rw [Array.size_pop]; omega), getElem!_neg lengths i inside]
  | case2 lengths more => exact ⟨⟨enough, Nat.le_refl _⟩, fun _ => rfl⟩

theorem among_congr {lengths lengths' : Array UInt8} {length stop : Nat} (same : ∀ i, i < stop → lengths[i]! = lengths'[i]!) :
    among lengths length stop = among lengths' length stop := by
  induction stop with
  | zero => rfl
  | succ stop ih => rw [among, among, ih fun i less => same i (by omega), same stop (Nat.lt_succ_self _)]

theorem among_zeros {lengths : Array UInt8} {length one other : Nat} (some : 0 < length) (less : one ≤ other)
    (none : ∀ i, one ≤ i → lengths[i]! = 0) : among lengths length other = among lengths length one := by
  induction less with
  | refl => rfl
  | @step stop less ih => rw [among, ih, none stop less, ite_eq_right (show ¬ (0 : UInt8).toNat = length from Nat.ne_of_lt some), Nat.add_zero]

/-- What `Suit` says is also true without the zeros at the end. -/
theorem Suit.fits {frequencies : Array Nat} {limit least : Nat} {lengths : Array UInt8} (suit : Suit frequencies limit lengths)
    (short : limit ≤ maxCodeLength) (few : frequencies.size ≤ 4096) (enough : least ≤ frequencies.size) :
    Fits (dropTrailingZeros lengths least) := by
  obtain ⟨⟨-, inside⟩, same⟩ := dropTrailingZeros_spec (lengths := lengths) (least := least) (by rw [suit.size]; exact enough)
  have counted {length : Nat} (some : 0 < length) :
      among (dropTrailingZeros lengths least) length (dropTrailingZeros lengths least).size = among lengths length lengths.size := by
    rw [among_congr fun i _ => same i]
    exact (among_zeros some inside fun i more => by rw [← same i, getElem!_neg _ i (by omega)]; rfl).symm
  refine ⟨by have := suit.size; omega, fun symbol => by rw [same]; exact Nat.le_trans (suit.short symbol) short, fun length some _ => ?_⟩
  rw [before_congr 2 fun shorter some _ => counted some, counted some]
  exact suit.beside length some

/-! ## The whole header -/

/-- Counting how often each place occurs finds all of them. -/
theorem counted {α : Type} (place : α → Nat) (items : List α) (counts : Array Nat) :
    (items.foldl (fun counts item => counts.modify (place item) (· + 1)) counts).size = counts.size ∧
      (∀ i : Nat, counts[i]! ≤ (items.foldl (fun counts item => counts.modify (place item) (· + 1)) counts)[i]!) ∧
        ∀ item ∈ items, place item < counts.size → (items.foldl (fun counts item => counts.modify (place item) (· + 1)) counts)[place item]! ≠ 0 := by
  induction items generalizing counts with
  | nil => exact ⟨rfl, fun _ => Nat.le_refl _, fun _ none => absurd none List.not_mem_nil⟩
  | cons first items ih =>
    obtain ⟨size, more, all⟩ := ih (counts.modify (place first) (· + 1))
    rw [Array.size_modify] at size all
    have grown (i : Nat) : counts[i]! ≤ (counts.modify (place first) (· + 1))[i]! := by
      by_cases inside : place first < counts.size
      · rw [getElem!_modify inside]
        split
        · next same => rw [same]; exact Nat.le_succ _
        · exact Nat.le_refl _
      · grind
    refine ⟨size, fun i => Nat.le_trans (grown i) (more i), fun item here inside => ?_⟩
    rcases List.mem_cons.1 here with rfl | here
    · have := more (place item)
      rw [getElem!_modify inside, ite_eq_left rfl] at this
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) this)
    · exact all item here inside

/-- Lengths that are written with three bits each. -/
theorem putLengths_spec {lengths : List UInt8} (small : ∀ length ∈ lengths, length.toNat < 8) {writer : BitWriter} (sound : writer.IsSound)
    (data : ByteArray) :
    let last := lengths.foldl (fun writer length => writer.put length.toUInt64 3) writer
    last.IsSound ∧ last.length = writer.length + 3 * lengths.length ∧ (last.IsIn data → writer.IsIn data ∧
      ∀ i (inside : i < lengths.length), bitsAt data (writer.length + 3 * i) 3 = lengths[i].toNat) := by
  induction lengths generalizing writer with
  | nil => exact ⟨sound, rfl, fun isIn => ⟨isIn, fun _ less => absurd less (Nat.not_lt_zero _)⟩⟩
  | cons first lengths ih =>
    have count : (3 : UInt64).toNat = 3 := rfl
    have bits : first.toUInt64.toNat = first.toNat := UInt8.toNat_toUInt64 _
    have clean : first.toUInt64.toNat < 2 ^ (3 : UInt64).toNat := by rw [bits, count]; exact small first List.mem_cons_self
    obtain ⟨sound', -, length⟩ := BitWriter.put_spec sound (by decide) clean
    obtain ⟨sound'', length', read⟩ := ih (fun length here => small length (List.mem_cons_of_mem _ here)) sound'
    rw [count] at length
    refine ⟨sound'', by rw [List.foldl_cons, length', length, List.length_cons]; omega, fun isIn => ?_⟩
    obtain ⟨isIn, all⟩ := read isIn
    obtain ⟨isIn, here, -⟩ := isIn.of_put sound (by decide) clean
    refine ⟨isIn, fun i inside => ?_⟩
    cases i with
    | zero => rw [count, bits] at here; exact here
    | succ i =>
      have := all i (Nat.lt_of_succ_lt_succ inside)
      rw [length] at this
      rw [List.getElem_cons_succ, ← this]
      congr 1
      omega

/-- The reader puts the lengths of the code for lengths back in their places. -/
theorem listedLengths_eq {lengths : Array UInt8} (size : lengths.size = 19) {data : ByteArray} {start : Nat}
    (read : ∀ i, i < (dropTrailingZeros (codeLengthOrder.map (lengths[·]!)) 4).size →
      bitsAt data (start + 3 * i) 3 = (dropTrailingZeros (codeLengthOrder.map (lengths[·]!)) 4)[i]!.toNat) :
    listedLengths data start (dropTrailingZeros (codeLengthOrder.map (lengths[·]!)) 4).size = lengths := by
  obtain ⟨⟨-, inside⟩, same⟩ := dropTrailingZeros_spec (lengths := codeLengthOrder.map (lengths[·]!)) (least := 4) (by simp; decide)
  have whole : codeLengthOrder.size = 19 := rfl
  rw [Array.size_map, whole] at inside
  replace same (i : Nat) (less : i < 19) : (dropTrailingZeros (codeLengthOrder.map (lengths[·]!)) 4)[i]! = lengths[codeLengthOrder[i]!]! := by
    rw [same i, getElem!_pos _ i (by rw [Array.size_map, whole]; exact less), Array.getElem_map, ← getElem!_pos codeLengthOrder i]
  generalize dropTrailingZeros (codeLengthOrder.map (lengths[·]!)) 4 = listed at *
  have last := forIn_range (start := 0) (stop := listed.size) (init := Array.replicate 19 (0 : UInt8))
    (f := fun i lengths => pure (.yield (lengths.set! codeLengthOrder[i]! (lowBits (peek data (start + 3 * i)) 3).toUInt8)))
    (motive := fun i (order : Array UInt8) => order.size = 19 ∧
      ∀ other, other < 19 → order[codeLengthOrder[other]!]! = if other < i then listed[other]! else 0) ?_ ?_
  · change (forIn [:listed.size] _ _ : Id (Array UInt8)).run = lengths
    rw [show max 0 listed.size = listed.size by omega] at last
    revert last
    generalize (forIn [:listed.size] (Array.replicate 19 (0 : UInt8)) _ : Id (Array UInt8)).run = order
    rintro ⟨size', all⟩
    refine Array.ext (size'.trans size.symm) fun symbol less less' => ?_
    obtain ⟨other, less'', rfl⟩ := (show ∀ symbol, symbol < 19 → ∃ other, other < 19 ∧ codeLengthOrder[other]! = symbol by decide) symbol (by omega)
    rw [← getElem!_pos order _ less, ← getElem!_pos lengths _ less', all other less'', ← same other less'']
    split
    · rfl
    · next outside => exact (getElem!_neg listed other outside).symm
  · refine ⟨by simp, fun other less => ?_⟩
    rw [getElem!_replicate, ite_eq_right (Nat.not_lt_zero _)]
    split <;> rfl
  · rintro i order - less ⟨size', all⟩
    have place := (show ∀ i, i < 19 → codeLengthOrder[i]! < 19 by decide) i (by omega)
    refine ⟨_, rfl, by simpa using size', fun other less' => ?_⟩
    rw [getElem!_set! (by omega)]
    split
    · next here =>
      have := (show ∀ i, i < 19 → ∀ other, other < 19 → codeLengthOrder[other]! = codeLengthOrder[i]! → other = i by decide) i (by omega) other less' here
      subst this
      rw [ite_eq_left (Nat.lt_succ_self _), ← UInt8.toNat_inj, ← read other less]
      have small : bitsAt data (start + 3 * other) 3 < 2 ^ 3 := Nat.mod_lt _ (by decide)
      have value : (lowBits (peek data (start + 3 * other)) 3).toNat = bitsAt data (start + 3 * other) 3 := by
        rw [toNat_lowBits (by decide), toNat_peek _ _ (by decide)]
        rfl
      rw [UInt32.toNat_toUInt8, value]
      omega
    · next differs =>
      have : other ≠ i := fun same => differs (by rw [same])
      rw [all other less']
      simp only [show other < i + 1 ↔ other < i by omega]

/-- What the reader needs of a header. -/
structure DynamicHeader.IsSound (header : DynamicHeader) : Prop where
  literals : 257 ≤ header.literals.size ∧ header.literals.size ≤ 286
  distances : 1 ≤ header.distances.size ∧ header.distances.size ≤ 30
  lead : Lead (header.literals ++ header.distances) header.steps #[]
  size : header.stepLengths.size = 19
  short : ∀ symbol : Nat, header.stepLengths[symbol]!.toNat < 8
  coded : ∀ step ∈ header.steps, IsCode (codesFor header.stepLengths)[step.symbol]! (Code.ofLengths header.stepLengths).find step.symbol
  listed : header.listed = dropTrailingZeros (codeLengthOrder.map (header.stepLengths[·]!)) 4

/-- The reader finds the lengths of the codes in a header. -/
theorem DynamicHeader.IsSound.read {header : DynamicHeader} (known : header.IsSound) {writer : BitWriter} (sound : writer.IsSound)
    (data : ByteArray) :
    (header.put writer).IsSound ∧ ((header.put writer).IsIn data → writer.IsIn data ∧ dynamicCodes data (data.size * 8) writer.length =
      .ok ((header.put writer).length, .ofLengths header.literals, .ofLengths header.distances)) := by
  obtain ⟨⟨least, most⟩, ⟨least', most'⟩, lead, size, short, coded, listed⟩ := known
  obtain ⟨⟨some, few⟩, same⟩ := dropTrailingZeros_spec (lengths := codeLengthOrder.map (header.stepLengths[·]!)) (least := 4)
    (by rw [Array.size_map]; decide)
  rw [Array.size_map, show codeLengthOrder.size = 19 from rfl, ← listed] at few
  rw [← listed] at some same
  have small (length : UInt8) (here : length ∈ header.listed.toList) : length.toNat < 8 := by
    rw [Array.mem_toList_iff] at here
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem here
    have inside' : i < (codeLengthOrder.map (header.stepLengths[·]!)).size := by rw [Array.size_map]; exact Nat.lt_of_lt_of_le inside few
    rw [← getElem!_pos header.listed i inside, same, getElem!_pos _ i inside', Array.getElem_map]
    exact short _
  have value (count : Nat) (less : count < 32) : count.toUInt64.toNat = count := by simp; omega
  have five : (5 : UInt64).toNat = 5 := rfl
  have four : (4 : UInt64).toNat = 4 := rfl
  have clean₁ : (header.literals.size - 257).toUInt64.toNat < 2 ^ (5 : UInt64).toNat := by rw [value _ (by omega), five]; omega
  have clean₂ : (header.distances.size - 1).toUInt64.toNat < 2 ^ (5 : UInt64).toNat := by rw [value _ (by omega), five]; omega
  have clean₃ : (header.listed.size - 4).toUInt64.toNat < 2 ^ (4 : UInt64).toNat := by rw [value _ (by omega), four]; omega
  simp only [DynamicHeader.put, ← Array.foldl_toList]
  obtain ⟨sound₁, -, length₁⟩ := BitWriter.put_spec sound (by decide) clean₁
  have read₁ {data} (isIn : BitWriter.IsIn _ data) := BitWriter.IsIn.of_put isIn sound (by decide) clean₁
  generalize writer.put (header.literals.size - 257).toUInt64 5 = writer₁ at *
  obtain ⟨sound₂, -, length₂⟩ := BitWriter.put_spec sound₁ (by decide) clean₂
  have read₂ {data} (isIn : BitWriter.IsIn _ data) := BitWriter.IsIn.of_put isIn sound₁ (by decide) clean₂
  generalize writer₁.put (header.distances.size - 1).toUInt64 5 = writer₂ at *
  obtain ⟨sound₃, -, length₃⟩ := BitWriter.put_spec sound₂ (by decide) clean₃
  have read₃ {data} (isIn : BitWriter.IsIn _ data) := BitWriter.IsIn.of_put isIn sound₂ (by decide) clean₃
  generalize writer₂.put (header.listed.size - 4).toUInt64 4 = writer₃ at *
  obtain ⟨sound₄, length₄, read₄⟩ := putLengths_spec small sound₃ data
  generalize header.listed.toList.foldl (fun writer length => writer.put length.toUInt64 3) writer₃ = writer₄ at *
  obtain ⟨sound₅, read₅⟩ := codeLengths_steps (data := data) lead sound₄ coded
  refine ⟨sound₅, fun isIn => ?_⟩
  obtain ⟨isIn, reached⟩ := read₅ isIn
  obtain ⟨isIn, each⟩ := read₄ isIn
  obtain ⟨isIn, count₃, -⟩ := read₃ isIn
  obtain ⟨isIn, count₂, -⟩ := read₂ isIn
  obtain ⟨isIn, count₁, -⟩ := read₁ isIn
  refine ⟨isIn, ?_⟩
  rw [value _ (by omega)] at count₁ count₂ count₃
  rw [five] at count₁ count₂ length₁ length₂
  rw [four] at count₃ length₃
  rw [length₁] at count₂
  rw [length₂, length₁, Nat.add_assoc] at count₃
  rw [Array.length_toList] at length₄
  have literals : (lowBits (peek data writer.length) 5).toNat + 257 = header.literals.size := by
    rw [toNat_lowBits (by decide), toNat_peek _ _ (by decide), show (5 : UInt8).toNat = 5 from rfl, count₁, Nat.sub_add_cancel least]
  have distances : (lowBits (peek data writer.length >>> 5) 5).toNat + 1 = header.distances.size := by
    have : (lowBits (peek data writer.length >>> 5) 5).toNat = bitsAt data (writer.length + 5) 5 :=
      toNat_lowBits_peek data writer.length (length := 5) (extra := 5) (by decide)
    rw [this, count₂, Nat.sub_add_cancel least']
  have lengths : (lowBits (peek data writer.length >>> 10) 4).toNat + 4 = header.listed.size := by
    have : (lowBits (peek data writer.length >>> 10) 4).toNat = bitsAt data (writer.length + 10) 4 :=
      toNat_lowBits_peek data writer.length (length := 10) (extra := 4) (by decide)
    rw [this, count₃, Nat.sub_add_cancel some]
  have order : listedLengths data (writer.length + 14) header.listed.size = header.stepLengths := by
    rw [listed]
    refine listedLengths_eq size fun i inside => ?_
    rw [← listed] at inside ⊢
    rw [getElem!_pos header.listed i inside, ← Array.getElem_toList, ← each i (by simpa using inside)]
    congr 1
    omega
  have start : writer.length + 14 + 3 * header.listed.size = writer₄.length := by omega
  unfold dynamicCodes
  simp only [literals, distances, lengths, order, start]
  rw [← Array.size_append, reached]
  change Except.ok (_, Decoder.ofLengths ((header.literals ++ header.distances).extract 0 header.literals.size),
    Decoder.ofLengths ((header.literals ++ header.distances).extract header.literals.size (header.literals ++ header.distances).size)) = _
  rw [Array.extract_append_left, Array.extract_size, Array.size_append, Array.extract_append_right, Array.extract_size]

/-- The lengths that a header has for some counts suit them. -/
private theorem fits_dropped {frequencies : Array Nat} {least : Nat} (several : 2 ≤ frequencies.size) (few : frequencies.size ≤ 512)
    (enough : least ≤ frequencies.size) :
    let lengths := dropTrailingZeros (lengthsFor frequencies maxCodeLength) least
    (least ≤ lengths.size ∧ lengths.size ≤ frequencies.size) ∧ Fits lengths ∧
      ∀ symbol : Nat, frequencies[symbol]! ≠ 0 → lengths[symbol]!.toNat ≠ 0 := by
  have suit : Suit frequencies maxCodeLength (lengthsFor frequencies maxCodeLength) :=
    suit_lengthsFor several few (by decide) (by decide) (Nat.le_trans few (by decide))
  obtain ⟨size, same⟩ := dropTrailingZeros_spec (lengths := lengthsFor frequencies maxCodeLength) (least := least)
    (by rw [suit.size]; exact enough)
  rw [suit.size] at size
  exact ⟨size, suit.fits (Nat.le_refl _) (by omega) enough, fun symbol some => by rw [same]; exact suit.used symbol some⟩

private theorem le_of_mem {lengths : Array UInt8} (fits : Fits lengths) {length : UInt8} (here : length ∈ lengths) :
    length.toNat ≤ maxCodeLength := by
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem here
  rw [← getElem!_pos lengths i inside]
  exact fits.short i

/-- A header that is made for some counts of symbols has codes that suit them. -/
theorem header_spec {literalCounts distanceCounts : Array Nat} (size : literalCounts.size = 286) (size' : distanceCounts.size = 30) :
    let header := DynamicHeader.ofCounts literalCounts distanceCounts
    header.IsSound ∧ (Fits header.literals ∧ ∀ symbol : Nat, literalCounts[symbol]! ≠ 0 → header.literals[symbol]!.toNat ≠ 0) ∧
      Fits header.distances ∧ ∀ symbol : Nat, distanceCounts[symbol]! ≠ 0 → header.distances[symbol]!.toNat ≠ 0 := by
  obtain ⟨inside, fits, used⟩ := fits_dropped (frequencies := literalCounts) (least := 257) (by omega) (by omega) (by omega)
  obtain ⟨inside', fits', used'⟩ := fits_dropped (frequencies := distanceCounts) (least := 1) (by omega) (by omega) (by omega)
  rw [size] at inside
  rw [size'] at inside'
  refine ⟨?_, ⟨fits, used⟩, fits', used'⟩
  unfold DynamicHeader.ofCounts
  dsimp only
  generalize dropTrailingZeros (lengthsFor literalCounts maxCodeLength) 257 = literals at *
  generalize dropTrailingZeros (lengthsFor distanceCounts maxCodeLength) 1 = distances at *
  have lead := lead_lengthSteps (lengths := (literals ++ distances).toList) (fun length here => by
    rw [Array.mem_toList_iff, Array.mem_append] at here
    exact here.elim (le_of_mem fits) (le_of_mem fits')) #[]
  rw [Array.empty_append, Array.toArray_toList] at lead
  generalize lengthSteps (literals ++ distances).toList = steps at *
  obtain ⟨many, -, occurs⟩ := counted LengthStep.symbol steps (.replicate 19 0)
  rw [Array.size_replicate] at many occurs
  generalize steps.foldl (fun (counts : Array Nat) step => counts.modify step.symbol (· + 1)) (.replicate 19 0) = counts at *
  have suit : Suit counts 7 (lengthsFor counts 7) := suit_lengthsFor (by omega) (by omega) (by decide) (by decide) (by rw [many]; decide)
  have stepFits : Fits (lengthsFor counts 7) :=
    ⟨by rw [suit.size, many]; decide, fun symbol => Nat.le_trans (suit.short symbol) (by decide), fun length some _ => suit.beside length some⟩
  exact {
    literals := inside
    distances := inside'
    lead
    size := suit.size.trans many
    short := fun symbol => Nat.lt_succ_of_le (suit.short symbol)
    coded := fun step here => isCode_codesFor stepFits (suit.used _ (occurs step here (lead.few step here)))
    listed := rfl }

end Pdf.Flate
