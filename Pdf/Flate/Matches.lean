import Pdf.Flate.Tokens

/-! The tokens that are found for some data stand for it. Which copies the packer tries does not matter here: each of them is compared with
what is there. -/

namespace Pdf.Flate

/-! ## Machine words -/

theorem toNat_toUSize {n : Nat} (small : n < USize.size) : n.toUSize.toNat = n := Nat.mod_eq_of_lt small

theorem toNat_add_one {n : USize} (small : n.toNat + 1 < USize.size) : (n + 1).toNat = n.toNat + 1 := by
  rw [USize.toNat_add, show (1 : USize).toNat = 1 by simp]
  exact Nat.mod_eq_of_lt small

theorem quickGet_eq {data : ByteArray} (small : data.size < USize.size) (index : USize) : quickGet data index = data[index.toNat]! := by
  have size : data.usize.toNat = data.size := toNat_toUSize small
  unfold quickGet
  split
  · next inside =>
    rw [USize.lt_iff_toNat_lt, size] at inside
    rw [getElem!_pos data _ inside]
    rfl
  · next outside =>
    rw [USize.lt_iff_toNat_lt, size] at outside
    exact (getElem!_neg data _ outside).symm

/-! ## Finding copies -/

theorem matchLength_spec {data : ByteArray} (small : data.size < USize.size) {first second count : USize} {limit : Nat}
    (before : first.toNat ≤ second.toNat) (inside : second.toNat + limit ≤ data.size) (few : count.toNat + limit < USize.size) :
    ∃ more, (matchLength data first second count limit).toNat = count.toNat + more ∧ more ≤ limit ∧
      ∀ i, i < more → data[second.toNat + i]! = data[first.toNat + i]! := by
  induction limit generalizing first second count with
  | zero => exact ⟨0, rfl, Nat.le_refl _, fun _ less => absurd less (Nat.not_lt_zero _)⟩
  | succ limit ih =>
    rw [matchLength]
    split
    · next same =>
      rw [beq_iff_eq, quickGet_eq small, quickGet_eq small] at same
      have first_succ := toNat_add_one (n := first) (by omega)
      have second_succ := toNat_add_one (n := second) (by omega)
      have count_succ := toNat_add_one (n := count) (by omega)
      obtain ⟨more, all, most, same'⟩ := ih (first := first + 1) (second := second + 1) (count := count + 1) (by omega) (by omega) (by omega)
      refine ⟨more + 1, by omega, by omega, fun i less => ?_⟩
      cases i with
      | zero => exact same.symm
      | succ i =>
        have := same' i (by omega)
        rwa [first_succ, second_succ, Nat.add_right_comm, Nat.add_right_comm _ 1 i] at this
    · exact ⟨0, rfl, Nat.zero_le _, fun _ less => absurd less (Nat.not_lt_zero _)⟩

theorem toNat_copy {length distance : USize} (short : length.toNat < 512) (near : distance.toNat < 2 ^ 23) :
    (Token.copy length distance).raw.toNat = length.toNat + 2 ^ 9 * distance.toNat := by
  have small : length.toUInt32.toNat = length.toNat := by
    rw [USize.toNat_toUInt32]
    omega
  have small' : distance.toUInt32.toNat = distance.toNat := by
    rw [USize.toNat_toUInt32]
    omega
  rw [Token.copy, UInt32.toNat_or, UInt32.toNat_shiftLeft, small, small', show (9 : UInt32).toNat % 32 = 9 from rfl,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, or_shiftLeft short]

theorem Token.length_eq (token : Token) : token.length = token.raw.toNat % 512 := by
  rw [Token.length, UInt32.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 9

theorem Token.distance_eq (token : Token) : token.distance = token.raw.toNat / 512 := by
  rw [Token.distance, UInt32.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow _ 9

/-- A copy that is long enough repeats what stands at `position`. -/
structure Token.Matches (token : Token) (data : ByteArray) (position : Nat) : Prop where
  longest : token.length ≤ 258
  near : 1 ≤ token.distance
  far : token.distance ≤ 32768
  enough : token.distance ≤ position
  inside : position + token.length ≤ data.size
  same : ∀ i, i < token.length → data[position + i]! = data[position - token.distance + i]!

/-- A copy that is long enough repeats what stands at `position`. -/
def Token.IsGood (token : Token) (data : ByteArray) (position : Nat) : Prop := shortestCopy ≤ token.length → token.Matches data position

theorem isGood_copy {length distance : USize} {data : ByteArray} {position : Nat} (short : length.toNat ≤ 258) (near : 1 ≤ distance.toNat)
    (far : distance.toNat ≤ 32768) (enough : distance.toNat ≤ position) (inside : position + length.toNat ≤ data.size)
    (same : ∀ i, i < length.toNat → data[position + i]! = data[position - distance.toNat + i]!) :
    (Token.copy length distance).IsGood data position := by
  have all := toNat_copy (length := length) (distance := distance) (by omega) (by omega)
  have one : (Token.copy length distance).length = length.toNat := by rw [Token.length_eq, all]; omega
  have other : (Token.copy length distance).distance = distance.toNat := by rw [Token.distance_eq, all]; omega
  intro _
  constructor <;> simp only [one, other] <;> assumption

theorem isGood_longestMatch {data : ByteArray} (small : data.size < USize.size) {previous : Array Nat} {position : USize} {limit : Nat}
    (short : limit ≤ 258) (inside : position.toNat + limit ≤ data.size) (nice candidate best distance : USize) (chain : Nat)
    (good : (Token.copy best distance).IsGood data position.toNat) :
    (longestMatch data previous position limit nice candidate best distance chain).IsGood data position.toNat := by
  induction chain generalizing candidate best distance with
  | zero => exact good
  | succ chain ih =>
    rw [longestMatch]
    split
    · exact good
    · next possible =>
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at possible
      obtain ⟨⟨some, before⟩, near⟩ := possible
      rw [gt_iff_lt, USize.lt_iff_toNat_lt] at before
      rw [USize.le_iff_toNat_le, USize.toNat_add] at near
      rw [← USize.toNat_inj, USize.toNat_zero] at some
      have window : windowSize.toUSize.toNat = 32768 := toNat_toUSize (by rcases USize.size_eq with size | size <;> rw [size] <;> decide)
      have size : 2 ^ System.Platform.numBits = USize.size := rfl
      rw [window, size] at near
      have large : 32768 < USize.size := by rcases USize.size_eq with size | size <;> rw [size] <;> decide
      have bounded := position.toNat_lt_size
      replace near : position.toNat < candidate.toNat + 32768 := by
        by_cases fits : candidate.toNat + 32768 < USize.size
        · rw [Nat.mod_eq_of_lt fits] at near
          omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at near
          omega
      have one : (1 : USize).toNat = 1 := by simp
      have earlier : (candidate - 1).toNat = candidate.toNat - 1 := by
        rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, one]; omega), one]
      have back : (position - (candidate - 1)).toNat = position.toNat - (candidate.toNat - 1) := by
        rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, earlier]; omega), earlier]
      dsimp only
      generalize same : (if (quickGet data (candidate - 1 + best) == quickGet data (position + best)) = true
        then matchLength data (candidate - 1) position 0 limit else 0) = found
      have good' : (Token.copy found (position - (candidate - 1))).IsGood data position.toNat := by
        have : found.toNat ≤ limit ∧ ∀ i, i < found.toNat → data[position.toNat + i]! = data[(candidate - 1).toNat + i]! := by
          rw [← same]
          split
          · obtain ⟨more, all, most, same⟩ := matchLength_spec small (first := candidate - 1) (second := position) (count := 0) (limit := limit)
              (by omega) inside (by rw [USize.toNat_zero]; omega)
            rw [USize.toNat_zero, Nat.zero_add] at all
            rw [all]
            exact ⟨most, same⟩
          · exact ⟨Nat.zero_le _, fun _ less => absurd less (Nat.not_lt_zero _)⟩
        refine isGood_copy (by omega) (by omega) (by omega) (by omega) (by omega) fun i less => ?_
        rw [this.2 i less]
        congr 1
        omega
      split
      · split
        · exact good'
        · exact ih _ _ _ good'
      · exact ih _ _ _ good

theorem isGood_find {data : ByteArray} (small : data.size < USize.size) (matcher : Matcher) (effort : Effort) (position : Nat) :
    (matcher.find effort data position).IsGood data position := by
  have none {length : USize} (short : length.toNat < 3) : (Token.copy length 0).IsGood data position := by
    intro long
    rw [Token.length_eq, toNat_copy (by omega) (by simp)] at long
    simp only [shortestCopy, USize.toNat_zero] at long
    omega
  unfold Matcher.find
  split
  · have place : position.toUSize.toNat = position := toNat_toUSize (by omega)
    have := isGood_longestMatch small (previous := matcher.previous) (position := position.toUSize)
      (limit := min longestCopy (data.size - position)) (Nat.min_le_left _ _) (by rw [place]; omega)
      (min effort.nice (min longestCopy (data.size - position))).toUSize
      (quickItem matcher.heads (Matcher.slot matcher.heads data position.toUSize)) 2 0 effort.chain
      (by rw [place]; exact none (by simp))
    rwa [place] at this
  · exact none (by simp)

/-! ## All tokens -/

theorem extract_succ {data : ByteArray} {position : Nat} (inside : position < data.size) :
    data.extract 0 (position + 1) = (data.extract 0 position).push data[position]! := by
  refine ext_getElem! (by rw [ByteArray.size_push, ByteArray.size_extract, ByteArray.size_extract]; omega) fun i less => ?_
  rw [ByteArray.size_extract] at less
  rw [ByteArray.getElem!_push, getElem!_extract _ (by omega), ByteArray.size_extract, Nat.zero_add]
  split
  · next last => rw [show i = position by omega]
  · next other => rw [getElem!_extract _ (by omega), Nat.zero_add]

theorem literal_spec {data : ByteArray} {position : Nat} (before : ByteArray) (inside : position < data.size) (size : Nat) :
    (Token.literal (data.get! position)).IsSound size ∧
      (Token.literal (data.get! position)).addTo (before ++ data.extract 0 position) = before ++ data.extract 0 (position + 1) := by
  have value : (Token.literal (data.get! position)).raw.toNat = (data.get! position).toNat := UInt8.toNat_toUInt32 _
  have small := (data.get! position).toNat_lt
  have literal : (Token.literal (data.get! position)).isLiteral = true := by
    rw [Token.isLiteral, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, value, show (512 : UInt32).toNat = 512 from rfl]
    omega
  constructor
  · rw [Token.IsSound, ite_eq_left literal, value]
    exact small
  · rw [Token.addTo, ite_eq_left literal, extract_succ inside, ByteArray.append_push, ← get!_eq]
    congr 1
    simp [← UInt8.toNat_inj, value]

theorem Token.Matches.spec {token : Token} {data : ByteArray} {position : Nat} (known : token.Matches data position)
    (long : 3 ≤ token.length) (before : ByteArray) :
    token.IsSound (before ++ data.extract 0 position).size ∧
      token.addTo (before ++ data.extract 0 position) = before ++ data.extract 0 (position + token.length) := by
  obtain ⟨longest, near, far, enough, inside, same⟩ := known
  have copy : ¬ token.isLiteral = true := by
    rw [Token.isLiteral, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, show (512 : UInt32).toNat = 512 from rfl]
    rw [Token.distance_eq] at near
    omega
  have size : (before ++ data.extract 0 position).size = before.size + position := by
    rw [ByteArray.size_append, ByteArray.size_extract]
    omega
  constructor
  · rw [Token.IsSound, ite_eq_right copy, size]
    omega
  · rw [Token.addTo, ite_eq_right copy]
    refine (repeats_copyBack _ (by omega)).unique ⟨?_, fun i less => ?_, fun i less => ?_⟩ (by omega)
    · rw [size, ByteArray.size_append, ByteArray.size_extract]
      omega
    · rw [size] at less
      rw [getElem!_append, getElem!_append]
      split
      · rfl
      · rw [getElem!_extract _ (by omega), getElem!_extract _ (by omega)]
    · rw [size, getElem!_append, getElem!_append, ite_eq_right (by omega), ite_eq_right (by omega), getElem!_extract _ (by omega),
        getElem!_extract _ (by omega), show 0 + (before.size + position + i - before.size) = position + i by omega, same i less]
      congr 1
      omega

/-- What `tokenize` gives, if it began at `position`. -/
structure Tokenized (data before out : ByteArray) (stop position room : Nat) (last : Nat × Token × Matcher × Array Token) : Prop where
  onward : position ≤ last.1
  inside : last.1 ≤ data.size
  good : last.2.1.IsGood data last.1
  stand : Stand (before ++ data.extract 0 last.1) last.2.2.2.toList out
  few : last.2.2.2.size ≤ room
  full : last.1 < stop → last.2.2.2.size = room

theorem tokenize_spec {effort : Effort} {data before out : ByteArray} {stop position room : Nat} {found : Token} {matcher : Matcher}
    {tokens : Array Token} (small : data.size < USize.size) (inside : stop ≤ data.size) (within : position ≤ data.size)
    (good : found.IsGood data position) (stand : Stand (before ++ data.extract 0 position) tokens.toList out) (few : tokens.size ≤ room) :
    Tokenized data before out stop position room (tokenize effort data stop position found matcher tokens room) := by
  have literal {position : Nat} {tokens : Array Token} (stand : Stand (before ++ data.extract 0 position) tokens.toList out)
      (inside : position < data.size) :
      Stand (before ++ data.extract 0 (position + 1)) (tokens.push (.literal (data.get! position))).toList out := by
    obtain ⟨sound, same⟩ := literal_spec before inside (before ++ data.extract 0 position).size
    rw [Array.toList_push]
    exact stand.append ⟨sound, same⟩
  have copy {position : Nat} {tokens : Array Token} {found : Token} (stand : Stand (before ++ data.extract 0 position) tokens.toList out)
      (known : found.Matches data position) (long : 3 ≤ found.length) :
      Stand (before ++ data.extract 0 (position + found.length)) (tokens.push found).toList out := by
    rw [Array.toList_push]
    exact stand.append (known.spec long before)
  fun_induction tokenize effort data stop position found matcher tokens room with
  | case1 position found matcher tokens more new short next ih | case2 position found matcher tokens more new _ _ next matcher _ ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at more
    have := ih (by omega) (isGood_find small _ effort _) (literal stand (by omega)) (by rw [Array.size_push]; omega)
    exact { this with onward := Nat.le_trans (Nat.le_add_right _ 1) this.onward }
  | case3 position found matcher tokens more long _ next matcher _ matcher' position' next' ih
  | case4 position found matcher tokens more long _ matcher' position' next' ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at more
    have known := good (Nat.le_of_not_lt long)
    have := ih known.inside (isGood_find small _ effort _) (copy stand known (Nat.le_of_not_lt long)) (by rw [Array.size_push]; omega)
    exact { this with onward := Nat.le_trans (Nat.le_add_right _ _) this.onward }
  | case5 position found matcher tokens more =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at more
    exact ⟨Nat.le_refl _, within, good, stand, few, fun less => by dsimp only at less ⊢; omega⟩

end Pdf.Flate
