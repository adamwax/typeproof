import Pdf.Deflate

/-!
A stream of bits as one number, whose lowest bit comes first. What `BitWriter` writes is added at the top of such a number, and
`peek` cuts a piece out of it.
-/

namespace Pdf.Flate

/-- Bytes as one number, the first of them lowest. -/
def numberOf (data : ByteArray) : Nat :=
  data.data.toList.foldr (fun byte rest => byte.toNat + 256 * rest) 0

/-- The `count` bits from `position` on. Past the end, they are zero. -/
def bitsAt (data : ByteArray) (position count : Nat) : Nat :=
  numberOf data / 2 ^ position % 2 ^ count

private theorem foldr_bytes (bytes : List UInt8) (rest : Nat) :
    bytes.foldr (fun byte rest => byte.toNat + 256 * rest) rest =
      bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0 + 256 ^ bytes.length * rest := by
  induction bytes with
  | nil => simp
  | cons byte bytes ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    rw [ih, Nat.mul_add, Nat.mul_comm _ 256, Nat.mul_assoc, Nat.add_assoc]

theorem numberOf_append (one other : ByteArray) :
    numberOf (one ++ other) = numberOf one + 256 ^ one.size * numberOf other := by
  simp only [numberOf, ByteArray.data_append, Array.toList_append, List.foldr_append]
  rw [foldr_bytes, Array.length_toList, ByteArray.size_data]

theorem numberOf_push (data : ByteArray) (byte : UInt8) :
    numberOf (data.push byte) = numberOf data + 256 ^ data.size * byte.toNat := by
  rw [← ByteArray.append_toByteArray_singleton, numberOf_append]
  simp [numberOf]

theorem numberOf_lt (data : ByteArray) : numberOf data < 256 ^ data.size := by
  have go (bytes : List UInt8) :
      bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0 < 256 ^ bytes.length := by
    induction bytes with
    | nil => simp
    | cons byte bytes ih =>
      have := byte.toNat_lt
      simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
      omega
  simpa [numberOf] using go data.data.toList

theorem numberOf_div (data : ByteArray) (start : Nat) :
    numberOf data / 256 ^ start = (data[start]?.getD 0).toNat + 256 * (numberOf data / 256 ^ (start + 1)) := by
  have go (bytes : List UInt8) (start : Nat) :
      bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0 / 256 ^ start % 256 = (bytes[start]?.getD 0).toNat := by
    induction bytes generalizing start with
    | nil => simp
    | cons byte bytes ih =>
      have := byte.toNat_lt
      cases start with
      | zero => simp
      | succ start =>
        rw [List.foldr_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul, List.getElem?_cons_succ, ← ih,
          show ∀ rest, (byte.toNat + 256 * rest) / 256 = rest by omega]
  have here : (data[start]?.getD 0).toNat = numberOf data / 256 ^ start % 256 := by
    rw [numberOf, go]
    by_cases h : start < data.size <;> simp [ByteArray.getElem_eq_getElem_data, h]
  rw [here, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-! ## Reading -/

theorem or_shiftLeft {low high count : Nat} (small : low < 2 ^ count) : low ||| high <<< count = low + 2 ^ count * high := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

theorem toNat_lowBits {bits : UInt32} {count : UInt8} (small : count.toNat < 32) :
    (lowBits bits count).toNat = bits.toNat % 2 ^ count.toNat := by
  have : (1 <<< count.toUInt32 : UInt32).toNat = 2 ^ count.toNat := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq, UInt32.toNat_one, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) small)]
  have positive : 0 < 2 ^ count.toNat := Nat.two_pow_pos _
  rw [lowBits, UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, this]; exact positive), this,
    UInt32.toNat_one, Nat.and_two_pow_sub_one_eq_mod]

/-- Four bytes as one number. -/
private theorem toNat_bytes (one two three four : UInt8) :
    (one.toUInt32 ||| two.toUInt32 <<< 8 ||| three.toUInt32 <<< 16 ||| four.toUInt32 <<< 24).toNat =
      one.toNat + 256 * (two.toNat + 256 * (three.toNat + 256 * four.toNat)) := by
  have := one.toNat_lt; have := two.toNat_lt; have := three.toNat_lt; have := four.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq two.toNat 8, or_shiftLeft (by omega), ← Nat.shiftLeft_eq three.toNat 16, or_shiftLeft (by omega),
    ← Nat.shiftLeft_eq four.toNat 24, or_shiftLeft (by omega)]
  omega

private theorem peek_eq (data : ByteArray) (position : Nat) :
    peek data position =
      ((data[position / 8]?.getD 0).toUInt32 ||| (data[position / 8 + 1]?.getD 0).toUInt32 <<< 8 |||
        (data[position / 8 + 2]?.getD 0).toUInt32 <<< 16 ||| (data[position / 8 + 3]?.getD 0).toUInt32 <<< 24) >>>
          (position % 8).toUInt32 := by
  have shift : position &&& 7 = position % 8 := Nat.and_two_pow_sub_one_eq_mod position 3
  have index : position >>> 3 = position / 8 := Nat.shiftRight_eq_div_pow position 3
  have byte (i : Nat) : (if h : i < data.size then data[i].toUInt32 else 0) = (data[i]?.getD 0).toUInt32 := by
    split <;> simp_all
  simp only [peek, shift, index, byte]
  split
  · next inside =>
    simp [show position / 8 < data.size by omega, show position / 8 + 1 < data.size by omega,
      show position / 8 + 2 < data.size by omega, inside]
  · next outside => simp [show data[position / 8 + 3]? = none by simp; omega]

/-- What `peek` returns are at least 25 bits. -/
theorem toNat_peek (data : ByteArray) (position : Nat) {count : Nat} (small : count ≤ 25) :
    (peek data position).toNat % 2 ^ count = bitsAt data position count := by
  have less : position % 8 < 8 := Nat.mod_lt _ (by decide)
  have shift : (position % 8).toUInt32.toNat % 32 = position % 8 := by simp; omega
  rw [peek_eq, UInt32.toNat_shiftRight, toNat_bytes, shift, Nat.shiftRight_eq_div_pow, bitsAt]
  have split : 2 ^ position = 256 ^ (position / 8) * 2 ^ (position % 8) := by
    rw [show 256 = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [split, ← Nat.div_div_eq_div_mul, numberOf_div, numberOf_div, numberOf_div, numberOf_div]
  generalize numberOf data / 256 ^ (position / 8 + 1 + 1 + 1 + 1) = rest
  generalize position % 8 = offset at *
  have : 256 * (256 * (256 * (256 * rest))) = 2 ^ offset * (2 ^ count * (2 ^ (32 - offset - count) * rest)) := by
    simp only [← Nat.mul_assoc, ← Nat.pow_add]
    rw [show offset + (count + (32 - offset - count)) = 32 by omega]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  simp only [Nat.mul_add, ← Nat.add_assoc, this]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

/-- What follows a piece can be read after it. -/
theorem bitsAt_add (data : ByteArray) (position one other : Nat) :
    bitsAt data position (one + other) = bitsAt data position one + 2 ^ one * bitsAt data (position + one) other := by
  rw [bitsAt, Nat.pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, bitsAt, bitsAt]

/-! ## Writing -/

namespace BitWriter

/-- Everything that was written as one number. -/
def number (writer : BitWriter) : Nat :=
  numberOf writer.bytes + 256 ^ writer.bytes.size * writer.pending.toNat

/-- How many bits were written. -/
def length (writer : BitWriter) : Nat := 8 * writer.bytes.size + writer.count.toNat

/-- Less than a byte waits, and nothing stands above it. -/
structure IsSound (writer : BitWriter) : Prop where
  few : writer.count.toNat < 8
  clean : writer.pending.toNat < 2 ^ writer.count.toNat

theorem flush_spec (bytes : ByteArray) (pending count : UInt64) (clean : pending.toNat < 2 ^ count.toNat) :
    (flush bytes pending count).IsSound ∧
      (flush bytes pending count).number = numberOf bytes + 256 ^ bytes.size * pending.toNat ∧
      (flush bytes pending count).length = 8 * bytes.size + count.toNat := by
  fun_induction flush bytes pending count with
  | case1 bytes pending count many ih =>
    have less : (count - 8).toNat = count.toNat - 8 := UInt64.toNat_sub_of_le _ _ many
    have many : 8 ≤ count.toNat := UInt64.le_iff_toNat_le.1 many
    have half : (pending >>> 8).toNat = pending.toNat / 256 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have low : pending.toUInt8.toNat = pending.toNat % 256 := by simp
    have bound : 2 ^ count.toNat = 2 ^ (count.toNat - 8) * 256 := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add, Nat.sub_add_cancel many]
    obtain ⟨sound, number, length⟩ := ih (by rw [half, less]; omega)
    refine ⟨sound, ?_, ?_⟩
    · rw [number, numberOf_push, half, low, ByteArray.size_push, Nat.pow_succ, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add,
        Nat.mod_add_div]
    · rw [length, less, ByteArray.size_push]
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  | case2 bytes pending count few =>
    exact ⟨⟨Nat.lt_of_not_le fun many => few (UInt64.le_iff_toNat_le.2 many), clean⟩, rfl, rfl⟩

theorem put_spec {writer : BitWriter} (sound : writer.IsSound) {bits count : UInt64} (small : count.toNat ≤ 56)
    (clean : bits.toNat < 2 ^ count.toNat) :
    (writer.put bits count).IsSound ∧ (writer.put bits count).number = writer.number + 2 ^ writer.length * bits.toNat ∧
      (writer.put bits count).length = writer.length + count.toNat := by
  obtain ⟨few, clean'⟩ := sound
  have total : (writer.count + count).toNat = writer.count.toNat + count.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have fits : 2 ^ writer.count.toNat * bits.toNat < 2 ^ (writer.count.toNat + count.toNat) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left clean (Nat.two_pow_pos _)
  have most : 2 ^ (writer.count.toNat + count.toNat) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have joined : (writer.pending ||| bits <<< writer.count).toNat = writer.pending.toNat + 2 ^ writer.count.toNat * bits.toNat := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (a := writer.count.toNat) (by omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq, Nat.mul_comm]; omega), or_shiftLeft clean']
  have fits' : writer.pending.toNat + 2 ^ writer.count.toNat * bits.toNat < 2 ^ (writer.count.toNat + count.toNat) := by
    rw [Nat.pow_add]
    calc
      _ < 2 ^ writer.count.toNat * (bits.toNat + 1) := by rw [Nat.mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ clean
  obtain ⟨sound, number, length⟩ := flush_spec writer.bytes (writer.pending ||| bits <<< writer.count) (writer.count + count)
    (by rw [joined, total]; exact fits')
  refine ⟨sound, ?_, ?_⟩
  · rw [put, number, joined, BitWriter.number, BitWriter.length, Nat.mul_add, Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc,
      Nat.add_assoc]
  · rw [put, length, total, BitWriter.length, Nat.add_assoc]

theorem number_lt {writer : BitWriter} (sound : writer.IsSound) : writer.number < 2 ^ writer.length := by
  have bytes := numberOf_lt writer.bytes
  have clean := sound.clean
  rw [number, length, Nat.pow_add, Nat.pow_mul, show 2 ^ 8 = 256 from rfl]
  calc
    _ < 256 ^ writer.bytes.size + 256 ^ writer.bytes.size * writer.pending.toNat := Nat.add_lt_add_right bytes _
    _ = 256 ^ writer.bytes.size * (writer.pending.toNat + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ clean

/-- Everything that was written is at the start of `data`. -/
structure IsIn (writer : BitWriter) (data : ByteArray) : Prop where
  inside : writer.length ≤ 8 * data.size
  same : numberOf data % 2 ^ writer.length = writer.number

/-- What was written last can be read, and what was written before is there too. -/
theorem IsIn.of_put {writer : BitWriter} {bits count : UInt64} {data : ByteArray} (isIn : (writer.put bits count).IsIn data)
    (sound : writer.IsSound) (small : count.toNat ≤ 56) (clean : bits.toNat < 2 ^ count.toNat) :
    writer.IsIn data ∧ bitsAt data writer.length count.toNat = bits.toNat ∧ writer.length + count.toNat ≤ 8 * data.size := by
  obtain ⟨-, number, length⟩ := put_spec sound small clean
  obtain ⟨inside, same⟩ := isIn
  have less := number_lt sound
  rw [number, length, Nat.pow_add, Nat.mod_mul] at same
  rw [length] at inside
  have low : numberOf data % 2 ^ writer.length = writer.number := by
    have := congrArg (· % 2 ^ writer.length) same
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_eq_of_lt less] using this
  refine ⟨⟨by omega, low⟩, ?_, inside⟩
  rw [low] at same
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel same)

end BitWriter

end Pdf.Flate
