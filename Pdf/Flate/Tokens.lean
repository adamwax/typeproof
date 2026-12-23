import Pdf.Flate.Codes
import Pdf.Flate.Copies
import Pdf.Flate.Ranges

/-! What is written for a token can be read again, and stands for the same bytes. -/

namespace Pdf.Flate

/-! ## Pieces of what was written at once -/

theorem bitsAt_split {data : ByteArray} {position one other low high : Nat} (all : bitsAt data position (one + other) = low + 2 ^ one * high)
    (small : low < 2 ^ one) : bitsAt data position one = low ∧ bitsAt data (position + one) other = high := by
  rw [bitsAt_add] at all
  have less : bitsAt data position one < 2 ^ one := Nat.mod_lt _ (Nat.two_pow_pos _)
  have low : bitsAt data position one = low := by
    have := congrArg (· % 2 ^ one) all
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt less, Nat.mod_eq_of_lt small] using this
  rw [low] at all
  exact ⟨low, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel all)⟩

/-- Two pieces that are written at once. -/
theorem toNat_join {low high count : UInt64} {width : Nat} (small : low.toNat < 2 ^ count.toNat) (small' : high.toNat < 2 ^ width)
    (fits : count.toNat + width < 64) :
    (low ||| high <<< count).toNat = low.toNat + 2 ^ count.toNat * high.toNat ∧
      low.toNat + 2 ^ count.toNat * high.toNat < 2 ^ (count.toNat + width) := by
  have bound : 2 ^ count.toNat * high.toNat + 2 ^ count.toNat ≤ 2 ^ (count.toNat + width) := by
    rw [Nat.pow_add, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ small'
  have most : 2 ^ (count.toNat + width) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (a := count.toNat) (by omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq, Nat.mul_comm]; omega), or_shiftLeft small]

/-- What `find` answers, taken apart. -/
theorem entry_spec {symbol length : Nat} (few : symbol < 4096) (short : length < 16) :
    ((symbol.toUInt16 <<< 4 ||| length.toUInt16) &&& 15).toNat = length ∧ (symbol.toUInt16 <<< 4 ||| length.toUInt16) >>> 4 = symbol.toUInt16 := by
  have small : length.toUInt16.toNat = length := by simp; omega
  have small' : symbol.toUInt16.toNat = symbol := by simp; omega
  have all : (symbol.toUInt16 <<< 4 ||| length.toUInt16).toNat = length + 2 ^ 4 * symbol := by
    rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, show (4 : UInt16).toNat % 16 = 4 from rfl, small, small',
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, or_shiftLeft short]
  constructor
  · rw [UInt16.toNat_and, all, show (15 : UInt16).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [← UInt16.toNat_inj, UInt16.toNat_shiftRight, all, show (4 : UInt16).toNat % 16 = 4 from rfl, Nat.shiftRight_eq_div_pow, small']
    omega

theorem length_lt (code : UInt32) : (code &&& 15).toNat < 16 := by
  rw [UInt32.toNat_and]
  exact Nat.lt_succ_of_le Nat.and_le_right

/-- Reading a code gives the symbol that it stands for, and how long it is. -/
theorem IsCode.read {code : UInt32} {find : UInt32 → UInt16} {symbol : Nat} (isCode : IsCode code find symbol) (few : symbol < 4096)
    {data : ByteArray} {position : Nat} (here : bitsAt data position (code &&& 15).toNat = (code >>> 4).toNat) :
    (find (peek data position) &&& 15).toNat = (code &&& 15).toNat ∧ find (peek data position) >>> 4 = symbol.toUInt16 := by
  have short := length_lt code
  rw [isCode.found (peek data position) ((toNat_peek data position (by omega)).trans here)]
  exact entry_spec few short

/-- The bits after a code. -/
theorem toNat_lowBits_peek (data : ByteArray) (position : Nat) {length : Nat} {extra : UInt8} (small : length + extra.toNat ≤ 25) :
    (lowBits (peek data position >>> length.toUInt32) extra).toNat = bitsAt data (position + length) extra.toNat := by
  have value : length.toUInt32.toNat % 32 = length := by simp; omega
  have := toNat_peek data position small
  rw [toNat_lowBits (by omega), UInt32.toNat_shiftRight, value, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← Nat.pow_add, this,
    bitsAt_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (show bitsAt data position length < 2 ^ length from Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add]

/-! ## Tokens -/

/-- The bytes after a token, if `out` are those before it. -/
def Token.addTo (out : ByteArray) (token : Token) : ByteArray :=
  if token.isLiteral then out.push token.raw.toUInt8 else copyBack out (out.size - token.distance) token.length

/-- Tokens that can be written after `size` bytes. -/
def Token.IsSound (token : Token) (size : Nat) : Prop :=
  if token.isLiteral then token.raw.toNat < 256
  else (3 ≤ token.length ∧ token.length ≤ 258) ∧ (1 ≤ token.distance ∧ token.distance ≤ 32768) ∧ token.distance ≤ size

/-- There are codes for a token, and the reader knows them. -/
def Token.IsCoded (literals distances : Array UInt32) (find find' : UInt32 → UInt16) (token : Token) : Prop :=
  if token.isLiteral then IsCode literals[token.raw.toNat]! find token.raw.toNat
  else IsCode literals[257 + lengthRange token.length]! find (257 + lengthRange token.length) ∧
    IsCode distances[distanceRange token.distance]! find' (distanceRange token.distance)

theorem symbols_token {literals distances : Array UInt32} {literals' distances' : Decoder} {token : Token} {out data : ByteArray}
    {writer : BitWriter} {most : Nat} (sound : writer.IsSound) (token_sound : token.IsSound out.size)
    (coded : token.IsCoded literals distances literals'.find distances'.find) (few : out.size ≤ most) :
    (putToken literals distances writer token).IsSound ∧ ((putToken literals distances writer token).IsIn data →
      writer.IsIn data ∧ symbols literals' distances' data (data.size * 8) most writer.length out =
        symbols literals' distances' data (data.size * 8) most (putToken literals distances writer token).length (token.addTo out)) := by
  unfold putToken Token.addTo
  unfold Token.IsSound at token_sound
  unfold Token.IsCoded at coded
  split
  · next literal =>
    rw [ite_eq_left literal] at token_sound coded
    generalize literals[token.raw.toNat]! = code at coded
    have short := length_lt code
    have count : (code &&& 15).toUInt64.toNat = (code &&& 15).toNat := UInt32.toNat_toUInt64 _
    have bits : (code >>> 4).toUInt64.toNat = (code >>> 4).toNat := UInt32.toNat_toUInt64 _
    have clean : (code >>> 4).toUInt64.toNat < 2 ^ (code &&& 15).toUInt64.toNat := by rw [count, bits]; exact coded.clean
    obtain ⟨sound', -, length⟩ := BitWriter.put_spec sound (by omega) clean
    refine ⟨sound', fun isIn => ?_⟩
    obtain ⟨before, here, inside⟩ := isIn.of_put sound (by omega) clean
    rw [count, bits] at here
    rw [count] at inside length
    refine ⟨before, ?_⟩
    obtain ⟨read, read'⟩ := coded.read (by omega) here
    rw [symbols]
    simp only [read, read']
    have small : token.raw.toNat.toUInt16 < 256 := by
      rw [UInt16.lt_iff_toNat_lt, show (256 : UInt16).toNat = 256 from rfl]
      simp
      omega
    have same : token.raw.toNat.toUInt16.toUInt8 = token.raw.toUInt8 := by simp
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left coded.some, ite_eq_left small, same, length]
  · next copy =>
    rw [ite_eq_right copy] at token_sound coded
    obtain ⟨⟨least, longest⟩, ⟨near, far⟩, enough⟩ := token_sound
    obtain ⟨coded, coded'⟩ := coded
    obtain ⟨inside, base, extra⟩ := lengthRange_spec least longest
    obtain ⟨inside', base', extra'⟩ := distanceRange_spec near far
    dsimp only
    generalize lengthRange token.length = range at *
    generalize distanceRange token.distance = range' at *
    have few := (show ∀ range, range < 29 → lengthExtra[range]!.toNat ≤ 5 by decide) range (by omega)
    have few' := (show ∀ range, range < 30 → distanceExtra[range]!.toNat ≤ 13 by decide) range' (by omega)
    generalize same : lengthExtra[range]! = width at *
    generalize same' : distanceExtra[range']! = width' at *
    generalize literals[257 + range]! = code at coded
    generalize distances[range']! = code' at coded'
    have short := length_lt code
    have short' := length_lt code'
    obtain ⟨more, all⟩ := Nat.exists_eq_add_of_le base
    obtain ⟨more', all'⟩ := Nat.exists_eq_add_of_le base'
    rw [all, Nat.add_sub_cancel_left] at extra ⊢
    rw [all', Nat.add_sub_cancel_left] at extra' ⊢
    have most : 2 ^ width.toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) few
    have most' : 2 ^ width'.toNat ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) few'
    have value : more.toUInt64.toNat = more := by simp; omega
    have value' : more'.toUInt64.toNat = more' := by simp; omega
    have wide (bits : UInt32) : bits.toUInt64.toNat = bits.toNat := UInt32.toNat_toUInt64 _
    have wide' (bits : UInt8) : bits.toUInt64.toNat = bits.toNat := UInt8.toNat_toUInt64 _
    obtain ⟨first, first_lt⟩ := toNat_join (low := (code >>> 4).toUInt64) (high := more.toUInt64) (count := (code &&& 15).toUInt64)
      (width := width.toNat) (by rw [wide, wide]; exact coded.clean) (by rw [value]; exact extra) (by rw [wide]; omega)
    obtain ⟨second, second_lt⟩ := toNat_join (low := (code' >>> 4).toUInt64) (high := more'.toUInt64) (count := (code' &&& 15).toUInt64)
      (width := width'.toNat) (by rw [wide, wide]; exact coded'.clean) (by rw [value']; exact extra') (by rw [wide]; omega)
    have count : ((code &&& 15).toUInt64 + width.toUInt64).toNat = (code &&& 15).toNat + width.toNat := by
      rw [UInt64.toNat_add, wide, wide']
      omega
    rw [← first, wide, ← count] at first_lt
    rw [← second, wide] at second_lt
    obtain ⟨both, both_lt⟩ := toNat_join first_lt second_lt (by omega)
    rw [wide, wide, value] at first
    rw [wide, wide, value'] at second
    rw [count] at both both_lt
    have count' : ((code &&& 15).toUInt64 + width.toUInt64 + (code' &&& 15).toUInt64 + width'.toUInt64).toNat =
        (code &&& 15).toNat + width.toNat + ((code' &&& 15).toNat + width'.toNat) := by
      rw [UInt64.toNat_add, UInt64.toNat_add, count, wide, wide']
      omega
    have clean := both ▸ count' ▸ both_lt
    obtain ⟨sound', -, length⟩ := BitWriter.put_spec sound (by rw [count']; omega) clean
    refine ⟨sound', fun isIn => ?_⟩
    obtain ⟨before, here, inside⟩ := isIn.of_put sound (by rw [count']; omega) clean
    rw [count', both] at here
    rw [count'] at inside length
    refine ⟨before, ?_⟩
    rw [count] at first_lt
    obtain ⟨here, here'⟩ := bitsAt_split here first_lt
    rw [first] at here
    rw [second] at here'
    obtain ⟨here, there⟩ := bitsAt_split here coded.clean
    obtain ⟨here', there'⟩ := bitsAt_split here' coded'.clean
    rw [← Nat.add_assoc] at here' there'
    obtain ⟨read, symbol⟩ := coded.read (by omega) here
    obtain ⟨read', symbol'⟩ := coded'.read (by omega) here'
    rw [symbols]
    simp only [read, symbol]
    have value : (257 + range).toUInt16.toNat = 257 + range := by simp; omega
    have index : ((257 + range).toUInt16 - 257).toNat = range := by
      rw [UInt16.toNat_sub_of_le _ _ (by rw [UInt16.le_iff_toNat_le, value]; exact Nat.le_add_right _ _), value]
      exact Nat.add_sub_cancel_left ..
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left coded.some,
      ite_eq_right (by rw [UInt16.lt_iff_toNat_lt, value, show (256 : UInt16).toNat = 256 from rfl]; omega),
      ite_eq_right (by rw [beq_iff_eq, ← UInt16.toNat_inj, value, show (256 : UInt16).toNat = 256 from rfl]; omega),
      ite_eq_right (by rw [gt_iff_lt, UInt16.lt_iff_toNat_lt, value, show (285 : UInt16).toNat = 285 from rfl]; omega)]
    have index' : range'.toUInt16.toNat = range' := by simp; omega
    simp only [index, same, read', symbol', index', same']
    have bytes : (lengthBase[range]!.toUInt32 + lowBits (peek data writer.length >>> (code &&& 15).toNat.toUInt32) width).toNat =
        lengthBase[range]!.toNat + more := by
      rw [UInt32.toNat_add, toNat_lowBits_peek _ _ (by omega), there, UInt16.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
    have back : (distanceBase[range']!.toUInt32 +
        lowBits (peek data (writer.length + (code &&& 15).toNat + width.toNat + (code' &&& 15).toNat)) width').toNat =
          distanceBase[range']!.toNat + more' := by
      rw [UInt32.toNat_add, toNat_lowBits (by omega), toNat_peek _ _ (by omega), there', UInt16.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
    have some := coded'.some
    rw [bytes, back, length, ite_eq_right (by rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Nat.add_assoc]

theorem size_addTo {token : Token} {out : ByteArray} (sound : token.IsSound out.size) : out.size ≤ (token.addTo out).size := by
  unfold Token.IsSound at sound
  unfold Token.addTo
  split
  · rw [ByteArray.size_push]
    exact Nat.le_succ _
  · next copy =>
    rw [ite_eq_right copy] at sound
    rw [(repeats_copyBack token.length (show out.size - token.distance < out.size by omega)).size]
    exact Nat.le_add_right _ _

/-- The tokens can be written one after the other after `out`, and they stand for the bytes that make it `all`. -/
def Stand (all : ByteArray) : (tokens : List Token) → (out : ByteArray) → Prop
  | [], out => out = all
  | token :: tokens, out => token.IsSound out.size ∧ Stand all tokens (token.addTo out)

theorem Stand.size_le {all out : ByteArray} {tokens : List Token} (stand : Stand all tokens out) : out.size ≤ all.size := by
  induction tokens generalizing out with
  | nil => exact Nat.le_of_eq (congrArg _ stand)
  | cons token tokens ih => exact Nat.le_trans (size_addTo stand.1) (ih stand.2)

theorem Stand.append {middle all out : ByteArray} {tokens more : List Token} (first : Stand middle tokens out) (rest : Stand all more middle) :
    Stand all (tokens ++ more) out := by
  induction tokens generalizing out with
  | nil => exact (show out = middle from first) ▸ rest
  | cons token tokens ih => exact ⟨first.1, ih first.2⟩

theorem symbols_tokens {literals distances : Array UInt32} {literals' distances' : Decoder} {tokens : List Token} {out all data : ByteArray}
    {writer : BitWriter} {most : Nat} (sound : writer.IsSound) (stand : Stand all tokens out)
    (coded : ∀ token ∈ tokens, token.IsCoded literals distances literals'.find distances'.find) (few : all.size ≤ most) :
    (tokens.foldl (putToken literals distances) writer).IsSound ∧ ((tokens.foldl (putToken literals distances) writer).IsIn data →
      writer.IsIn data ∧ symbols literals' distances' data (data.size * 8) most writer.length out =
        symbols literals' distances' data (data.size * 8) most (tokens.foldl (putToken literals distances) writer).length all) := by
  induction tokens generalizing writer out with
  | nil => exact ⟨sound, fun isIn => ⟨isIn, by rw [show out = all from stand]; rfl⟩⟩
  | cons token tokens ih =>
    have size := stand.size_le
    obtain ⟨first, stand⟩ := stand
    obtain ⟨sound, read⟩ := symbols_token (data := data) sound first (coded token List.mem_cons_self) (Nat.le_trans size few)
    obtain ⟨sound, read'⟩ := ih sound stand fun token here => coded token (List.mem_cons_of_mem _ here)
    refine ⟨sound, fun isIn => ?_⟩
    obtain ⟨isIn, same'⟩ := read' isIn
    obtain ⟨isIn, same⟩ := read isIn
    exact ⟨isIn, same.trans same'⟩

/-- The code that ends a block. -/
theorem symbols_end {code : UInt32} {literals' distances' : Decoder} {out data : ByteArray} {writer : BitWriter} {most : Nat}
    (sound : writer.IsSound) (coded : IsCode code literals'.find endOfBlock) (few : out.size ≤ most) :
    (writer.put (code >>> 4).toUInt64 (code &&& 15).toUInt64).IsSound ∧ ((writer.put (code >>> 4).toUInt64 (code &&& 15).toUInt64).IsIn data →
      writer.IsIn data ∧ symbols literals' distances' data (data.size * 8) most writer.length out =
        { out, result := .ok (writer.put (code >>> 4).toUInt64 (code &&& 15).toUInt64).length }) := by
  have short := length_lt code
  have count : (code &&& 15).toUInt64.toNat = (code &&& 15).toNat := UInt32.toNat_toUInt64 _
  have bits : (code >>> 4).toUInt64.toNat = (code >>> 4).toNat := UInt32.toNat_toUInt64 _
  have clean : (code >>> 4).toUInt64.toNat < 2 ^ (code &&& 15).toUInt64.toNat := by rw [count, bits]; exact coded.clean
  obtain ⟨sound', -, length⟩ := BitWriter.put_spec sound (by omega) clean
  refine ⟨sound', fun isIn => ?_⟩
  obtain ⟨before, here, inside⟩ := isIn.of_put sound (by omega) clean
  rw [count, bits] at here
  rw [count] at inside length
  refine ⟨before, ?_⟩
  obtain ⟨read, read'⟩ := coded.read (by decide) here
  rw [symbols]
  simp only [read, read']
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left coded.some, ite_eq_right (by decide), ite_eq_left (by decide), length]

end Pdf.Flate
