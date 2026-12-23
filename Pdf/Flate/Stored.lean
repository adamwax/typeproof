import Pdf.Flate.Tokens

/-! Blocks one after the other, and those that hold their bytes as they are. -/

namespace Pdf.Flate

/-! ## Whole bytes -/

theorem bitsAt_append (one other : ByteArray) (position count : Nat) :
    bitsAt (one ++ other) (8 * one.size + position) count = bitsAt other position count := by
  rw [bitsAt, numberOf_append, Nat.pow_add, Nat.pow_mul, show 2 ^ 8 = 256 from rfl, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (numberOf_lt one), Nat.zero_add, bitsAt]

theorem copySlice_end (data out : ByteArray) (start size : Nat) :
    data.copySlice start out out.size size false = out ++ data.extract start (start + size) := by
  have none : out.extract (out.size + min size (data.data.size - start)) out.data.size = .empty :=
    ByteArray.extract_eq_empty_iff.2 (by rw [ByteArray.size_data]; omega)
  rw [ByteArray.copySlice_eq_append, ByteArray.extract_zero_size, none, ByteArray.append_empty]

theorem numberOf_inj {one other : ByteArray} (size : one.size = other.size) (same : numberOf one = numberOf other) : one = other := by
  refine ext_getElem! size fun i less => ?_
  have byte (data : ByteArray) (inside : i < data.size) : data[i]!.toNat = numberOf data / 256 ^ i % 256 := by
    have := data[i].toNat_lt
    rw [numberOf_div data i, getElem?_pos data i inside, getElem!_pos data i inside, Option.getD_some]
    omega
  rw [← UInt8.toNat_inj, byte one less, byte other (size ▸ less), same]

theorem eq_append {start data : ByteArray} (inside : start.size ≤ data.size) (same : numberOf data % 256 ^ start.size = numberOf start) :
    ∃ rest, data = start ++ rest := by
  have split : data = data.extract 0 start.size ++ data.extract start.size data.size := by
    rw [← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) inside, ByteArray.extract_zero_size]
  have size : (data.extract 0 start.size).size = start.size := by rw [ByteArray.size_extract]; omega
  refine ⟨data.extract start.size data.size, ?_⟩
  have first : data.extract 0 start.size = start := by
    refine numberOf_inj size ?_
    have less := numberOf_lt (data.extract 0 start.size)
    rw [split, numberOf_append, size, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rwa [size] at less)] at same
    exact same
  rw [first] at split
  exact split

namespace BitWriter

theorem IsIn.bytes {bytes data : ByteArray} (isIn : BitWriter.IsIn { bytes } data) : ∃ rest, data = bytes ++ rest := by
  obtain ⟨inside, same⟩ := isIn
  have length : BitWriter.length { bytes } = 8 * bytes.size := rfl
  have number : BitWriter.number { bytes } = numberOf bytes := by simp [BitWriter.number]
  rw [length] at inside same
  rw [number, Nat.pow_mul] at same
  exact eq_append (by omega) same

/-- Whole bytes. -/
theorem isSound_bytes (bytes : ByteArray) : BitWriter.IsSound { bytes } := ⟨Nat.succ_pos _, Nat.one_pos⟩

theorem size_finish {writer : BitWriter} (sound : writer.IsSound) : writer.finish.size = (writer.length + 7) / 8 := by
  have few := sound.few
  unfold finish length
  split
  · next none =>
    rw [beq_iff_eq] at none
    rw [none, UInt64.toNat_zero]
    omega
  · next some =>
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at some
    rw [ByteArray.size_push]
    omega

/-- Everything that was written is in the bytes. -/
theorem isIn_finish {writer : BitWriter} (sound : writer.IsSound) (rest : ByteArray) : writer.IsIn (writer.finish ++ rest) := by
  have size := size_finish sound
  have less := number_lt sound
  obtain ⟨few, clean⟩ := sound
  refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
  rw [numberOf_append]
  have enough : 256 ^ writer.finish.size = 2 ^ writer.length * 2 ^ (8 * writer.finish.size - writer.length) := by
    rw [← Nat.pow_add, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
    congr 1
    omega
  rw [enough, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have : numberOf writer.finish = writer.number := by
    unfold finish number
    split
    · next none =>
      rw [beq_iff_eq] at none
      rw [none, UInt64.toNat_zero] at clean
      rw [show writer.pending.toNat = 0 by omega, Nat.mul_zero, Nat.add_zero]
    · have : 2 ^ writer.count.toNat ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [numberOf_push, UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
  rw [this, Nat.mod_eq_of_lt less]

end BitWriter

/-! ## Blocks one after the other -/

theorem symbols_onward {literals distances : Decoder} {data out : ByteArray} {limit most position next : Nat}
    (read : (symbols literals distances data limit most position out).result = .ok next) : position < next := by
  fun_induction symbols literals distances data limit most position out <;> simp_all <;> omega

theorem codeLengths_onward {code : Code} {data : ByteArray} {limit total position next : Nat} {lengths all : Array UInt8}
    (read : codeLengths code data limit total position lengths = .ok (next, all)) : position ≤ next := by
  fun_induction codeLengths code data limit total position lengths <;> simp_all <;> omega

theorem dynamicCodes_onward {data : ByteArray} {limit position next : Nat} {codes : Decoder × Decoder}
    (read : dynamicCodes data limit position = .ok (next, codes)) : position ≤ next := by
  unfold dynamicCodes at read
  dsimp only at read
  generalize same : codeLengths _ data limit _ _ _ = result at read
  cases result with
  | error => contradiction
  | ok result =>
    have := codeLengths_onward same
    cases read
    omega

/-- No block ends before it begins. -/
theorem block_onward {data out : ByteArray} {limit most position next : Nat}
    (read : (block data limit most position out).result = .ok next) : position < next := by
  unfold block at read
  split at read
  · unfold storedBlock at read
    dsimp only at read
    split at read
    · contradiction
    · split at read
      · cases read
        omega
      · contradiction
  · have := symbols_onward read
    omega
  · split at read
    · contradiction
    · next same =>
      have := symbols_onward read
      have := dynamicCodes_onward same
      omega
  · contradiction

/-- What stands in a stream between two writers are blocks that make `all` from `out`. The last of them can be the last of the stream. -/
structure Written (writer writer' : BitWriter) (out all : ByteArray) (isLast : Bool) : Prop where
  sound : writer'.IsSound
  read {stream : ByteArray} {most : Nat} : writer'.IsIn stream → all.size ≤ most → writer.IsIn stream ∧
    blocks stream (stream.size * 8) most writer.length out =
      if isLast then { out := all, result := .ok writer'.length } else blocks stream (stream.size * 8) most writer'.length all

theorem Written.trans {writer writer' writer'' : BitWriter} {out middle all : ByteArray} {isLast : Bool}
    (first : Written writer writer' out middle false) (rest : Written writer' writer'' middle all isLast) (more : middle.size ≤ all.size) :
    Written writer writer'' out all isLast where
  sound := rest.sound
  read isIn few := by
    obtain ⟨isIn, same'⟩ := rest.read isIn few
    obtain ⟨isIn, same⟩ := first.read isIn (Nat.le_trans more few)
    exact ⟨isIn, same.trans same'⟩

theorem blocks_eq {stream : ByteArray} {limit most position next : Nat} {out all : ByteArray} {isLast : Bool}
    (same : block stream limit most position out = { out := all, result := .ok next }) (last : isLastBlock stream position = isLast)
    (inside : position < limit) (few : all.size ≤ most) :
    blocks stream limit most position out = if isLast then { out := all, result := .ok next } else blocks stream limit most next all := by
  rw [blocks, ite_eq_left inside, same]
  dsimp only
  rw [ite_eq_right (Nat.not_lt_of_le few), last, ite_eq_left (block_onward (congrArg _ same))]

/-- The three bits that a block begins with say whether it is the last one, and of which kind it is. -/
theorem head_spec {writer : BitWriter} (sound : writer.IsSound) {bits : UInt64} {isLast : Bool} {kind : UInt32} (few : kind.toNat < 4)
    (same : bits.toNat = (if isLast then 1 else 0) + 2 * kind.toNat) :
    (writer.put bits 3).IsSound ∧ (writer.put bits 3).length = writer.length + 3 ∧ ∀ {stream}, (writer.put bits 3).IsIn stream →
      writer.IsIn stream ∧ writer.length + 3 ≤ stream.size * 8 ∧ isLastBlock stream writer.length = isLast ∧
        lowBits (peek stream writer.length >>> 1) 2 = kind := by
  have small : (if isLast then 1 else 0) < 2 := by cases isLast <;> decide
  have clean : bits.toNat < 2 ^ (3 : UInt64).toNat := by rw [show (3 : UInt64).toNat = 3 from rfl]; omega
  obtain ⟨sound', -, length⟩ := BitWriter.put_spec sound (by decide) clean
  refine ⟨sound', length, fun {stream} isIn => ?_⟩
  obtain ⟨isIn, here, inside⟩ := isIn.of_put sound (by decide) clean
  rw [show (3 : UInt64).toNat = 1 + 2 from rfl] at here inside
  rw [same] at here
  obtain ⟨first, rest⟩ := bitsAt_split here small
  refine ⟨isIn, by omega, ?_, ?_⟩
  · have one : (peek stream writer.length &&& 1).toNat = if isLast then 1 else 0 := by
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, toNat_peek _ _ (by decide), first]
    rw [isLastBlock, Bool.eq_iff_iff, beq_iff_eq, ← UInt32.toNat_inj, one]
    cases isLast <;> decide
  · rw [← UInt32.toNat_inj, ← rest]
    exact toNat_lowBits_peek stream writer.length (length := 1) (extra := 2) (by decide)

/-! ## Blocks that hold their bytes as they are -/

/-- A number and the same with all bits turned over. -/
private theorem xor_turned {number width : Nat} (small : number < 2 ^ width) : number ^^^ (2 ^ width - (number + 1)) = 2 ^ width - 1 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_succ small, Nat.testBit_two_pow_sub_one]
  by_cases less : i < width
  · simp [less]
  · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt less)))
    simp [less, this]

/-- What `putStored` has before the bytes of a block. -/
def markStored (before : ByteArray) (size : Nat) : ByteArray :=
  before.push size.toUInt8 |>.push (size >>> 8).toUInt8 |>.push (size.toUInt8 ^^^ 255) |>.push ((size >>> 8).toUInt8 ^^^ 255)

theorem storedBlock_eq {before piece : ByteArray} {position : Nat} (small : piece.size ≤ largestStored) (here : (position + 7) / 8 = before.size)
    (rest out : ByteArray) :
    storedBlock (markStored before piece.size ++ piece ++ rest) position out =
      { out := out ++ piece, result := .ok (8 * (markStored before piece.size ++ piece).size) } := by
  have size : (markStored before piece.size).size = before.size + 4 := by simp only [markStored, ByteArray.size_push]
  have small : piece.size < 2 ^ 16 := Nat.lt_succ_of_le small
  have marked : markStored before piece.size ++ piece ++ rest = before ++ (⟨#[piece.size.toUInt8, (piece.size >>> 8).toUInt8,
      piece.size.toUInt8 ^^^ 255, (piece.size >>> 8).toUInt8 ^^^ 255]⟩ ++ (piece ++ rest)) := by
    rw [ByteArray.append_assoc, ← ByteArray.append_assoc (a := before)]
    congr 1
    exact ByteArray.ext (Array.ext' (by simp [markStored]))
  have turned (byte : UInt8) : (byte ^^^ 255).toNat = 255 - byte.toNat := by
    rw [UInt8.toNat_xor]
    exact (show ∀ byte, byte < 256 → byte ^^^ 255 = 255 - byte by decide +kernel) _ byte.toNat_lt
  have low : piece.size.toUInt8.toNat = piece.size % 256 := UInt8.toNat_ofNat'
  have high : (piece.size >>> 8).toUInt8.toNat = piece.size / 256 := by
    rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    omega
  have four (one two three four : UInt8) (rest : ByteArray) : numberOf (⟨#[one, two, three, four]⟩ ++ rest) =
      one.toNat + 256 * (two.toNat + 256 * (three.toNat + 256 * four.toNat)) + 4294967296 * numberOf rest := by
    rw [numberOf_append, show (⟨#[one, two, three, four]⟩ : ByteArray).size = 4 from rfl]
    rfl
  have first : bitsAt (markStored before piece.size ++ piece ++ rest) (before.size * 8) 16 = piece.size := by
    rw [marked, Nat.mul_comm, show 8 * before.size = 8 * before.size + 0 from rfl, bitsAt_append, bitsAt, four, low, high]
    omega
  have second : bitsAt (markStored before piece.size ++ piece ++ rest) (before.size * 8 + 16) 16 = 2 ^ 16 - (piece.size + 1) := by
    rw [marked, Nat.mul_comm, bitsAt_append, bitsAt, four, turned, turned, low, high]
    generalize numberOf (piece ++ rest) = more
    have : (piece.size % 256 + 256 * (piece.size / 256 + 256 * (255 - piece.size % 256 + 256 * (255 - piece.size / 256))) +
        4294967296 * more) / 2 ^ 16 = 2 ^ 16 - (piece.size + 1) + 2 ^ 16 * more := by omega
    omega
  have value : (lowBits (peek (markStored before piece.size ++ piece ++ rest) (before.size * 8)) 16).toNat = piece.size :=
    (toNat_lowBits (by decide)).trans ((toNat_peek _ _ (by decide)).trans first)
  have check : lowBits (peek (markStored before piece.size ++ piece ++ rest) (before.size * 8)) 16 ^^^
      lowBits (peek (markStored before piece.size ++ piece ++ rest) (before.size * 8 + 16)) 16 = 0xffff := by
    rw [← UInt32.toNat_inj, UInt32.toNat_xor, value, toNat_lowBits (by decide), toNat_peek _ _ (by decide)]
    exact (congrArg _ second).trans (xor_turned small)
  unfold storedBlock
  rw [here]
  dsimp only
  rw [check, value, ite_eq_right (by decide), copySlice_end, ← size, ByteArray.extract_middle,
    ite_eq_left (by rw [ByteArray.size_append, ByteArray.size_append]; omega), ByteArray.size_append, Nat.mul_comm]

theorem written_stored {writer : BitWriter} (sound : writer.IsSound) {piece : ByteArray} (small : piece.size ≤ largestStored) (out : ByteArray)
    (isLast : Bool) :
    Written writer { bytes := markStored (writer.put (if isLast then 1 else 0) 3).finish piece.size ++ piece } out (out ++ piece) isLast := by
  refine ⟨BitWriter.isSound_bytes _, fun {stream most} isIn few => ?_⟩
  obtain ⟨rest, rfl⟩ := isIn.bytes
  obtain ⟨sound', length, read⟩ := head_spec sound (bits := if isLast then 1 else 0) (isLast := isLast) (kind := 0) (by decide) (by cases isLast <;> rfl)
  generalize writer.put (if isLast then 1 else 0) 3 = writer' at *
  have size := BitWriter.size_finish sound'
  have marked : (markStored writer'.finish piece.size).size = writer'.finish.size + 4 := by simp only [markStored, ByteArray.size_push]
  have isIn : writer'.IsIn (markStored writer'.finish piece.size ++ piece ++ rest) := by
    have : ∃ more, markStored writer'.finish piece.size ++ piece ++ rest = writer'.finish ++ more :=
      ⟨_, by rw [markStored, ← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton,
        ← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton]; simp only [ByteArray.append_assoc]; rfl⟩
    obtain ⟨more, same⟩ := this
    rw [same]
    exact BitWriter.isIn_finish sound' more
  obtain ⟨isIn, inside, last, kind⟩ := read isIn
  refine ⟨isIn, blocks_eq ?_ last (by omega) few⟩
  unfold block
  rw [kind]
  rw [storedBlock_eq small (by rw [size, length])]
  rfl

theorem written_putStored {data : ByteArray} (before : ByteArray) {start stop : Nat} {isLast : Bool} {writer : BitWriter} (sound : writer.IsSound)
    (first : start ≤ stop) (inside : stop ≤ data.size) :
    Written writer (putStored data start stop isLast writer) (before ++ data.extract 0 start) (before ++ data.extract 0 stop) isLast := by
  have piece {start size : Nat} {writer : BitWriter} (sound : writer.IsSound) (small : size ≤ largestStored) (within : start + size ≤ data.size)
      (isLast : Bool) :
      let marked := markStored (writer.put (if isLast then 1 else 0) 3).finish size
      Written writer { bytes := data.copySlice start marked marked.size size false } (before ++ data.extract 0 start)
        (before ++ data.extract 0 (start + size)) isLast := by
    dsimp only
    have count : (data.extract start (start + size)).size = size := by rw [ByteArray.size_extract]; omega
    have := written_stored sound (piece := data.extract start (start + size)) (by rwa [count]) (before ++ data.extract 0 start) isLast
    rw [count, ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) (Nat.le_add_right _ _)] at this
    rwa [copySlice_end]
  fun_induction putStored data start stop isLast writer with
  | case1 start writer size ends writer' bytes bytes' writer'' more ih =>
    have := piece (start := start) (size := size) sound (Nat.min_le_left ..) (by omega) false
    refine Written.trans ?_ (ih (BitWriter.isSound_bytes _) (by omega)) ?_
    · have none : (isLast && ends) = false := by simp [ends]; omega
      simp only [writer'', bytes', bytes, writer', none]
      exact this
    · rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
      omega
  | case2 start writer size ends writer' bytes bytes' writer'' more =>
    have := piece (start := start) (size := size) sound (Nat.min_le_left ..) (by omega) isLast
    have all : (isLast && ends) = isLast := by simp [ends]; omega
    rw [show start + size = stop by omega] at this
    simp only [writer'', bytes', bytes, writer', all]
    exact this

end Pdf.Flate
