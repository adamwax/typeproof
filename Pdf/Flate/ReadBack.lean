import Pdf.Flate.Streams

/-! What stands before a stream makes no difference to the packer. -/

namespace Pdf.Flate

namespace BitWriter

/-- The same writer behind some other bytes. -/
def after (before : ByteArray) (writer : BitWriter) : BitWriter := { writer with bytes := before ++ writer.bytes }

theorem flush_after (before bytes : ByteArray) (pending count : UInt64) :
    flush (before ++ bytes) pending count = (flush bytes pending count).after before := by
  fun_induction flush bytes pending count with
  | case1 bytes pending count many ih => rw [flush, ite_eq_left many, ← ByteArray.append_push, ih]
  | case2 bytes pending count few =>
    rw [flush, ite_eq_right few]
    rfl

theorem put_after (before : ByteArray) (writer : BitWriter) (bits count : UInt64) :
    (writer.after before).put bits count = (writer.put bits count).after before := flush_after ..

theorem finish_after (before : ByteArray) (writer : BitWriter) : (writer.after before).finish = before ++ writer.finish := by
  unfold finish after
  split
  · rfl
  · exact ByteArray.append_push.symm

end BitWriter

theorem putToken_after (literals distances : Array UInt32) (before : ByteArray) (writer : BitWriter) (token : Token) :
    putToken literals distances (writer.after before) token = (putToken literals distances writer token).after before := by
  unfold putToken
  split <;> exact BitWriter.put_after ..

theorem putTokens_after (literals distances : Array UInt32) (tokens : Array Token) (before : ByteArray) (writer : BitWriter) :
    putTokens literals distances tokens (writer.after before) = (putTokens literals distances tokens writer).after before := by
  unfold putTokens
  rw [← Array.foldl_toList, ← Array.foldl_toList, List.foldl_hom (BitWriter.after before) (putToken_after literals distances before)]
  exact BitWriter.put_after ..

theorem DynamicHeader.put_after (header : DynamicHeader) (before : ByteArray) (writer : BitWriter) :
    header.put (writer.after before) = (header.put writer).after before := by
  unfold DynamicHeader.put
  have step (codes : Array UInt32) (writer : BitWriter) (step : LengthStep) :
      putStep codes (writer.after before) step = (putStep codes writer step).after before := by
    unfold putStep
    dsimp only
    rw [BitWriter.put_after, BitWriter.put_after]
  rw [BitWriter.put_after, BitWriter.put_after, BitWriter.put_after]
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, List.foldl_hom (BitWriter.after before) (fun _ _ => BitWriter.put_after ..),
    List.foldl_hom (BitWriter.after before) (step _)]

theorem putStored_after (data : ByteArray) (start stop : Nat) (isLast : Bool) (before : ByteArray) (writer : BitWriter) :
    putStored data start stop isLast (writer.after before) = (putStored data start stop isLast writer).after before := by
  have marked (bytes : ByteArray) (size : Nat) : markStored (before ++ bytes) size = before ++ markStored bytes size := by
    simp only [markStored, ByteArray.append_push]
  have step (start size : Nat) (writer : BitWriter) (bits : UInt64) :
      ({ bytes := let marked := markStored ((writer.after before).put bits 3).finish size
                  data.copySlice start marked marked.size size false } : BitWriter) =
        BitWriter.after before { bytes := let marked := markStored (writer.put bits 3).finish size
                                          data.copySlice start marked marked.size size false } := by
    dsimp only [BitWriter.after]
    rw [copySlice_end, copySlice_end, ← ByteArray.append_assoc, ← marked, ← BitWriter.finish_after, ← BitWriter.put_after]
    rfl
  fun_induction putStored data start stop isLast writer with
  | case1 start writer size ends writer' bytes bytes' writer'' more ih =>
    rw [putStored]
    dsimp only
    rw [ite_eq_left more]
    exact (congrArg _ (step start size writer _)).trans ih
  | case2 start writer size ends writer' bytes bytes' writer'' more =>
    rw [putStored]
    dsimp only
    rw [ite_eq_right more]
    exact step start size writer _

theorem putBlock_after (data : ByteArray) (start stop : Nat) (tokens : Array Token) (isLast : Bool) (before : ByteArray) (writer : BitWriter) :
    putBlock data start stop tokens isLast (writer.after before) = (putBlock data start stop tokens isLast writer).after before := by
  unfold putBlock
  dsimp only
  split
  · exact putStored_after ..
  · split
    · rw [BitWriter.put_after, putTokens_after]
    · rw [BitWriter.put_after, DynamicHeader.put_after, putTokens_after]

namespace Deflater

/-- The same deflater behind some other bytes. -/
def after (before : ByteArray) (deflater : Deflater) : Deflater := { deflater with writer := deflater.writer.after before }

theorem putBlocks_after (effort : Effort) (data : ByteArray) (stop : Nat) (isLast : Bool) (start position : Nat) (found : Token)
    (matcher : Matcher) (tokens : Array Token) (before : ByteArray) (writer : BitWriter) :
    putBlocks effort data stop isLast start position found matcher tokens (writer.after before) =
      (putBlocks effort data stop isLast start position found matcher tokens writer).after before := by
  fun_induction putBlocks effort data stop isLast start position found matcher tokens writer with
  | case1 start position found matcher tokens writer position' found' matcher' tokens' same more writer' onward ih =>
    rw [putBlocks]
    simp only [same]
    rw [ite_eq_left more, ite_eq_left onward, putBlock_after, ite_eq_left more, ite_eq_left onward]
    exact ih
  | case2 start position found matcher tokens writer position' found' matcher' tokens' same more stay =>
    rw [putBlocks]
    simp only [same]
    rw [ite_eq_left more, ite_eq_right stay, putBlock_after, ite_eq_left more, ite_eq_right stay]
    rfl
  | case3 start position found matcher tokens writer position' found' matcher' tokens' same more =>
    rw [putBlocks]
    simp only [same]
    rw [ite_eq_right more, ite_eq_right more]
    rfl

theorem add_after (deflater : Deflater) (part : ByteArray) (isLast : Bool) (effort : Effort) (before : ByteArray) :
    (deflater.after before).add part isLast effort = (deflater.add part isLast effort).after before := by
  obtain ⟨writer, matcher, data, start, position, tokens, found?⟩ := deflater
  unfold add after
  dsimp only
  generalize (if data.isEmpty then part else data ++ part) = data
  generalize (if isLast then data.size else data.size - 2 * longestCopy - shortestCopy) = stop
  cases found? with
  | some found => exact putBlocks_after ..
  | none =>
    dsimp only
    split
    · rfl
    · exact putBlocks_after ..

end Deflater

/-- Bytes before a stream only move it. -/
theorem append_deflateTo (before out data : ByteArray) (effort : Effort) :
    before ++ deflateTo out data effort = deflateTo (before ++ out) data effort := by
  unfold deflateTo
  rw [← BitWriter.finish_after]
  exact congrArg (fun deflater : Deflater => deflater.writer.finish) (Deflater.add_after _ data true effort before).symm

/-- What `body` holds is unpacked to `data`, wherever it stands and whatever follows. -/
def IsReadAs (body data : ByteArray) : Prop :=
  ∀ (before rest : ByteArray) {most : Nat}, data.size ≤ most →
    ∃ stop, inflateFrom (before ++ body ++ rest) before.size most = { out := data, result := .ok stop } ∧ (stop + 7) / 8 = before.size + body.size

theorem isReadAs_deflateTo (data : ByteArray) (effort : Effort) (small : data.size < USize.size) : IsReadAs (deflateTo .empty data effort) data := by
  intro before rest most few
  rw [← ByteArray.size_append, append_deflateTo, ByteArray.append_empty]
  exact inflateFrom_deflateTo before data rest effort small few

theorem isReadAs_putStored (data : ByteArray) : IsReadAs (putStored data 0 data.size true {}).finish data := by
  intro before rest most few
  have written := written_putStored .empty (BitWriter.isSound_bytes before) (Nat.zero_le data.size) (Nat.le_refl data.size) (isLast := true)
  rw [show ({ bytes := before } : BitWriter) = BitWriter.after before {} by rw [BitWriter.after, ByteArray.append_empty], putStored_after,
    show data.extract 0 0 = .empty from ByteArray.extract_eq_empty_iff.2 (Nat.zero_le _), ByteArray.extract_zero_size, ByteArray.empty_append,
    ByteArray.empty_append] at written
  have read := written.inflateFrom rest few
  rw [BitWriter.finish_after, show before ++ BitWriter.bytes {} = before from ByteArray.append_empty] at read
  refine ⟨_, read, ?_⟩
  rw [← BitWriter.size_finish written.sound, BitWriter.finish_after, ByteArray.size_append]

end Pdf.Flate

/-! ## zlib streams, which have two bytes before the data and a checksum behind it -/

namespace Pdf

/-- What a zlib stream begins with. -/
def zlibStart : ByteArray := ⟨#[0x78, 0xda]⟩

theorem push_sum (out : ByteArray) (sum : UInt32) :
    (out.push (sum >>> 24).toUInt8 |>.push (sum >>> 16).toUInt8 |>.push (sum >>> 8).toUInt8 |>.push sum.toUInt8) =
      Store.pushBigEndian out sum.toNat 4 := by
  have byte (shift : UInt32) (count : Nat) (same : shift.toNat % 32 = 8 * count) : (sum >>> shift).toUInt8 = (sum.toNat / 256 ^ count).toUInt8 := by
    rw [← UInt8.toNat_inj, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, same, Nat.shiftRight_eq_div_pow, Nat.pow_mul, UInt8.toNat_ofNat']
  rw [byte 24 3 rfl, byte 16 2 rfl, byte 8 1 rfl, show sum.toUInt8 = (sum.toNat / 256 ^ 0).toUInt8 by simp]
  rfl

theorem Compressor.finish_eq (compressor : Compressor) :
    compressor.finish = Store.pushBigEndian compressor.deflater.writer.finish compressor.sum.toNat 4 := push_sum _ _

theorem Compressor.deflater_add (compressor : Compressor) (part : ByteArray) (isLast : Bool) (effort : Flate.Effort) :
    (compressor.add part isLast effort).deflater = compressor.deflater.shrink.add part isLast effort := rfl

theorem compress_eq (data : ByteArray) (effort : Flate.Effort) :
    compress data effort = zlibStart ++ Flate.deflateTo .empty data effort ++ Store.pushBigEndian .empty (adler32 data).toNat 4 := by
  rw [Flate.append_deflateTo, Store.append_pushBigEndian, ByteArray.append_empty, ByteArray.append_empty, ← push_sum]
  rfl

/-- What `compress` packs, the reader unpacks to the same bytes. It does not matter what stands before and behind that. -/
theorem inflateFrom_compress (before data rest : ByteArray) (effort : Flate.Effort) (small : data.size < USize.size) {most : Nat}
    (few : data.size ≤ most) :
    ∃ stop, Flate.inflateFrom (before ++ compress data effort ++ rest) (before.size + 2) most = { out := data, result := .ok stop } ∧
      (stop + 7) / 8 + 4 = before.size + (compress data effort).size := by
  obtain ⟨stop, read, ends⟩ := Flate.isReadAs_deflateTo data effort small (before ++ zlibStart)
    (Store.pushBigEndian .empty (adler32 data).toNat 4 ++ rest) few
  rw [ByteArray.size_append, show zlibStart.size = 2 from rfl] at read ends
  refine ⟨stop, ?_, ?_⟩
  · rw [compress_eq]
    simpa only [ByteArray.append_assoc] using read
  · rw [ends, compress_eq]
    simp only [ByteArray.size_append, Store.size_pushBigEndian, ByteArray.size_empty, show zlibStart.size = 2 from rfl]
    omega

/-! ## Data that comes in parts -/

/-- Parts one after the other. -/
def joined (parts : List ByteArray) (before : ByteArray := .empty) : ByteArray := parts.foldl (· ++ ·) before

theorem size_le_joined (parts : List ByteArray) (before : ByteArray) : before.size ≤ (joined parts before).size := by
  unfold joined
  induction parts generalizing before with
  | nil => exact Nat.le_refl _
  | cons part parts ih => exact Nat.le_trans (by rw [ByteArray.size_append]; exact Nat.le_add_right _ _) (ih (before ++ part))

theorem holds_parts {first : Flate.BitWriter} (parts : List ByteArray) (effort : Flate.Effort) {compressor : Compressor} {all before written : ByteArray}
    (holds : compressor.deflater.Holds first all before written) (small : (joined parts all).size < USize.size) :
    ∃ before written, (parts.foldl (·.add · false effort) compressor).deflater.Holds first (joined parts all) before written := by
  induction parts generalizing compressor all before written with
  | nil => exact ⟨_, _, holds⟩
  | cons part parts ih =>
    obtain ⟨_, holds⟩ := holds.shrink
    have := holds.add (part := part) false effort (Nat.lt_of_le_of_lt (size_le_joined parts (all ++ part)) small)
    dsimp only at this
    rw [ite_eq_right Bool.false_ne_true] at this
    obtain ⟨_, _, holds⟩ := this
    exact ih (compressor := compressor.add part false effort) holds small

/-- The same for a stream whose data comes in parts. -/
theorem inflateFrom_parts (size : Nat) (parts : List ByteArray) (last rest : ByteArray) (effort : Flate.Effort)
    (small : (joined parts ++ last).size < USize.size) {most : Nat} (few : (joined parts ++ last).size ≤ most) :
    let stream := ((parts.foldl (·.add · false effort) (Compressor.ofSize size)).add last true effort).finish
    ∃ stop, Flate.inflateFrom (stream ++ rest) 2 most = { out := joined parts ++ last, result := .ok stop } ∧
      (stop + 7) / 8 + 4 = stream.size := by
  obtain ⟨_, _, holds⟩ := holds_parts parts effort (compressor := .ofSize size) (Flate.holds_start zlibStart (.empty size))
    (Nat.lt_of_le_of_lt (by rw [ByteArray.size_append]; exact Nat.le_add_right _ _) small)
  obtain ⟨_, holds⟩ := holds.shrink
  have written := holds.add (part := last) true effort small
  dsimp only at written
  rw [ite_eq_left rfl] at written
  generalize parts.foldl (·.add · false effort) (Compressor.ofSize size) = compressor at *
  dsimp only
  rw [Compressor.finish_eq, Compressor.deflater_add, Store.size_pushBigEndian, Flate.BitWriter.size_finish written.sound]
  generalize (compressor.add last true effort).sum.toNat = sum
  generalize compressor.deflater.shrink.add last true effort = deflater at *
  refine ⟨_, ?_, rfl⟩
  have := written.inflateFrom (Store.pushBigEndian .empty sum 4 ++ rest) few
  rwa [← ByteArray.append_assoc, Store.append_pushBigEndian, ByteArray.append_empty] at this

end Pdf
