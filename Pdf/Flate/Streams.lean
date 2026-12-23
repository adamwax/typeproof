import Pdf.Flate.Blocks
import Pdf.Flate.Matches

/-! Whole streams are read again, also those whose data comes part by part. -/

namespace Pdf.Flate

/-! ## Parts of the data -/

theorem extract_append_of_le {one : ByteArray} (other : ByteArray) {stop : Nat} (inside : stop ≤ one.size) :
    (one ++ other).extract 0 stop = one.extract 0 stop := by
  rw [ByteArray.extract_append, Nat.zero_sub, Nat.sub_eq_zero_of_le inside]
  exact (congrArg _ (ByteArray.extract_eq_empty_iff.2 (Nat.zero_le _))).trans ByteArray.append_empty

/-- A copy that is found stays right when more data comes. -/
theorem Token.IsGood.append {token : Token} {data : ByteArray} {position : Nat} (good : token.IsGood data position) (more : ByteArray) :
    token.IsGood (data ++ more) position := by
  intro long
  obtain ⟨longest, near, far, enough, inside, same⟩ := good long
  refine ⟨longest, near, far, enough, by rw [ByteArray.size_append]; omega, fun i less => ?_⟩
  rw [getElem!_append, getElem!_append, ite_eq_left (by omega), ite_eq_left (by omega), same i less]

/-- It also stays right when data is forgotten that is too far back. -/
theorem Token.IsGood.extract {token : Token} {data : ByteArray} {position : Nat} (good : token.IsGood data position) {size : Nat}
    (few : size = 0 ∨ size + 32768 ≤ position) : token.IsGood (data.extract size data.size) (position - size) := by
  rcases few with rfl | few
  · rwa [ByteArray.extract_zero_size, Nat.sub_zero]
  · intro long
    obtain ⟨longest, near, far, enough, inside, same⟩ := good long
    refine ⟨longest, near, far, by omega, by rw [ByteArray.size_extract]; omega, fun i less => ?_⟩
    rw [getElem!_extract _ (by omega), getElem!_extract _ (by omega), show size + (position - size + i) = position + i by omega, same i less]
    congr 1
    omega

theorem lt_size_addTo {token : Token} {out : ByteArray} (sound : token.IsSound out.size) : out.size < (token.addTo out).size := by
  unfold Token.IsSound at sound
  unfold Token.addTo
  split
  · rw [ByteArray.size_push]
    exact Nat.lt_succ_self _
  · next copy =>
    rw [ite_eq_right copy] at sound
    rw [(repeats_copyBack token.length (show out.size - token.distance < out.size by omega)).size]
    omega

/-- Every token stands for a byte at least. -/
theorem Stand.length_le {all out : ByteArray} {tokens : List Token} (stand : Stand all tokens out) : out.size + tokens.length ≤ all.size := by
  induction tokens generalizing out with
  | nil => exact Nat.le_of_eq (congrArg ByteArray.size (show out = all from stand))
  | cons token tokens ih =>
    have := ih stand.2
    have := lt_size_addTo stand.1
    rw [List.length_cons]
    omega

/-! ## A stream -/

/-- What is known of a deflater that began with `first` and got `all`: some of that is written, some is in tokens, and some waits. -/
structure Deflater.Holds (first : BitWriter) (deflater : Deflater) (all before written : ByteArray) : Prop where
  whole : all = before ++ deflater.data
  inside : deflater.position ≤ deflater.data.size
  done : Written first deflater.writer .empty written false
  stand : Stand (before ++ deflater.data.extract 0 deflater.position) deflater.tokens.toList written
  few : deflater.tokens.size ≤ blockTokens
  /-- Data that belongs to a block is only forgotten if that block has become too long to be stored as it is. -/
  begun : written = before ++ deflater.data.extract 0 deflater.start ∧ deflater.start ≤ deflater.position ∨
    deflater.start + 4 * blockTokens ≤ deflater.position
  found : match deflater.found? with
    | some found => found.IsGood deflater.data deflater.position
    | none => deflater.position = 0 ∧ deflater.tokens = #[]

theorem putBlocks_spec {first writer : BitWriter} {effort : Effort} {data before written : ByteArray} {stop start position : Nat} {isLast : Bool}
    {found : Token} {matcher : Matcher} {tokens : Array Token} (small : data.size < USize.size) (inside : stop ≤ data.size)
    (ends : isLast = true → stop = data.size) (within : position ≤ data.size) (good : found.IsGood data position)
    (done : Written first writer .empty written false) (stand : Stand (before ++ data.extract 0 position) tokens.toList written)
    (few : tokens.size ≤ blockTokens)
    (begun : written = before ++ data.extract 0 start ∧ start ≤ position ∨ start + 4 * blockTokens ≤ position) :
    let last := Deflater.putBlocks effort data stop isLast start position found matcher tokens writer
    if isLast then Written first last.writer .empty (before ++ data) true else ∃ written, last.Holds first (before ++ data) before written := by
  have step {start position position' : Nat} {found found' : Token} {matcher matcher' : Matcher} {tokens tokens' : Array Token} {writer : BitWriter}
      {written : ByteArray} (same : tokenize effort data stop position found matcher tokens blockTokens = (position', found', matcher', tokens'))
      (within : position ≤ data.size) (good : found.IsGood data position) (done : Written first writer .empty written false)
      (stand : Stand (before ++ data.extract 0 position) tokens.toList written) (few : tokens.size ≤ blockTokens)
      (begun : written = before ++ data.extract 0 start ∧ start ≤ position ∨ start + 4 * blockTokens ≤ position) :
      Tokenized data before written stop position blockTokens (position', found', matcher', tokens') ∧ (position' < stop → start < position') ∧
        ∀ isLast, Written first (putBlock data start position' tokens' isLast writer) .empty (before ++ data.extract 0 position') isLast := by
    have tokenized := same ▸ tokenize_spec (effort := effort) (matcher := matcher) (room := blockTokens) small inside within good stand few
    have length := tokenized.stand.length_le
    refine ⟨tokenized, fun less => ?_, fun isLast => ?_⟩
    · have full := tokenized.full less
      have := tokenized.onward
      dsimp only at full this length
      rcases begun with ⟨rfl, first⟩ | begun
      · rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract, Array.length_toList, full] at length
        simp only [blockTokens] at length
        omega
      · simp only [blockTokens] at begun
        omega
    · refine done.trans (written_putBlock done.sound tokenized.stand tokenized.inside fun short => ?_) (by dsimp only at length; omega)
      have := tokenized.onward
      have := tokenized.few
      dsimp only at *
      rcases begun with ⟨rfl, first⟩ | begun
      · exact ⟨rfl, by omega⟩
      · omega
  fun_induction Deflater.putBlocks effort data stop isLast start position found matcher tokens writer generalizing written with
  | case1 start position found matcher tokens writer position' found' matcher' tokens' same more writer' onward ih =>
    obtain ⟨tokenized, -, block⟩ := step same within good done stand few begun
    simp only [same]
    rw [ite_eq_left more, ite_eq_left onward]
    have none : (isLast && decide (position' ≥ stop)) = false := by simp; omega
    exact ih tokenized.inside tokenized.good (none ▸ block _) rfl (Nat.zero_le _) (.inl ⟨rfl, Nat.le_refl _⟩)
  | case2 start position found matcher tokens writer position' found' matcher' tokens' same more stay =>
    obtain ⟨tokenized, ahead, block⟩ := step same within good done stand few begun
    simp only [same]
    rw [ite_eq_left more, ite_eq_right stay]
    have past : ¬ position' < stop := fun less => stay ⟨ahead less, less⟩
    obtain rfl : isLast = true := by simpa [past] using more
    have inside := tokenized.inside
    have all : data.extract 0 position' = data := by
      rw [show position' = data.size by have := ends rfl; dsimp only at inside; omega, ByteArray.extract_zero_size]
    have last := block true
    rw [all] at last
    rwa [ite_eq_left rfl, show (true && decide (position' ≥ stop)) = true by simp; omega]
  | case3 start position found matcher tokens writer position' found' matcher' tokens' same more =>
    obtain ⟨tokenized, ahead, block⟩ := step same within good done stand few begun
    simp only [same]
    rw [ite_eq_right more]
    simp only [Bool.or_eq_true, not_or] at more
    rw [ite_eq_right more.1]
    have onward := tokenized.onward
    exact ⟨written, {
      whole := rfl
      inside := tokenized.inside
      done
      stand := tokenized.stand
      few := tokenized.few
      begun := begun.imp (fun begun => ⟨begun.1, Nat.le_trans begun.2 onward⟩) (Nat.le_trans · onward)
      found := tokenized.good }⟩

theorem Deflater.Holds.shrink {first : BitWriter} {deflater : Deflater} {all before written : ByteArray}
    (holds : deflater.Holds first all before written) : ∃ before, deflater.shrink.Holds first all before written := by
  obtain ⟨whole, inside, done, stand, few, begun, found⟩ := holds
  unfold Deflater.shrink
  dsimp only
  split
  · exact ⟨before, whole, inside, done, stand, few, begun, found⟩
  · have less : (deflater.position - 4 * blockTokens) / windowSize * windowSize ≤ deflater.position - 4 * blockTokens := Nat.div_mul_le_self _ _
    generalize (deflater.position - 4 * blockTokens) / windowSize * windowSize = size at *
    simp only [blockTokens] at less
    have join (stop : Nat) (more : size ≤ stop) (inside : stop ≤ deflater.data.size) :
        before ++ deflater.data.extract 0 size ++ (deflater.data.extract size deflater.data.size).extract 0 (stop - size) =
          before ++ deflater.data.extract 0 stop := by
      rw [ByteArray.append_assoc, ByteArray.extract_extract, show min (size + (stop - size)) deflater.data.size = stop by omega, Nat.add_zero,
        ← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) more]
    refine ⟨before ++ deflater.data.extract 0 size, ?_, ?_, done, ?_, few, ?_, ?_⟩
    · rw [whole, ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) (by omega), ByteArray.extract_zero_size]
    · rw [ByteArray.size_extract]
      dsimp only
      omega
    · rw [join _ (by omega) inside]
      exact stand
    · dsimp only
      rcases begun with ⟨same, first⟩ | begun
      · by_cases early : deflater.start < size
        · simp only [blockTokens]
          omega
        · rw [join _ (by omega) (by omega)]
          exact .inl ⟨same, by omega⟩
      · simp only [blockTokens] at begun ⊢
        omega
    · dsimp only
      cases same : deflater.found? with
      | none =>
        rw [same] at found
        exact ⟨by rw [found.1, Nat.zero_sub], found.2⟩
      | some token =>
        rw [same] at found
        exact Token.IsGood.extract found (by omega)

/-- The next part of the data. -/
theorem Deflater.Holds.add {first : BitWriter} {deflater : Deflater} {all before written : ByteArray} (holds : deflater.Holds first all before written)
    {part : ByteArray} (isLast : Bool) (effort : Effort) (small : (all ++ part).size < USize.size) :
    let last := deflater.add part isLast effort
    if isLast then Written first last.writer .empty (all ++ part) true else ∃ before written, last.Holds first (all ++ part) before written := by
  obtain ⟨rfl, inside, done, stand, few, begun, found⟩ := holds
  obtain ⟨writer, matcher, data, start, position, tokens, found?⟩ := deflater
  unfold Deflater.add
  have joined : (if data.isEmpty then part else data ++ part) = data ++ part := by
    split
    · next none =>
      have : data.size = 0 := by simpa [ByteArray.isEmpty] using none
      rw [ByteArray.size_eq_zero_iff.1 this, ByteArray.empty_append]
    · rfl
  dsimp only at *
  rw [joined, ByteArray.append_assoc]
  rw [ByteArray.append_assoc, ByteArray.size_append] at small
  rw [← extract_append_of_le part inside] at stand
  have small : (data ++ part).size < USize.size := by omega
  have size : (data ++ part).size = data.size + part.size := ByteArray.size_append
  generalize stops : (if isLast then (data ++ part).size else (data ++ part).size - 2 * longestCopy - shortestCopy) = stop
  have least : stop ≤ (data ++ part).size := by rw [← stops]; split <;> omega
  have ends : isLast = true → stop = (data ++ part).size := fun last => by rw [← stops, ite_eq_left last]
  cases found? with
  | some token =>
    have := putBlocks_spec (effort := effort) (matcher := matcher) small least ends (by omega) (found.append part) done stand few
      (begun.imp (fun begun => ⟨by rw [extract_append_of_le part (by omega)]; exact begun.1, begun.2⟩) id)
    dsimp only at this ⊢
    split
    · next last => rwa [ite_eq_left last] at this
    · next more =>
      rw [ite_eq_right more] at this
      exact ⟨before, this⟩
  | none =>
    obtain ⟨rfl, rfl⟩ := found
    dsimp only
    by_cases waits : (stop == 0 && !isLast) = true
    · have more : isLast = false := by simpa using (Bool.and_eq_true_iff.1 waits).2
      rw [ite_eq_left waits, ite_eq_right (by rw [more]; exact Bool.false_ne_true)]
      exact ⟨before, written, {
        whole := rfl
        inside := Nat.zero_le _
        done
        stand
        few := Nat.zero_le _
        begun := .inl ⟨(show written = _ from stand), Nat.le_refl _⟩
        found := ⟨rfl, rfl⟩ }⟩
    · have := putBlocks_spec (effort := effort) (matcher := matcher.insert (data ++ part) 0) (start := 0) (found := .copy 0 0)
        (tokens := .emptyWithCapacity (min blockTokens stop)) small least ends (Nat.zero_le _) (fun long => absurd long (by decide)) done stand
        (Nat.zero_le _) (.inl ⟨(show written = _ from stand), Nat.le_refl _⟩)
      rw [ite_eq_right waits]
      dsimp only at this ⊢
      split
      · next last => rwa [ite_eq_left last] at this
      · next more =>
        rw [ite_eq_right more] at this
        exact ⟨before, this⟩

/-- Before the first part. -/
theorem holds_start (bytes : ByteArray) (matcher : Matcher) :
    Deflater.Holds { bytes } { writer := { bytes }, matcher } .empty .empty .empty where
  whole := rfl
  inside := Nat.le_refl _
  done := ⟨BitWriter.isSound_bytes bytes, fun isIn _ => ⟨isIn, rfl⟩⟩
  stand := rfl
  few := Nat.zero_le _
  begun := .inl ⟨rfl, Nat.le_refl _⟩
  found := ⟨rfl, rfl⟩

/-- A stream that is written to its end is read as all of its data, whatever stands behind it. -/
theorem Written.inflateFrom {bytes all : ByteArray} {writer : BitWriter} (written : Written { bytes } writer .empty all true) (rest : ByteArray)
    {most : Nat} (few : all.size ≤ most) :
    Flate.inflateFrom (writer.finish ++ rest) bytes.size most = { out := all, result := .ok writer.length } := by
  have := (written.read (BitWriter.isIn_finish written.sound rest) few).2
  rw [ite_eq_left rfl, show BitWriter.length { bytes } = bytes.size * 8 from Nat.mul_comm ..] at this
  exact this

/-- What the packer makes of some data, the reader unpacks to the same bytes. It does not matter what stands before and behind that, and the
reader ends where the packer did. -/
theorem inflateFrom_deflateTo (out data rest : ByteArray) (effort : Effort) (small : data.size < USize.size) {most : Nat} (few : data.size ≤ most) :
    ∃ stop, inflateFrom (deflateTo out data effort ++ rest) out.size most = { out := data, result := .ok stop } ∧
      (stop + 7) / 8 = (deflateTo out data effort).size := by
  have written := (holds_start out (.empty data.size)).add (part := data) true effort (by rwa [ByteArray.empty_append])
  dsimp only at written
  rw [ite_eq_left rfl, ByteArray.empty_append] at written
  exact ⟨_, written.inflateFrom rest few, (BitWriter.size_finish written.sound).symm⟩

end Pdf.Flate
