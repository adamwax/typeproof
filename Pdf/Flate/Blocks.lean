import Pdf.Flate.Header
import Pdf.Flate.Stored

/-! What is written as a block can be read again. -/

namespace Pdf.Flate

/-! ## Codes for all symbols that occur -/

/-- There are codes for the symbols of a token. -/
def Token.IsCovered (literals distances : Array UInt8) (token : Token) : Prop :=
  if token.isLiteral then literals[token.raw.toNat]!.toNat ≠ 0
  else literals[257 + lengthRange token.length]!.toNat ≠ 0 ∧ distances[distanceRange token.distance]!.toNat ≠ 0

theorem isCoded_of_isCovered {literals distances : Array UInt8} (fits : Fits literals) (fits' : Fits distances) {token : Token}
    (covered : token.IsCovered literals distances) :
    token.IsCoded (codesFor literals) (codesFor distances) (Decoder.ofLengths literals).find (Decoder.ofLengths distances).find := by
  rw [funext (Decoder.find_ofLengths literals), funext (Decoder.find_ofLengths distances)]
  unfold Token.IsCovered at covered
  unfold Token.IsCoded
  split
  · next literal =>
    rw [ite_eq_left literal] at covered
    exact isCode_codesFor fits covered
  · next copy =>
    rw [ite_eq_right copy] at covered
    exact ⟨isCode_codesFor fits covered.1, isCode_codesFor fits' covered.2⟩

/-- A block is read again if its codes are for all symbols that occur in it. -/
theorem symbols_putTokens {literals distances : Array UInt8} (fits : Fits literals) (fits' : Fits distances) {tokens : Array Token}
    (covered : ∀ token ∈ tokens, token.IsCovered literals distances) (ends : literals[endOfBlock]!.toNat ≠ 0) {out all data : ByteArray}
    {writer : BitWriter} {most : Nat} (sound : writer.IsSound) (stand : Stand all tokens.toList out) (few : all.size ≤ most) :
    let last := putTokens (codesFor literals) (codesFor distances) tokens writer
    last.IsSound ∧ (last.IsIn data → writer.IsIn data ∧
      symbols (.ofLengths literals) (.ofLengths distances) data (data.size * 8) most writer.length out = { out := all, result := .ok last.length }) := by
  obtain ⟨sound, read⟩ := symbols_tokens (data := data) (literals' := .ofLengths literals) (distances' := .ofLengths distances) sound stand
    (fun token here => isCoded_of_isCovered fits fits' (covered token (Array.mem_toList_iff.1 here))) few
  have ends := isCode_codesFor fits ends
  rw [← funext (Decoder.find_ofLengths literals)] at ends
  obtain ⟨sound, read'⟩ := symbols_end (data := data) (distances' := .ofLengths distances) sound ends few
  dsimp only
  unfold putTokens
  rw [← Array.foldl_toList]
  refine ⟨sound, fun isIn => ?_⟩
  obtain ⟨isIn, same'⟩ := read' isIn
  obtain ⟨isIn, same⟩ := read isIn
  exact ⟨isIn, same.trans same'⟩

theorem Stand.sound {all out : ByteArray} {tokens : List Token} (stand : Stand all tokens out) : ∀ token ∈ tokens, ∃ size, token.IsSound size := by
  induction tokens generalizing out with
  | nil => exact fun _ none => absurd none List.not_mem_nil
  | cons token tokens ih => exact List.forall_mem_cons.2 ⟨⟨_, stand.1⟩, ih stand.2⟩

/-- Every symbol that occurs is counted, and the one for the end. -/
theorem countSymbols_spec {tokens : Array Token} (sound : ∀ token ∈ tokens.toList, ∃ size, token.IsSound size) :
    let counts := countSymbols tokens
    (counts.1.size = 286 ∧ counts.2.size = 30) ∧ counts.1[endOfBlock]! ≠ 0 ∧ ∀ token ∈ tokens.toList,
      if token.isLiteral then counts.1[token.raw.toNat]! ≠ 0
      else counts.1[257 + lengthRange token.length]! ≠ 0 ∧ counts.2[distanceRange token.distance]! ≠ 0 := by
  have apart (tokens : List Token) (literals distances : Array Nat) :
      tokens.foldl (init := (literals, distances)) (fun (literals, distances) token =>
        if token.isLiteral then (literals.modify token.raw.toNat (· + 1), distances)
        else (literals.modify (257 + lengthRange token.length) (· + 1), distances.modify (distanceRange token.distance) (· + 1))) =
      (tokens.foldl (fun counts token =>
          counts.modify (if token.isLiteral then token.raw.toNat else 257 + lengthRange token.length) (· + 1)) literals,
        (tokens.filter (!·.isLiteral)).foldl (fun counts token => counts.modify (distanceRange token.distance) (· + 1)) distances) := by
    induction tokens generalizing literals distances with
    | nil => rfl
    | cons token tokens ih =>
      rw [List.foldl_cons, List.foldl_cons, List.filter_cons]
      by_cases literal : token.isLiteral = true <;> simp only [literal] <;> exact ih _ _
  unfold countSymbols
  rw [← Array.foldl_toList, apart]
  obtain ⟨size, more, all⟩ := counted (fun token : Token => if token.isLiteral then token.raw.toNat else 257 + lengthRange token.length)
    tokens.toList ((Array.replicate 286 0).set! endOfBlock 1)
  obtain ⟨size', -, all'⟩ := counted (fun token : Token => distanceRange token.distance) (tokens.toList.filter (!·.isLiteral)) (Array.replicate 30 0)
  rw [show ((Array.replicate 286 0).set! endOfBlock 1).size = 286 by simp] at size all
  rw [Array.size_replicate] at size' all'
  dsimp only
  refine ⟨⟨size, size'⟩, Nat.ne_of_gt (Nat.lt_of_lt_of_le ?_ (more endOfBlock)), fun token here => ?_⟩
  · rw [getElem!_set! (by simp [endOfBlock]), ite_eq_left rfl]
    exact Nat.one_pos
  · obtain ⟨_, sound⟩ := sound token here
    unfold Token.IsSound at sound
    have first := all token here
    split at sound
    · next literal =>
      simp only [literal, ite_true] at first ⊢
      exact first (by omega)
    · next copy =>
      simp only [copy] at first ⊢
      have range := (lengthRange_spec sound.1.1 sound.1.2).1
      have range' := (distanceRange_spec sound.2.1.1 sound.2.1.2).1
      exact ⟨first (by simp; omega), all' token (by simp [here, copy]) (by omega)⟩

/-! ## The codes that every reader knows -/

theorem among_append (one other : Array UInt8) (length : Nat) :
    among (one ++ other) length (one ++ other).size = among one length one.size + among other length other.size := by
  rw [Array.size_append]
  generalize other.size = stop
  induction stop with
  | zero => exact among_congr fun i less => by grind
  | succ stop ih =>
    rw [← Nat.add_assoc, among, ih, among, Nat.add_assoc, show (one ++ other)[one.size + stop]! = other[stop]! by grind]

theorem among_same (count : Nat) (item : UInt8) (length : Nat) :
    among (.replicate count item) length (Array.replicate count item).size = if item.toNat = length then count else 0 := by
  have go (stop : Nat) (inside : stop ≤ count) : among (.replicate count item) length stop = if item.toNat = length then stop else 0 := by
    induction stop with
    | zero => rw [among]; split <;> rfl
    | succ stop ih =>
      rw [among, ih (Nat.le_of_succ_le inside), getElem!_replicate, ite_eq_left (Nat.lt_of_succ_le inside)]
      split <;> rfl
  rw [Array.size_replicate]
  exact go count (Nat.le_refl _)

theorem size_fixedLiteralLengths : fixedLiteralLengths.size = 288 := by
  simp only [fixedLiteralLengths, Array.size_append, Array.size_replicate]

theorem mem_fixedLiteralLengths {symbol : Nat} (inside : symbol < 288) :
    fixedLiteralLengths[symbol]! = 7 ∨ fixedLiteralLengths[symbol]! = 8 ∨ fixedLiteralLengths[symbol]! = 9 := by
  have here {lengths : Array UInt8} (inside : symbol < lengths.size) : lengths[symbol]! ∈ lengths := by
    rw [getElem!_pos lengths symbol inside]
    exact Array.getElem_mem inside
  replace here := here (Nat.lt_of_lt_of_eq inside size_fixedLiteralLengths.symm)
  generalize fixedLiteralLengths[symbol]! = length at here ⊢
  simp only [fixedLiteralLengths, Array.mem_append, Array.mem_replicate] at here
  grind

theorem fixedLiteralLengths_ne_zero {symbol : Nat} (inside : symbol < 288) : fixedLiteralLengths[symbol]!.toNat ≠ 0 := by
  rcases mem_fixedLiteralLengths inside with same | same | same <;> rw [same] <;> decide

theorem fits_fixedLiteralLengths : Fits fixedLiteralLengths := by
  have size := size_fixedLiteralLengths
  refine ⟨by rw [size]; decide, fun symbol => ?_, ?_⟩
  · by_cases inside : symbol < 288
    · rcases mem_fixedLiteralLengths inside with same | same | same <;> rw [same] <;> decide
    · rw [getElem!_neg _ _ (by rwa [size])]
      decide
  · intro length some short
    let counts (length : Nat) : Nat :=
      (if 8 = length then 144 else 0) + (if 9 = length then 112 else 0) + (if 7 = length then 24 else 0) + if 8 = length then 8 else 0
    have all (length : Nat) : among fixedLiteralLengths length fixedLiteralLengths.size = counts length := by
      simp only [fixedLiteralLengths, among_append, among_same]
      rfl
    rw [before_congr 2 fun shorter _ _ => all shorter, all]
    exact (show ∀ length, length < 16 → 0 < length → before 2 counts length + counts length ≤ 2 ^ length by decide)
      length (Nat.lt_succ_of_le short) some

theorem mem_fixedDistanceLengths {symbol : Nat} (inside : symbol < 30) : fixedDistanceLengths[symbol]! = 5 := by
  rw [fixedDistanceLengths, getElem!_replicate, ite_eq_left inside]

theorem fits_fixedDistanceLengths : Fits fixedDistanceLengths := by
  have size : fixedDistanceLengths.size = 30 := by rw [fixedDistanceLengths, Array.size_replicate]
  refine ⟨by rw [size]; decide, fun symbol => ?_, ?_⟩
  · by_cases inside : symbol < 30
    · rw [mem_fixedDistanceLengths inside]
      decide
    · rw [getElem!_neg _ _ (by rwa [size])]
      decide
  · intro length some short
    let counts (length : Nat) : Nat := if 5 = length then 30 else 0
    have all (length : Nat) : among fixedDistanceLengths length fixedDistanceLengths.size = counts length := among_same 30 5 length
    rw [before_congr 2 fun shorter _ _ => all shorter, all]
    exact (show ∀ length, length < 16 → 0 < length → before 2 counts length + counts length ≤ 2 ^ length by decide)
      length (Nat.lt_succ_of_le short) some

/-! ## Any block -/

/-- A block with codes. -/
theorem written_tokens {writer writer' : BitWriter} {literals distances : Array UInt8} (fits : Fits literals) (fits' : Fits distances)
    {tokens : Array Token} (covered : ∀ token ∈ tokens, token.IsCovered literals distances) (ends : literals[endOfBlock]!.toNat ≠ 0)
    {all out : ByteArray} {isLast : Bool} (stand : Stand all tokens.toList out) (sound : writer'.IsSound)
    (read : ∀ {stream}, writer'.IsIn stream → writer.IsIn stream ∧ writer.length < stream.size * 8 ∧ isLastBlock stream writer.length = isLast ∧
      ∀ most, block stream (stream.size * 8) most writer.length out =
        symbols (.ofLengths literals) (.ofLengths distances) stream (stream.size * 8) most writer'.length out) :
    Written writer (putTokens (codesFor literals) (codesFor distances) tokens writer') out all isLast := by
  refine ⟨(symbols_putTokens (data := .empty) fits fits' covered ends sound stand (Nat.le_refl _)).1, fun {stream most} isIn few => ?_⟩
  obtain ⟨isIn, same⟩ := (symbols_putTokens (data := stream) fits fits' covered ends sound stand few).2 isIn
  obtain ⟨isIn, inside, last, same'⟩ := read isIn
  exact ⟨isIn, blocks_eq ((same' most).trans same) last inside few⟩

theorem written_putBlock {data before out : ByteArray} {start stop : Nat} {tokens : Array Token} {isLast : Bool} {writer : BitWriter}
    (sound : writer.IsSound) (stand : Stand (before ++ data.extract 0 stop) tokens.toList out) (inside : stop ≤ data.size)
    (stored : stop - start < 4 * tokens.size → out = before ++ data.extract 0 start ∧ start ≤ stop) :
    Written writer (putBlock data start stop tokens isLast writer) out (before ++ data.extract 0 stop) isLast := by
  obtain ⟨⟨size, size'⟩, ends, covered⟩ := countSymbols_spec stand.sound
  unfold putBlock
  dsimp only
  split
  · next short =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at short
    obtain ⟨rfl, first⟩ := stored short.2
    exact written_putStored before sound first inside
  · split
    · obtain ⟨sound', length, read⟩ := head_spec sound (bits := 2 ||| if isLast then 1 else 0) (isLast := isLast) (kind := 1) (by decide)
        (by cases isLast <;> rfl)
      refine written_tokens fits_fixedLiteralLengths fits_fixedDistanceLengths (fun token here => ?_) ?_ stand sound' fun isIn => ?_
      · obtain ⟨_, token_sound⟩ := stand.sound token (Array.mem_toList_iff.2 here)
        unfold Token.IsSound at token_sound
        unfold Token.IsCovered
        split at token_sound
        · next literal =>
          rw [ite_eq_left literal]
          exact fixedLiteralLengths_ne_zero (by omega)
        · next copy =>
          have range := (lengthRange_spec token_sound.1.1 token_sound.1.2).1
          have range' := (distanceRange_spec token_sound.2.1.1 token_sound.2.1.2).1
          rw [ite_eq_right copy, mem_fixedDistanceLengths (by omega)]
          exact ⟨fixedLiteralLengths_ne_zero (by omega), by decide⟩
      · exact fixedLiteralLengths_ne_zero (by decide)
      · obtain ⟨isIn, inside, last, kind⟩ := read isIn
        refine ⟨isIn, by omega, last, fun most => ?_⟩
        unfold block
        rw [kind, length]
        rfl
    · obtain ⟨sound', length, read⟩ := head_spec sound (bits := 4 ||| if isLast then 1 else 0) (isLast := isLast) (kind := 2) (by decide)
        (by cases isLast <;> rfl)
      obtain ⟨header, ⟨fits, used⟩, fits', used'⟩ := header_spec size size'
      refine written_tokens fits fits' (fun token here => ?_) (used _ ends) stand (header.read sound' .empty).1 fun {stream} isIn => ?_
      · have := covered token (Array.mem_toList_iff.2 here)
        unfold Token.IsCovered
        split at this
        · next literal =>
          rw [ite_eq_left literal]
          exact used _ this
        · next copy =>
          rw [ite_eq_right copy]
          exact ⟨used _ this.1, used' _ this.2⟩
      · obtain ⟨isIn, codes⟩ := (header.read sound' stream).2 isIn
        obtain ⟨isIn, inside, last, kind⟩ := read isIn
        refine ⟨isIn, by omega, last, fun most => ?_⟩
        rw [length] at codes
        unfold block
        rw [kind]
        simp only [codes]

end Pdf.Flate
