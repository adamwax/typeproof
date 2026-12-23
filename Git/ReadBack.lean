import Git.Pack
import Pdf.Flate.ReadBack

/-! What is packed for Git is read back as it was, wherever it stands in a pack. -/

namespace Git

/-! ## Packed data -/

private theorem getElem?_middle (before rest : ByteArray) (byte : UInt8) (bytes : List UInt8) :
    (before ++ (byte :: bytes).toByteArray ++ rest)[before.size]? = some byte := by
  rw [getElem?_pos _ _ (by simp [ByteArray.size_append]; omega), Collab.Codec.getElem_between]

/-- Two bytes before what can be unpacked, and a checksum behind it. -/
private theorem inflate?_eq {flags : UInt8} (right : ((0x78 : UInt8) &&& 15 == 8 && flags &&& 32 == 0 &&
      ((0x78 : UInt8).toNat * 256 + flags.toNat) % 31 == 0) = true) {body data : ByteArray} (isRead : Pdf.Flate.IsReadAs body data)
    (before rest : ByteArray) :
    let packed := ⟨#[0x78, flags]⟩ ++ body ++ Store.pushBigEndian .empty (Pdf.adler32 data).toNat 4
    inflate? (before ++ packed ++ rest) before.size data.size = some (data, before.size + packed.size) := by
  intro packed
  let start : ByteArray := ⟨#[0x78, flags]⟩
  have two : start.size = 2 := rfl
  have whole : before ++ packed ++ rest = Store.pushBigEndian (before ++ start ++ body) (Pdf.adler32 data).toNat 4 ++ rest := by
    rw [← ByteArray.append_empty (b := before ++ start ++ body), ← Store.append_pushBigEndian]
    simp only [packed, start, ByteArray.append_assoc]
  have size : packed.size = 2 + body.size + 4 := by
    simp only [packed, ByteArray.size_append, Store.size_pushBigEndian, ByteArray.size_empty]
    exact congrArg (· + body.size + 4) two
  have byte (i : Nat) (less : i < 2) : (before ++ packed ++ rest)[before.size + i]? = start[i]? := by
    rw [getElem?_pos _ _ (by simp only [ByteArray.size_append]; omega), getElem?_pos start i less]
    congr 1
    simp only [packed, ByteArray.append_assoc]
    rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_append_left (by simp only [Nat.add_sub_cancel_left]; exact less)]
    simp only [Nat.add_sub_cancel_left]
    rfl
  obtain ⟨stop, read, ends⟩ := isRead (before ++ start) (Store.pushBigEndian .empty (Pdf.adler32 data).toNat 4 ++ rest) (Nat.le_refl _)
  rw [← ByteArray.append_assoc, Store.append_pushBigEndian, ByteArray.append_empty, ← whole, ByteArray.size_append, two] at read
  rw [ByteArray.size_append, two] at ends
  have sum : Store.readBigEndian (before ++ packed ++ rest) ((stop + 7) / 8) 4 = (Pdf.adler32 data).toNat := by
    rw [whole, ends, ← two, ← ByteArray.size_append, ← ByteArray.size_append, Store.readBigEndian_pushBigEndian, Nat.zero_mul, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Pdf.adler32 data).toNat_lt
  have inside : (stop + 7) / 8 + 4 ≤ (before ++ packed ++ rest).size := by
    simp only [ByteArray.size_append]
    omega
  unfold inflate?
  rw [show (before ++ packed ++ rest)[before.size]? = some 0x78 from byte 0 (by decide), show (before ++ packed ++ rest)[before.size + 1]? = some flags from
    byte 1 (by decide)]
  simp only [Option.bind_eq_bind, Option.bind_some, right, read, guard, sum, BEq.rfl, decide_eq_true inside, Bool.and_self]
  rw [show before.size + packed.size = (stop + 7) / 8 + 4 by omega]
  rfl

theorem inflate?_compress (before data rest : ByteArray) (small : data.size < USize.size) :
    inflate? (before ++ Pdf.compress data ++ rest) before.size data.size = some (data, before.size + (Pdf.compress data).size) := by
  rw [Pdf.compress_eq]
  exact inflate?_eq (by decide) (Pdf.Flate.isReadAs_deflateTo data {} small) before rest

/-- Data that is packed as it is. -/
theorem inflate?_wrapped (before data rest : ByteArray) :
    inflate? (before ++ wrapped data ++ rest) before.size data.size = some (data, before.size + (wrapped data).size) := by
  have : wrapped data = ⟨#[0x78, 0x01]⟩ ++ (Pdf.Flate.putStored data 0 data.size true {}).finish ++
      Store.pushBigEndian .empty (Pdf.adler32 data).toNat 4 := by
    rw [← Pdf.Flate.BitWriter.finish_after, ← Pdf.Flate.putStored_after, Store.append_pushBigEndian, ByteArray.append_empty]
    unfold wrapped
    dsimp only
    rw [show ∀ capacity (start : ByteArray), ByteArray.emptyWithCapacity capacity ++ start = start from fun _ _ => ByteArray.empty_append]
    rfl
  rw [this]
  exact inflate?_eq (by decide) (Pdf.Flate.isReadAs_putStored data) before rest

/-! ## Entries -/

private theorem readNat_natBytes (value : Nat) (before rest : ByteArray) :
    Collab.Codec.readNat (before ++ Collab.Codec.natBytes value ++ rest) before.size =
      some (value, before.size + (Collab.Codec.natBytes value).size) := Collab.Codec.read_bytes value before rest

/-- The first bytes of an entry, which have its size and what it is. -/
private theorem read_start {number : Nat} (few : number < 8) (size : Nat) (before rest : ByteArray) :
    let first := number * 16 + size % 16
    let out : ByteArray :=
      if size < 16 then ⟨#[first.toUInt8]⟩ else Collab.Codec.natBytes (size / 16) ⟨#[(first + 128).toUInt8]⟩
    ∃ byte more, (before ++ out ++ rest)[before.size]? = some byte ∧
      (if byte.toNat < 128 then some (0, before.size + 1) else Collab.Codec.readNat (before ++ out ++ rest) (before.size + 1)) =
        some (more, before.size + out.size) ∧
      byte.toNat % 16 + 16 * more = size ∧ byte.toNat / 16 % 8 = number := by
  dsimp only
  split
  · refine ⟨_, 0, getElem?_middle before rest _ [], ?_, ?_⟩
    · rw [ite_eq_left (by simp; omega)]
      rfl
    · simp
      omega
  · next large =>
    have byte : ((number * 16 + size % 16 + 128).toUInt8).toNat = number * 16 + size % 16 + 128 := by simp; omega
    have joined : Collab.Codec.natBytes (size / 16) ⟨#[(number * 16 + size % 16 + 128).toUInt8]⟩ =
        [(number * 16 + size % 16 + 128).toUInt8].toByteArray ++ Collab.Codec.natBytes (size / 16) := by
      rw [Collab.Codec.natBytes_eq, Collab.Codec.natBytes_eq, ByteArray.empty_append]
      rfl
    have read := readNat_natBytes (size / 16) (before ++ [(number * 16 + size % 16 + 128).toUInt8].toByteArray) rest
    rw [joined]
    refine ⟨(number * 16 + size % 16 + 128).toUInt8, size / 16, ?_, ?_, ?_⟩
    · have := getElem?_middle before (Collab.Codec.natBytes (size / 16) ++ rest) (number * 16 + size % 16 + 128).toUInt8 []
      rwa [← ByteArray.append_assoc, ByteArray.append_assoc (a := before)] at this
    · rw [ite_eq_right (by omega), ← ByteArray.append_assoc]
      rw [ByteArray.size_append, show ∀ byte : UInt8, [byte].toByteArray.size = 1 from fun _ => rfl] at read
      rw [read, ByteArray.size_append, show ∀ byte : UInt8, [byte].toByteArray.size = 1 from fun _ => rfl, Nat.add_assoc]
    · rw [byte]
      omega

private theorem readEntry?_eq {pack : ByteArray} {start position more : Nat} {byte : UInt8} (first : pack[start]? = some byte)
    (number : (if byte.toNat < 128 then some (0, start + 1) else Collab.Codec.readNat pack (start + 1)) = some (more, position)) :
    readEntry? pack start =
      match byte.toNat / 16 % 8 with
      | 1 => some { form := .whole .commit, size := byte.toNat % 16 + 16 * more, data := position }
      | 2 => some { form := .whole .tree, size := byte.toNat % 16 + 16 * more, data := position }
      | 3 => some { form := .whole .blob, size := byte.toNat % 16 + 16 * more, data := position }
      | 4 => some { form := .whole .tag, size := byte.toNat % 16 + 16 * more, data := position }
      | 7 => (Id.read? pack position).map fun base => { form := .delta base, size := byte.toNat % 16 + 16 * more, data := position + 20 }
      | _ => readEntry? pack start := by
  unfold readEntry?
  simp only [first, Option.bind_eq_bind, Option.bind_some]
  generalize byte.toNat / 16 % 8 = kind
  split at number
  · next small =>
    cases number
    simp only [ite_eq_left small]
    split <;> first | rfl | (cases Id.read? pack _ <;> rfl) | (split <;> simp_all)
  · next large =>
    simp only [ite_eq_right large, number, Option.bind_some]
    split <;> first | rfl | (cases Id.read? pack _ <;> rfl) | (split <;> simp_all)

private theorem read?_bytes (id : Id) (before rest : ByteArray) : Id.read? (before ++ id.bytes ++ rest) before.size = some id := by
  have := ByteArray.extract_middle before id.bytes rest
  rw [id.size_bytes] at this
  unfold Id.read?
  simp only [this, id.size_bytes, dite_true]

/-- What stands before the packed data of an entry is read as it was written. -/
theorem readEntry?_entryStart (form : Kind ⊕ Id) (size : Nat) (before rest : ByteArray) :
    readEntry? (before ++ entryStart form size ++ rest) before.size =
      some { form := form.elim .whole .delta, size, data := before.size + (entryStart form size).size } := by
  unfold entryStart
  cases form with
  | inl kind =>
    obtain ⟨byte, more, first, number, size', kind'⟩ := read_start (number := kind.number) (by cases kind <;> decide) size before rest
    dsimp only at first number ⊢
    rw [readEntry?_eq first number, size', kind']
    cases kind <;> rfl
  | inr base =>
    obtain ⟨byte, more, first, number, size', kind'⟩ := read_start (number := 7) (by decide) size before (base.bytes ++ rest)
    dsimp only at first number ⊢
    generalize (if size < 16 then _ else _ : ByteArray) = out at *
    rw [show before ++ (out ++ base.bytes) ++ rest = before ++ out ++ (base.bytes ++ rest) by simp only [ByteArray.append_assoc],
      readEntry?_eq first number, size', kind']
    rw [← ByteArray.append_assoc, ← ByteArray.size_append, read?_bytes, ByteArray.size_append, ByteArray.size_append, base.size_bytes, Nat.add_assoc]
    rfl

/-! ## Objects -/

private theorem read_entry (form : Kind ⊕ Id) {packed data : ByteArray}
    (isRead : ∀ before rest, inflate? (before ++ packed ++ rest) before.size data.size = some (data, before.size + packed.size))
    (before rest : ByteArray) :
    let entry := entryStart form data.size ++ packed
    let pack := before ++ entry ++ rest
    ∃ found, readEntry? pack before.size = some found ∧ found.form = form.elim .whole .delta ∧
      inflate? pack found.data found.size = some (data, before.size + entry.size) := by
  have found := readEntry?_entryStart form data.size before (packed ++ rest)
  have read := isRead (before ++ entryStart form data.size) rest
  simp only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] at found read ⊢
  exact ⟨_, found, rfl, read⟩

/-- An object comes out of its entry as it went in, and the next entry begins where this one ends. -/
theorem read_wholeEntry (kind : Kind) (content before rest : ByteArray) (small : content.size < USize.size) :
    let pack := before ++ wholeEntry kind content ++ rest
    ∃ entry, readEntry? pack before.size = some entry ∧ entry.form = .whole kind ∧
      inflate? pack entry.data entry.size = some (content, before.size + (wholeEntry kind content).size) :=
  read_entry (.inl kind) (inflate?_compress · content · small) before rest

/-- The same for a picture, which is only wrapped. -/
theorem read_wrapped (content before rest : ByteArray) :
    let entry := entryStart (.inl .blob) content.size ++ wrapped content
    let pack := before ++ entry ++ rest
    ∃ found, readEntry? pack before.size = some found ∧ found.form = .whole .blob ∧
      inflate? pack found.data found.size = some (content, before.size + entry.size) :=
  read_entry (.inl .blob) (inflate?_wrapped · content ·) before rest

/-- An object that is kept as a delta of another is made from that again. -/
theorem read_deltaEntry (base : Id) {other content delta : ByteArray} (made : Delta.make? other content = some delta) (before rest : ByteArray)
    (small : delta.size < USize.size) {most : Nat} (few : content.size ≤ most) :
    let pack := before ++ deltaEntry base delta ++ rest
    ∃ entry, readEntry? pack before.size = some entry ∧ entry.form = .delta base ∧
      inflate? pack entry.data entry.size = some (delta, before.size + (deltaEntry base delta).size) ∧
        Delta.apply other delta most = .ok content := by
  obtain ⟨entry, found, form, read⟩ := read_entry (.inr base) (inflate?_compress · delta · small) before rest
  exact ⟨entry, found, form, read, Delta.apply_of_le few (Delta.apply_of_make? made)⟩

/-! ## Packs -/

private theorem pushBigEndian_eq (out : ByteArray) (value count : Nat) :
    Store.pushBigEndian out value count = out ++ Store.pushBigEndian .empty value count := by
  rw [Store.append_pushBigEndian, ByteArray.append_empty]

private theorem packStart_eq (count : Nat) :
    packStart count = "PACK".toUTF8 ++ (Store.pushBigEndian .empty 2 4 ++ Store.pushBigEndian .empty count 4) := by
  rw [packStart, pushBigEndian_eq _ count, pushBigEndian_eq _ 2, ByteArray.append_assoc]

/-- The entries of a pack are found, and how many there are. -/
theorem openPack?_packStart {count : Nat} (few : count < 2 ^ 32) (before entries : ByteArray) :
    let pack := packStart count ++ entries
    openPack? (before ++ pack ++ Store.sha1 pack) before.size = some (count, before.size + 12, before.size + pack.size) := by
  intro pack
  generalize sum : Store.sha1 pack = hash
  have twenty : hash.size = 20 := by rw [← sum, Store.size_sha1]
  have four : "PACK".toUTF8.size = 4 := by decide
  have twelve : (packStart count).size = 12 := by simp only [packStart, Store.size_pushBigEndian, four]
  have size : (before ++ pack ++ hash).size = before.size + pack.size + 20 := by simp only [ByteArray.size_append, twenty]
  have long : 12 ≤ pack.size := by simp only [pack, ByteArray.size_append, twelve]; omega
  have name : (before ++ pack ++ hash).extract before.size (before.size + 4) = "PACK".toUTF8 := by
    have := ByteArray.extract_middle before "PACK".toUTF8 (Store.pushBigEndian .empty 2 4 ++ Store.pushBigEndian .empty count 4 ++ entries ++ hash)
    rw [four] at this
    rw [← this]
    simp only [pack, packStart_eq, ByteArray.append_assoc]
  have version : Store.readBigEndian (before ++ pack ++ hash) (before.size + 4) 4 = 2 := by
    have := Store.readBigEndian_pushBigEndian (before ++ "PACK".toUTF8) (Store.pushBigEndian .empty count 4 ++ entries ++ hash) 2 4 0
    rw [ByteArray.size_append, four] at this
    rw [← show 0 * 256 ^ 4 + 2 % 256 ^ 4 = 2 by decide, ← this]
    simp only [pack, packStart_eq, pushBigEndian_eq (before ++ _), ByteArray.append_assoc]
  have number : Store.readBigEndian (before ++ pack ++ hash) (before.size + 8) 4 = count := by
    have := Store.readBigEndian_pushBigEndian (before ++ Store.pushBigEndian "PACK".toUTF8 2 4) (entries ++ hash) count 4 0
    rw [ByteArray.size_append, Store.size_pushBigEndian, four, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt few] at this
    rw [← this]
    simp only [pack, packStart, ← Store.append_pushBigEndian, ByteArray.append_assoc]
  have body : (before ++ pack ++ hash).extract before.size (before.size + pack.size) = pack := ByteArray.extract_middle before pack hash
  have rest : (before ++ pack ++ hash).extract (before.size + pack.size) (before.size + pack.size + 20) = hash := by
    have := ByteArray.extract_middle (before ++ pack) hash .empty
    rwa [ByteArray.append_empty, ByteArray.size_append, twenty] at this
  unfold openPack?
  rw [size, Nat.add_sub_cancel]
  simp only [version, number, name, body, rest, sum, BEq.rfl, guard, Bool.and_true, Bool.true_or, decide_eq_true (show before.size + 12 ≤ before.size + pack.size by omega)]
  rfl

end Git
