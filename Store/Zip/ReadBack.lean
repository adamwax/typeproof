import Pdf.Flate.ReadBack
import Store.Zip

/-! The files of a zip are read back as they were written. -/

namespace Store.Zip

/-! ## Numbers -/

/-- How many bytes numbers take. -/
def widths (numbers : List (Nat × Nat)) : Nat := (numbers.map (·.2)).sum

theorem put_one (out : ByteArray) (number count : Nat) :
    put out [(number, count + 1)] = (put out [(number, count)]).push (number >>> (8 * count)).toUInt8 := by
  simp only [put, List.foldl_cons, List.foldl_nil, List.range_succ, List.foldl_append]

theorem put_cons (out : ByteArray) (number : Nat × Nat) (numbers : List (Nat × Nat)) :
    put out (number :: numbers) = put (put out [number]) numbers := rfl

theorem append_put (before out : ByteArray) (numbers : List (Nat × Nat)) : before ++ put out numbers = put (before ++ out) numbers := by
  induction numbers generalizing out with
  | nil => rfl
  | cons number numbers ih =>
    obtain ⟨number, count⟩ := number
    have one : before ++ put out [(number, count)] = put (before ++ out) [(number, count)] := by
      induction count with
      | zero => rfl
      | succ count ih => rw [put_one, ByteArray.append_push, ih, put_one]
    exact (ih _).trans (congrArg (put · numbers) one)

theorem put_eq (out : ByteArray) (numbers : List (Nat × Nat)) : put out numbers = out ++ put .empty numbers := by
  rw [append_put, ByteArray.append_empty]

theorem put_append (front back : List (Nat × Nat)) : put .empty (front ++ back) = put .empty front ++ put .empty back := by
  rw [append_put, ByteArray.append_empty]
  exact List.foldl_append

theorem size_put (out : ByteArray) (numbers : List (Nat × Nat)) : (put out numbers).size = out.size + widths numbers := by
  induction numbers generalizing out with
  | nil => rfl
  | cons number numbers ih =>
    obtain ⟨number, count⟩ := number
    have one : (put out [(number, count)]).size = out.size + count := by
      induction count with
      | zero => rfl
      | succ count ih => rw [put_one, ByteArray.size_push, ih, Nat.add_assoc]
    rw [put_cons, ih, one, widths, widths, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem foldr_eq (value : Nat → Nat) (first : Nat) (places : List Nat) :
    places.foldr (init := first) (fun i rest => rest * 256 + value i) =
      places.foldr (init := 0) (fun i rest => rest * 256 + value i) + 256 ^ places.length * first := by
  induction places with
  | nil => simp
  | cons place places ih =>
    rw [List.foldr_cons, ih, List.foldr_cons, List.length_cons, Nat.pow_succ]
    grind

theorem get_succ (data : ByteArray) (start count : Nat) :
    get data start (count + 1) = get data start count + 256 ^ count * (data[start + count]?.getD 0).toNat := by
  rw [get, List.range_succ, List.foldr_append, foldr_eq, List.length_range]
  simp [get]

private theorem getElem?_middle (before rest : ByteArray) (byte : UInt8) : (before.push byte ++ rest)[before.size]? = some byte := by
  rw [getElem?_pos _ _ (by simp only [ByteArray.size_append, ByteArray.size_push]; omega),
    ByteArray.getElem_append_left (by simp only [ByteArray.size_push]; omega)]
  exact congrArg some Array.getElem_push_eq

theorem get_put_one (before rest : ByteArray) (number count : Nat) :
    get (put before [(number, count)] ++ rest) before.size count = number % 256 ^ count := by
  induction count generalizing rest with
  | zero => simp [get, Nat.mod_one]
  | succ count ih =>
    have same : put before [(number, count + 1)] ++ rest = put before [(number, count)] ++ ([(number >>> (8 * count)).toUInt8].toByteArray ++ rest) := by
      rw [put_one, ← ByteArray.append_assoc, ByteArray.append_toByteArray_singleton]
    have size : before.size + count = (put before [(number, count)]).size := by simp [size_put, widths]
    rw [get_succ, size, put_one, getElem?_middle, ← put_one, same, ih, Nat.mod_pow_succ]
    simp [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- A number that stands among others. -/
theorem get_put (before rest : ByteArray) (front back : List (Nat × Nat)) (number count : Nat) :
    get (before ++ put .empty (front ++ (number, count) :: back) ++ rest) (before.size + widths front) count = number % 256 ^ count := by
  have := get_put_one (put before front) (put .empty back ++ rest) number count
  rw [size_put] at this
  rw [← this, ← List.singleton_append (l := back), put_append, put_append, put_eq (put before front), put_eq before]
  simp only [ByteArray.append_assoc]

/-- A number of a record. -/
theorem get_record (before name rest : ByteArray) (numbers : List (Nat × Nat)) (i : Nat) {offset value count : Nat}
    (place : widths (numbers.take i) = offset) (found : numbers[i]? = some (value, count)) :
    get (before ++ (put .empty numbers ++ name) ++ rest) (before.size + offset) count = value % 256 ^ count := by
  obtain ⟨less, found⟩ := List.getElem?_eq_some_iff.mp found
  have := get_put before (name ++ rest) (numbers.take i) (numbers.drop (i + 1)) value count
  rw [← found, ← List.drop_eq_getElem_cons less, List.take_append_drop, place] at this
  rw [← this]
  simp only [ByteArray.append_assoc]

theorem size_record (numbers : List (Nat × Nat)) (name : ByteArray) : (put .empty numbers ++ name).size = widths numbers + name.size := by
  rw [ByteArray.size_append, size_put, ByteArray.size_empty, Nat.zero_add]

/-! ## Paths -/

theorem decodeName_toUTF8 (path : String) : decodeName path.toUTF8 = path := by
  have : String.fromUTF8? path.toUTF8 = some path := by
    unfold String.fromUTF8?
    split
    · rfl
    · next wrong => exact (wrong path.isValidUTF8).elim
  rw [decodeName, this, Option.getD_some]

/-- The path of a file or folder of a project, by the names that lead to it. -/
def pathOf (names : List String) (isFolder : Bool) : String := "/".intercalate names ++ if isFolder then "/" else ""

private theorem of_nameAllowed {name : String} (allowed : Collab.nameAllowed name) : name ≠ "" ∧ name ≠ "." ∧ '/' ∉ name.toList := by
  simp only [Collab.nameAllowed, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at allowed
  exact ⟨allowed.1.1.1, allowed.1.1.2, fun mem => (allowed.2 _ mem).1 rfl⟩

/-- The reader leaves the paths of a project as they are. -/
theorem cleanPath_pathOf {names : List String} (some : names ≠ []) (allowed : ∀ name ∈ names, Collab.nameAllowed name) (isFolder : Bool) :
    cleanPath (pathOf names isFolder) false = .ok (pathOf names isFolder) := by
  have whole : pathOf names isFolder = (String.singleton '/').intercalate (names ++ if isFolder then [""] else []) := by
    cases isFolder with
    | false => simp [pathOf]
    | true =>
      simp only [pathOf, ite_true]
      rw [String.intercalate_append_of_ne_nil some (by simp), String.intercalate_singleton, String.append_empty]
      rfl
  have parts : (((pathOf names isFolder).split '/').toList.map (·.copy)).filter (fun part => part != "" && part != ".") = names := by
    rw [whole, String.toList_split_intercalate, ite_eq_right (by simp [some]), List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
    · cases isFolder <;> simp
    · intro name mem
      have := of_nameAllowed (allowed name mem)
      simp [this.1, this.2.1]
    · intro name mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (of_nameAllowed (allowed name mem)).2.2
      · cases isFolder <;> simp_all
  have start : (pathOf names isFolder).startsWith '/' = false := by
    obtain ⟨first, others, rfl⟩ := List.exists_cons_of_ne_nil some
    have ⟨after, eq⟩ : ∃ after, pathOf (first :: others) isFolder = first ++ after := by
      cases others with
      | nil => exact ⟨_, by rw [pathOf, String.intercalate_singleton]⟩
      | cons => exact ⟨_, by rw [pathOf, String.intercalate_cons_cons, String.append_assoc, String.append_assoc]⟩
    have := of_nameAllowed (allowed first (List.mem_cons_self ..))
    obtain ⟨c, more, eq'⟩ := List.exists_cons_of_ne_nil (mt String.toList_eq_nil_iff.mp this.1)
    rw [eq, String.startsWith_char_eq_head?, String.toList_append, eq']
    have : c ≠ '/' := fun same => this.2.2 (by rw [eq', same]; exact List.mem_cons_self ..)
    simp [this]
  have stop : (pathOf names isFolder).endsWith '/' = isFolder := by
    rw [String.endsWith_char_eq_getLast?]
    cases isFolder with
    | true => simp [pathOf]
    | false =>
      have split := (List.dropLast_concat_getLast some).symm
      have := of_nameAllowed (allowed _ (List.getLast_mem some))
      generalize names.getLast some = last at *
      have ⟨before, eq⟩ : ∃ before, pathOf names false = before ++ last := by
        rw [pathOf, split]
        by_cases none : names.dropLast = []
        · exact ⟨"", by simp [none]⟩
        · exact ⟨"/".intercalate names.dropLast ++ "/", by simp [String.intercalate_append_of_ne_nil none]⟩
      have nonempty := mt String.toList_eq_nil_iff.mp this.1
      have other : last.toList.getLast nonempty ≠ '/' := fun same => this.2.2 (same ▸ List.getLast_mem nonempty)
      rw [eq, String.toList_append, List.getLast?_append, List.getLast?_eq_some_getLast nonempty]
      simp [other]
  rw [cleanPath, ite_eq_right Bool.false_ne_true]
  simp only [parts, start, stop, Bool.false_and, Bool.or_false, List.all_eq_true.mpr allowed, Bool.not_true, Bool.false_eq_true, ite_false]
  cases names with
  | nil => exact absurd rfl some
  | cons => simp [pathOf, pure, Except.pure]

/-! ## Files -/

/-- A file or folder that is written. -/
structure Entry where
  path : String
  content : ByteArray
  time : Nat
  /-- Where its header begins. -/
  header : Nat
  isDeflated : Bool
  /-- What stands behind its header. -/
  packed : ByteArray

namespace Entry

/-- Who may read and write it. -/
def access (entry : Entry) : Nat := if entry.path.endsWith "/" then 0o040755 <<< 16 ||| 0x10 else 0o100644 <<< 16

/-- What the list says of it, before its path. -/
def record (entry : Entry) : List (Nat × Nat) :=
  [(itemMark, 4), (20, 1), (3, 1), (20, 2), (0x0800, 2), (if entry.isDeflated then 8 else 0, 2), (entry.time, 4), ((Pdf.crc32 entry.content).toNat, 4),
    (entry.packed.size, 4), (entry.content.size, 4), (entry.path.toUTF8.size, 2), (0, 2), (0, 2), (0, 4), (entry.access, 4), (entry.header, 4)]

/-- What stands before it, before its path. -/
def start (entry : Entry) : List (Nat × Nat) :=
  [(headerMark, 4), (20, 2), (0x0800, 2), (if entry.isDeflated then 8 else 0, 2), (entry.time, 4), ((Pdf.crc32 entry.content).toNat, 4),
    (entry.packed.size, 4), (entry.content.size, 4), (entry.path.toUTF8.size, 2), (0, 2)]

/-- What the reader makes of it. -/
def item (entry : Entry) : Item :=
  { path := entry.path, isLink := false, header := entry.header, isDeflated := entry.isDeflated, packed := entry.packed.size,
    size := entry.content.size, checksum := Pdf.crc32 entry.content }

/-- What the writer sees to, and that the path is one that the reader leaves as it is. -/
structure IsSound (entry : Entry) : Prop where
  clean : cleanPath entry.path false = .ok entry.path
  name : entry.path.toUTF8.size < 256 ^ 2
  header : entry.header < tooLong
  packed : entry.packed.size < tooLong
  size : entry.content.size < tooLong
  packs : entry.packed = if entry.isDeflated then Pdf.Flate.deflateTo .empty entry.content else entry.content

theorem IsSound.readItem_record {entry : Entry} (sound : entry.IsSound) (before rest : ByteArray) {stop : Nat}
    (inside : before.size + 46 + entry.path.toUTF8.size ≤ stop) :
    readItem (before ++ (put .empty entry.record ++ entry.path.toUTF8) ++ rest) before.size stop = .ok (entry.item, 46 + entry.path.toUTF8.size) := by
  have least (value : Nat) (less : value < tooLong) : value % 256 ^ 4 = value ∧ (value == tooLong) = false := by
    have : tooLong < 256 ^ 4 := by decide
    exact ⟨Nat.mod_eq_of_lt (by omega), beq_eq_false_iff_ne.mpr (by omega)⟩
  have number := get_record before entry.path.toUTF8 rest entry.record
  have name' := ByteArray.extract_middle (before ++ put .empty entry.record) entry.path.toUTF8 rest
  rw [ByteArray.size_append, size_put, show ByteArray.empty.size + widths entry.record = 46 by simp [widths, record], ByteArray.append_assoc (a := before)] at name'
  generalize before ++ (put .empty entry.record ++ entry.path.toUTF8) ++ rest = zip at *
  have mark : get zip (before.size + 0) 4 = itemMark := number 0 (by simp [widths, record]) rfl
  have system : get zip (before.size + 5) 1 = 3 := number 2 (by simp [widths, record]) rfl
  have flags : get zip (before.size + 8) 2 = 0x0800 := number 4 (by simp [widths, record]) rfl
  have method : get zip (before.size + 10) 2 = (if entry.isDeflated then 8 else 0) % 256 ^ 2 := number 5 (by simp [widths, record]) rfl
  have checksum : get zip (before.size + 16) 4 = (Pdf.crc32 entry.content).toNat % 256 ^ 4 := number 7 (by simp [widths, record]) rfl
  have packed : get zip (before.size + 20) 4 = entry.packed.size % 256 ^ 4 := number 8 (by simp [widths, record]) rfl
  have size : get zip (before.size + 24) 4 = entry.content.size % 256 ^ 4 := number 9 (by simp [widths, record]) rfl
  have name : get zip (before.size + 28) 2 = entry.path.toUTF8.size % 256 ^ 2 := number 10 (by simp [widths, record]) rfl
  have extra : get zip (before.size + 30) 2 = 0 := number 11 (by simp [widths, record]) rfl
  have comment : get zip (before.size + 32) 2 = 0 := number 12 (by simp [widths, record]) rfl
  have access : get zip (before.size + 38) 4 = entry.access % 256 ^ 4 := number 14 (by simp [widths, record]) rfl
  have header : get zip (before.size + 42) 4 = entry.header % 256 ^ 4 := number 15 (by simp [widths, record]) rfl
  have inside' : before.size + 46 + entry.path.toUTF8.size + 0 + 0 ≤ stop := inside
  rw [(least _ sound.packed).1] at packed
  rw [(least _ sound.size).1] at size
  rw [(least _ sound.header).1] at header
  rw [Nat.mod_eq_of_lt sound.name] at name
  have none : findExtra zip 1 (before.size + 46 + entry.path.toUTF8.size) (before.size + 46 + entry.path.toUTF8.size + 0) = none := by
    unfold findExtra
    simp
  have known : ((if entry.isDeflated then 8 else 0) % 256 ^ 2 == 0 || entry.isDeflated) = true ∧
      ((if entry.isDeflated then 8 else 0) % 256 ^ 2 == 8) = entry.isDeflated := by
    cases entry.isDeflated <;> decide
  have noLink : ((entry.access % 256 ^ 4) >>> 28 == 0o12) = false := by
    unfold Entry.access
    split <;> decide
  have sum : ((Pdf.crc32 entry.content).toNat % 256 ^ 4).toUInt32 = Pdf.crc32 entry.content := by
    rw [Nat.mod_eq_of_lt (Pdf.crc32 entry.content).toNat_lt]
    exact UInt32.ofNat_toNat
  unfold readItem
  simp only [mark, system, flags, method, checksum, packed, size, name, extra, comment, access, header, name', decodeName_toUTF8, none,
    (least _ sound.packed).2, (least _ sound.size).2, (least _ sound.header).2, known, noLink, sum, BEq.rfl, decide_eq_true inside', Bool.and_self,
    Bool.false_eq_true, ite_false, ite_true, show (3 != 3 && 3 != 19) = false from rfl, sound.clean, show (0x0800 &&& 1 == 1) = false from rfl]
  rw [show before.size + 46 + entry.path.toUTF8.size + 0 + 0 - before.size = 46 + entry.path.toUTF8.size by omega]
  rfl

/-- What stands in the zip for a file. -/
def piece (entry : Entry) : ByteArray := put .empty entry.start ++ entry.path.toUTF8 ++ entry.packed

theorem IsSound.content_item {entry : Entry} (sound : entry.IsSound) (before rest : ByteArray) (place : entry.header = before.size) :
    entry.item.content (before ++ entry.piece ++ rest) = .ok entry.content := by
  have number := get_record before entry.path.toUTF8 (entry.packed ++ rest) entry.start
  have data := ByteArray.extract_middle (before ++ (put .empty entry.start ++ entry.path.toUTF8)) entry.packed rest
  have long : before.size + 30 + entry.path.toUTF8.size + 0 + entry.packed.size ≤ (before ++ entry.piece ++ rest).size := by
    simp only [piece, ByteArray.size_append, size_put, show widths entry.start = 30 by simp [widths, start]]
    omega
  rw [ByteArray.size_append, size_record, show widths entry.start = 30 by simp [widths, start], ← Nat.add_assoc] at data
  rw [show before ++ (put .empty entry.start ++ entry.path.toUTF8) ++ entry.packed ++ rest = before ++ entry.piece ++ rest by
    simp only [piece, ByteArray.append_assoc]] at data
  rw [show before ++ (put .empty entry.start ++ entry.path.toUTF8) ++ (entry.packed ++ rest) = before ++ entry.piece ++ rest by
    simp only [piece, ByteArray.append_assoc]] at number
  generalize before ++ entry.piece ++ rest = zip at *
  have mark : get zip (before.size + 0) 4 = headerMark := number 0 (by simp [widths, start]) rfl
  have name : get zip (before.size + 26) 2 = entry.path.toUTF8.size % 256 ^ 2 := number 8 (by simp [widths, start]) rfl
  have extra : get zip (before.size + 28) 2 = 0 := number 9 (by simp [widths, start]) rfl
  rw [Nat.mod_eq_of_lt sound.name] at name
  rw [Nat.add_zero] at mark
  unfold Item.content
  simp only [item, place, mark, name, extra, BEq.rfl, ite_true, ite_eq_right (Nat.not_lt.mpr long)]
  rw [Nat.add_zero, data, sound.packs]
  cases entry.isDeflated with
  | false => simp only [Bool.false_eq_true, ite_false, BEq.rfl, Bool.and_self, ite_true]; rfl
  | true =>
    obtain ⟨stop, read, _⟩ := Pdf.Flate.inflateFrom_deflateTo .empty entry.content .empty {}
      (Nat.lt_of_lt_of_le sound.size (Nat.le_trans (by decide) USize.le_size)) (Nat.le_refl _)
    rw [ByteArray.append_empty, ByteArray.size_empty] at read
    simp only [ite_true, read, BEq.rfl, Bool.and_self]
    rfl

end Entry

/-! ## Whole zips -/

private theorem put_zeros (rest : List (Nat × Nat)) : put .empty ((0, 6) :: rest) = put .empty ((0, 2) :: (0, 4) :: rest) :=
  congrArg (put · rest) (show put .empty [(0, 6)] = put .empty [(0, 2), (0, 4)] by decide)

theorem add_spec {writer next : Writer} {path : String} {content piece : ByteArray} (added : writer.add path content = .ok (next, piece))
    (clean : cleanPath path false = .ok path) (few : writer.size < tooLong) :
    ∃ entry : Entry, entry.path = path ∧ entry.content = content ∧ entry.header = writer.size ∧ entry.IsSound ∧ piece = entry.piece ∧
      next.size = writer.size + piece.size ∧ next.count = writer.count + 1 ∧
        next.list = writer.list ++ (put .empty entry.record ++ path.toUTF8) ∧ next.size + next.list.size < tooLong ∧ next.count < tooMany := by
  unfold Writer.add at added
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at added
  split at added
  · next name =>
    generalize same : Pdf.Flate.deflateTo .empty content = deflated at added
    generalize which : (if deflated.size < content.size then 8 else 0 : Nat) = method at added
    generalize chosen : (if deflated.size < content.size then deflated else content : ByteArray) = data at added
    generalize is : (if path.endsWith "/" then _ else _ : Nat) = access at added
    split at added
    · next fits =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.max_lt] at fits
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj added)
      let entry : Entry :=
        { path, content, time := writer.time, header := writer.size, isDeflated := deflated.size < content.size, packed := data }
      have method_eq : method = if entry.isDeflated then 8 else 0 := by simp only [← which, entry, decide_eq_true_eq]
      have access_eq : access = entry.access := is.symm
      refine ⟨entry, rfl, rfl, rfl, ⟨clean, name, few, ?_, ?_, ?_⟩, ?_, ?_, rfl, ?_, fits.1.2, fits.2⟩
      · exact Nat.lt_of_le_of_lt (by dsimp only [entry]; omega) fits.1.2
      · exact fits.1.1
      · simp only [entry, decide_eq_true_eq, same, chosen]
      · rw [← put_append, method_eq]
        rfl
      · simp only [ByteArray.size_append, Nat.add_assoc]
      · dsimp only
        rw [put_zeros, ← put_append, ← put_append, method_eq, access_eq]
        rfl
    · contradiction
  · contradiction

/-- What has been sent of a zip once these files have been added to it, one after another. -/
inductive Written (time : Nat) : List (String × ByteArray) → Writer → ByteArray → Prop where
  | start : Written time [] { time } .empty
  | add {files : List (String × ByteArray)} {writer next : Writer} {out piece content : ByteArray} {path : String} :
      Written time files writer out → writer.add path content = .ok (next, piece) → Written time (files ++ [(path, content)]) next (out ++ piece)

/-- What the reader finds in a zip that is being written. -/
private structure Holds (files : List (String × ByteArray)) (writer : Writer) (out : ByteArray) (found : List Item) : Prop where
  size : writer.size = out.size
  count : writer.count = found.length
  few : writer.size + writer.list.size < tooLong ∧ writer.count < tooMany
  listed (before rest : ByteArray) {most stop : Nat} {items : Array Item} : before.size + writer.list.size ≤ stop → items.size + found.length ≤ most →
    readItems (before ++ writer.list ++ rest) most before.size stop items =
      readItems (before ++ writer.list ++ rest) most (before.size + writer.list.size) stop (items ++ found.toArray)
  content (rest : ByteArray) : found.map (fun item => (item.path, item.isLink, item.content (out ++ rest))) =
    files.map fun (path, content) => (path, false, .ok content)

private theorem Written.holds {time : Nat} {files : List (String × ByteArray)} {writer : Writer} {out : ByteArray} (written : Written time files writer out)
    (clean : ∀ file ∈ files, cleanPath file.1 false = .ok file.1) : ∃ found, Holds files writer out found := by
  induction written with
  | start => exact ⟨[], rfl, rfl, show 0 + ByteArray.empty.size < tooLong ∧ 0 < tooMany by decide, fun before rest _ _ items _ _ => by simp, fun rest => rfl⟩
  | @add files writer next out piece content path written added ih =>
    obtain ⟨found, holds⟩ := ih fun file mem => clean file (List.mem_append_left _ mem)
    obtain ⟨entry, rfl, rfl, header, sound, rfl, size, count, list, few⟩ :=
      add_spec added (clean (path, content) (List.mem_append_right _ (List.mem_singleton_self _))) (by have := holds.few.1; omega)
    refine ⟨found ++ [entry.item], ?_, ?_, few, ?_, ?_⟩
    · rw [size, holds.size, ByteArray.size_append]
    · rw [count, holds.count, List.length_append, List.length_singleton]
    · intro before rest most stop items inside room
      have long : (put .empty entry.record ++ entry.path.toUTF8).size = 46 + entry.path.toUTF8.size := by
        rw [size_record, show widths entry.record = 46 by simp [widths, Entry.record]]
      rw [list, ByteArray.size_append, long] at inside
      rw [List.length_append, List.length_singleton] at room
      have before' := holds.listed before (put .empty entry.record ++ entry.path.toUTF8 ++ rest) (most := most) (stop := stop) (items := items) (by omega) (by omega)
      have next := sound.readItem_record (before ++ writer.list) rest (stop := stop) (by rw [ByteArray.size_append]; omega)
      rw [ByteArray.size_append] at next
      rw [list, ByteArray.size_append, long, show before ++ (writer.list ++ (put .empty entry.record ++ entry.path.toUTF8)) ++ rest =
        before ++ writer.list ++ (put .empty entry.record ++ entry.path.toUTF8 ++ rest) by simp only [ByteArray.append_assoc], before', readItems]
      rw [← ByteArray.append_assoc (a := before ++ writer.list), ite_eq_left (by omega)]
      dsimp only
      rw [ite_eq_right (by simp; omega), next]
      simp only [bind, Except.bind]
      rw [ite_eq_left (by omega), Nat.add_assoc, show (items ++ found.toArray).push entry.item = items ++ (found ++ [entry.item]).toArray by simp]
    · intro rest
      rw [List.map_append, List.map_append, ByteArray.append_assoc, holds.content, List.map_singleton, List.map_singleton, ← ByteArray.append_assoc,
        sound.content_item out rest (header.trans holds.size)]
      rfl

/-- The end of a zip says where its list is. -/
private theorem findList_finish {writer : Writer} {out : ByteArray} (size : writer.size = out.size) (few : writer.size + writer.list.size < tooLong) :
    findList (out ++ writer.finish) = .ok (out.size, out.size + writer.list.size) := by
  let numbers := [(endMark, 4), (0, 4), (writer.count, 2), (writer.count, 2), (writer.list.size, 4), (writer.size, 4), (0, 2)]
  have small : tooLong < 256 ^ 4 := by decide
  have number := get_record (out ++ writer.list) .empty .empty numbers
  have whole : (out ++ writer.finish).size = out.size + writer.list.size + 22 := by
    rw [Writer.finish, ByteArray.size_append, size_put, Nat.add_assoc]
    simp [widths]
  rw [ByteArray.append_empty, ByteArray.append_empty, ByteArray.append_assoc, ← put_eq, show put writer.list numbers = writer.finish from rfl,
    ByteArray.size_append] at number
  generalize out ++ writer.finish = zip at *
  have mark : get zip (out.size + writer.list.size + 0) 4 = endMark := number 0 (by simp [widths]) rfl
  have length : get zip (out.size + writer.list.size + 12) 4 = writer.list.size % 256 ^ 4 := number 4 (by simp [widths, numbers]) rfl
  have start : get zip (out.size + writer.list.size + 16) 4 = writer.size % 256 ^ 4 := number 5 (by simp [widths, numbers]) rfl
  have comment : get zip (out.size + writer.list.size + 20) 2 = 0 := number 6 (by simp [widths, numbers]) rfl
  rw [Nat.mod_eq_of_lt (by omega)] at length start
  have first : (List.range (min (zip.size - 21) 65536)).find? (fun back =>
      get zip (zip.size - 22 - back) 4 == endMark && zip.size - 22 - back + 22 + get zip (zip.size - 22 - back + 20) 2 ≤ zip.size) = some 0 := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.mpr (by omega), fun _ less => absurd less (Nat.not_lt_zero _)⟩
    rw [show zip.size - 22 - 0 = out.size + writer.list.size + 0 by omega, mark, Nat.add_zero, comment]
    simp [whole]
  unfold findList
  dsimp only
  rw [first]
  dsimp only
  rw [show zip.size - 22 - 0 = out.size + writer.list.size by omega, length, start,
    show (writer.list.size != tooLong && writer.size != tooLong) = true by simp only [Bool.and_eq_true, bne_iff_ne]; omega, ite_eq_left rfl]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by omega), size]

/-- All files of a zip come out as they went in. -/
theorem items_finish {time : Nat} {files : List (String × ByteArray)} {writer : Writer} {out : ByteArray} (written : Written time files writer out)
    (clean : ∀ file ∈ files, cleanPath file.1 false = .ok file.1) {most : Nat} (few : files.length ≤ most) :
    let zip := out ++ writer.finish
    ∃ found, items zip most = .ok found ∧
      found.toList.map (fun item => (item.path, item.isLink, item.content zip)) = files.map fun (path, content) => (path, false, .ok content) := by
  obtain ⟨found, holds⟩ := written.holds clean
  have length := congrArg List.length (holds.content .empty)
  rw [List.length_map, List.length_map] at length
  refine ⟨found.toArray, ?_, holds.content _⟩
  unfold items
  rw [findList_finish holds.size holds.few.1]
  simp only [bind, Except.bind]
  have := holds.listed out (put .empty [(endMark, 4), (0, 4), (writer.count, 2), (writer.count, 2), (writer.list.size, 4), (writer.size, 4), (0, 2)])
    (most := most) (items := #[]) (Nat.le_refl _) (by simp; omega)
  rw [ByteArray.append_assoc, ← put_eq] at this
  refine this.trans ?_
  rw [readItems, ite_eq_right (Nat.lt_irrefl _), Array.empty_append]
  rfl

end Store.Zip
