import Collab.Message

namespace Collab

/--
A binary format. `read` takes the input and a position, and returns the value there and the position
after it.
-/
class Codec (α : Type) where
  bytes : α → ByteArray
  read : ByteArray → Nat → Option (α × Nat)
  read_bytes (value : α) (before after : ByteArray) :
    read (before ++ bytes value ++ after) before.size =
      some (value, before.size + (bytes value).size)

namespace Codec

def readByte (input : ByteArray) (position : Nat) : Option (UInt8 × Nat) :=
  if h : position < input.size then some (input[position], position + 1) else none

/-! Natural numbers are written seven bits at a time, lowest first. The last byte is below 128. -/

def natBytes (value : Nat) (written : ByteArray := .empty) : ByteArray :=
  if value < 128 then written.push value.toUInt8
  else natBytes (value / 128) (written.push (value % 128 + 128).toUInt8)

def lastByte (input : ByteArray) (position : Nat) : Option Nat :=
  if h : position < input.size then
    if input[position] < 128 then some position else lastByte input (position + 1)
  else none
termination_by input.size - position

/--
Reads the bits in `[first, last)`. Halving the range keeps a hostile megabyte-long number from taking
quadratic time.
-/
def natValue (input : ByteArray) (first last : Nat) : Nat :=
  if last ≤ first then 0
  else if last = first + 1 then
    if h : first < input.size then input[first].toNat % 128 else 0
  else
    let middle := (first + last) / 2
    natValue input first middle + natValue input middle last <<< (7 * (middle - first))
termination_by last - first

def readNat (input : ByteArray) (position : Nat) : Option (Nat × Nat) :=
  (lastByte input position).map fun last => (natValue input position (last + 1), last + 1)

def digits (value : Nat) : List UInt8 :=
  if value < 128 then [value.toUInt8] else (value % 128 + 128).toUInt8 :: digits (value / 128)

def digitsValue : List UInt8 → Nat
  | [] => 0
  | digit :: rest => digit.toNat % 128 + 128 * digitsValue rest

theorem natBytes_eq (value : Nat) (written : ByteArray) :
    natBytes value written = written ++ (digits value).toByteArray := by
  fun_induction natBytes value written with
  | case1 value written small => rw [digits]; simp [small]
  | case2 value written large ih =>
    rw [ih]
    conv => rhs; rw [digits, ite_eq_right large]
    ext1
    simp

theorem digitsValue_digits (value : Nat) : digitsValue (digits value) = value := by
  fun_induction digits value with
  | case1 value small => simp [digitsValue]; omega
  | case2 value large ih => simp [digitsValue, ih]; omega

theorem digitsValue_append (low high : List UInt8) :
    digitsValue (low ++ high) = digitsValue low + 128 ^ low.length * digitsValue high := by
  induction low with
  | nil => simp [digitsValue]
  | cons digit low ih =>
    simp only [List.cons_append, digitsValue, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 128 (128 ^ low.length), Nat.add_assoc]

theorem natValue_eq (input : ByteArray) (first last : Nat) (bound : last ≤ input.size) :
    natValue input first last = digitsValue (input.extract first last).data.toList := by
  fun_induction natValue input first last with
  | case1 first last empty =>
    have : input.extract first last = .empty := by simp; omega
    simp [this, digitsValue]
  | case2 first inside => 
    rw [ByteArray.extract_add_one bound]
    simp [digitsValue]
  | case3 first outside => omega
  | case4 first last nonempty many middle ihLow ihHigh =>
    have length : (input.extract first middle).data.toList.length = middle - first := by
      rw [Array.length_toList, ByteArray.size_data, ByteArray.size_extract]
      omega
    rw [ihLow (by omega), ihHigh bound,
      ByteArray.extract_eq_extract_append_extract (i := first) (k := last) middle (by omega) (by omega),
      ByteArray.data_append, Array.toList_append, digitsValue_append, length, Nat.shiftLeft_eq,
      Nat.pow_mul, Nat.mul_comm (128 ^ _)]

theorem getElem_between (before after : ByteArray) (byte : UInt8) (rest : List UInt8)
    (h : before.size < (before ++ (byte :: rest).toByteArray ++ after).size) :
    (before ++ (byte :: rest).toByteArray ++ after)[before.size] = byte := by
  simp [ByteArray.getElem_eq_getElem_data]

theorem lastByte_digits (value : Nat) (before after : ByteArray) :
    lastByte (before ++ (digits value).toByteArray ++ after) before.size =
      some (before.size + (digits value).length - 1) := by
  fun_induction digits value generalizing before with
  | case1 value small =>
    have inside : before.size < (before ++ [value.toUInt8].toByteArray ++ after).size := by simp; omega
    have : value.toUInt8 < 128 := by simp [UInt8.lt_iff_toNat_lt]; omega
    rw [lastByte]
    simp only [inside, ↓reduceDIte, getElem_between, this, ↓reduceIte]
    simp
  | case2 value large ih =>
    have inside : before.size <
      (before ++ ((value % 128 + 128).toUInt8 :: digits (value / 128)).toByteArray ++ after).size := by
        simp; omega
    have : ¬ (value % 128 + 128).toUInt8 < 128 := by simp [UInt8.lt_iff_toNat_lt]; omega
    rw [lastByte]
    simp only [inside, ↓reduceDIte, getElem_between, this, ↓reduceIte]
    have shift : before ++ ((value % 128 + 128).toUInt8 :: digits (value / 128)).toByteArray ++ after =
        before.push (value % 128 + 128).toUInt8 ++ (digits (value / 128)).toByteArray ++ after := by
      ext1; simp
    rw [shift]
    have := ih (before.push (value % 128 + 128).toUInt8)
    rw [ByteArray.size_push] at this
    rw [this]
    simp

@[simp]
theorem drop_size (bytes : ByteArray) : bytes.data.toList.drop bytes.size = [] := by
  rw [List.drop_eq_nil_iff, Array.length_toList, ByteArray.size_data]
  exact Nat.le_refl _

instance : Codec Nat where
  bytes value := natBytes value
  read := readNat
  read_bytes value before after := by
    have length : 0 < (digits value).length := by rw [digits]; split <;> simp
    rw [readNat, natBytes_eq, ByteArray.empty_append, lastByte_digits, Option.map_some,
      Nat.sub_add_cancel (by omega), natValue_eq _ _ _ (by simp),
      ByteArray.append_assoc, ByteArray.extract_append]
    simp [digitsValue_digits]

instance : Codec UInt64 where
  bytes value := bytes value.toNat
  read input position := (read (α := Nat) input position).map fun (value, position) => (.ofNat value, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some, UInt64.ofNat_toNat]

/-! Alternatives are written as a tag byte followed by the fields. -/

def tagged (tag : UInt8) (fields : ByteArray) : ByteArray :=
  ByteArray.empty.push tag ++ fields

@[simp]
theorem size_tagged (tag : UInt8) (fields : ByteArray) : (tagged tag fields).size = fields.size + 1 := by
  simp [tagged, Nat.add_comm]

@[simp]
theorem readByte_tagged (tag : UInt8) (fields before after : ByteArray) :
    readByte (before ++ tagged tag fields ++ after) before.size = some (tag, before.size + 1) := by
  have inside : before.size < (before ++ tagged tag fields ++ after).size := by
    simp [tagged]; omega
  rw [readByte, dite_eq_left inside]
  simp [tagged, ByteArray.getElem_eq_getElem_data, ← ByteArray.size_data]

@[simp]
theorem read_tagged {α : Type} [Codec α] (tag : UInt8) (value : α) (before after : ByteArray) :
    read (before ++ tagged tag (bytes value) ++ after) (before.size + 1) =
      some (value, before.size + (tagged tag (bytes value)).size) := by
  have := read_bytes value (before.push tag) after
  have shift : before ++ tagged tag (bytes value) ++ after = before.push tag ++ bytes value ++ after := by
    ext1; simp [tagged]
  rw [shift, ← ByteArray.size_push, this]
  simp [tagged]
  omega

/-- Goes on with the alternative that a tag stands for. If a type has many of them, `simp` would look at all of them for each. -/
theorem bind_tagged {α : Type} (tag : UInt8) (fields before after : ByteArray) (next : UInt8 × Nat → Option α) :
    (readByte (before ++ tagged tag fields ++ after) before.size >>= next) = next (tag, before.size + 1) := by
  rw [readByte_tagged]; rfl

instance : Codec Bool where
  bytes value := tagged (if value then 1 else 0) .empty
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => some (false, position)
    | 1 => some (true, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance {α β : Type} [Codec α] [Codec β] : Codec (α × β) where
  bytes value := bytes value.1 ++ bytes value.2
  read input position := do
    let (first, position) ← read input position
    let (second, position) ← read input position
    return ((first, second), position)
  read_bytes value before after := by
    have first := read_bytes value.1 before (bytes value.2 ++ after)
    have second := read_bytes value.2 (before ++ bytes value.1) after
    simp only [ByteArray.append_assoc, ByteArray.size_append] at first second ⊢
    simp [first, second, Nat.add_assoc]

/-- Whether it is negative, and its distance from zero. -/
instance : Codec Int where
  bytes value := bytes (decide (value < 0), value.natAbs)
  read input position :=
    (read (α := Bool × Nat) input position).map fun ((isNegative, size), position) =>
      (if isNegative then -(size : Int) else size, position)
  read_bytes value before after := by
    have : (if decide (value < 0) = true then -(value.natAbs : Int) else value.natAbs) = value := by
      split <;> simp_all <;> omega
    simp only [read_bytes, Option.map_some, this]

instance {α : Type} [Codec α] : Codec (Option α) where
  bytes
    | none => tagged 0 .empty
    | some value => tagged 1 (bytes value)
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => some (none, position)
    | 1 => (read input position).map fun (value, position) => (some value, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec String where
  bytes text := bytes text.utf8ByteSize ++ text.toUTF8
  read input position := do
    let (size, position) ← read (α := Nat) input position
    if position + size ≤ input.size then
      (String.fromUTF8? (input.extract position (position + size))).map (·, position + size)
    else none
  read_bytes text before after := by
    have size := read_bytes text.utf8ByteSize before (text.toUTF8 ++ after)
    rw [← ByteArray.append_assoc, ByteArray.append_assoc (a := before)] at size
    have extract : (before ++ (bytes text.utf8ByteSize ++ text.toUTF8) ++ after).extract
        (before.size + (bytes text.utf8ByteSize).size)
        (before.size + (bytes text.utf8ByteSize).size + text.utf8ByteSize) = text.toUTF8 := by
      rw [← ByteArray.append_assoc, ← ByteArray.size_append, ByteArray.append_assoc (b := text.toUTF8)]
      rw [← Nat.add_zero (ByteArray.size _), Nat.add_assoc, ByteArray.extract_append_size_add]
      simp [ByteArray.extract_append, ← String.size_toByteArray]
    simp only [size, Option.bind_eq_bind, Option.bind_some, extract]
    rw [ite_eq_left (by simp; omega)]
    simp [String.fromUTF8?, text.isValidUTF8, Nat.add_assoc]

section List

variable {α : Type} [Codec α]

def writeAll (written : ByteArray) (values : List α) : ByteArray :=
  values.foldl (· ++ bytes ·) written

def readMany (input : ByteArray) : Nat → Nat → List α → Option (List α × Nat)
  | 0, position, done => some (done.reverse, position)
  | count + 1, position, done => do
    let (value, position) ← read input position
    readMany input count position (value :: done)

theorem writeAll_eq (written : ByteArray) (values : List α) :
    writeAll written values = written ++ writeAll .empty values := by
  induction values generalizing written with
  | nil => simp [writeAll]
  | cons value values ih =>
    simp only [writeAll, List.foldl_cons, ByteArray.empty_append] at ih ⊢
    rw [ih, ih (bytes value), ByteArray.append_assoc]

theorem readMany_writeAll (values : List α) (before after : ByteArray) (done : List α) :
    readMany (writeAll before values ++ after) values.length before.size done =
      some (done.reverse ++ values, (writeAll before values).size) := by
  induction values generalizing before done with
  | nil => simp [writeAll, readMany]
  | cons value values ih =>
    have next : writeAll before (value :: values) = writeAll (before ++ bytes value) values := rfl
    have first := read_bytes value before (writeAll .empty values ++ after)
    rw [← ByteArray.append_assoc, ← writeAll_eq, ← ByteArray.size_append] at first
    simp only [next, List.length_cons, readMany, first, Option.bind_eq_bind, Option.bind_some, ih]
    simp

instance : Codec (List α) where
  bytes values := writeAll (bytes values.length) values
  read input position := do
    let (count, position) ← read (α := Nat) input position
    readMany input count position []
  read_bytes values before after := by
    have count := read_bytes values.length before (writeAll .empty values ++ after)
    have rest := readMany_writeAll values (before ++ bytes values.length) after []
    rw [writeAll_eq (before ++ _)] at rest
    rw [writeAll_eq (bytes _)]
    simp only [ByteArray.append_assoc, ByteArray.size_append] at count rest ⊢
    simp [count, rest]

end List

instance : Codec Step where
  bytes
    | .retain count => tagged 0 (bytes count)
    | .insert text => tagged 1 (bytes text)
    | .delete count => tagged 2 (bytes count)
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun (count, position) => (.retain count, position)
    | 1 => (read input position).map fun (text, position) => (.insert text, position)
    | 2 => (read input position).map fun (count, position) => (.delete count, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec NodeKind where
  bytes
    | .file => tagged 0 .empty
    | .folder => tagged 1 .empty
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => some (.file, position)
    | 1 => some (.folder, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Node where
  bytes node := bytes (node.parent, node.name, node.kind)
  read input position :=
    (read input position).map fun ((parent, name, kind), position) => ({ parent, name, kind }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec TreeChange where
  bytes
    | .create id node => tagged 0 (bytes (id, node))
    | .rename id name => tagged 1 (bytes (id, name))
    | .move id parent => tagged 2 (bytes (id, parent))
    | .delete id => tagged 3 (bytes id)
    -- In the log of a project, 4 is what an entry with a date begins with.
    | .replace id other => tagged 5 (bytes (id, other))
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun ((id, node), position) => (.create id node, position)
    | 1 => (read input position).map fun ((id, name), position) => (.rename id name, position)
    | 2 => (read input position).map fun ((id, parent), position) => (.move id parent, position)
    | 3 => (read input position).map fun (id, position) => (.delete id, position)
    | 5 => (read input position).map fun ((id, other), position) => (.replace id other, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Version where
  bytes version := bytes (version.revision, version.authors, version.time)
  read input position :=
    (read input position).map fun ((revision, authors, time), position) =>
      ({ revision, authors, time }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Label where
  bytes label := bytes (label.name, label.kind, label.title, label.line)
  read input position :=
    (read input position).map fun ((name, kind, title, line), position) =>
      ({ name, kind, title, line }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Publication where
  bytes entry := bytes (entry.key, entry.author, entry.title, entry.year)
  read input position :=
    (read input position).map fun ((key, author, title, year), position) =>
      ({ key, author, title, year }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Meaning where
  bytes meaning := bytes (meaning.name, meaning.parameters, meaning.default, meaning.body)
  read input position :=
    (read input position).map fun ((name, parameters, default, body), position) =>
      ({ name, parameters, default, body }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec WordCount where
  bytes count := bytes (count.text, count.abstract, count.headings, count.captions, count.footnotes, count.tables)
  read input position :=
    (read input position).map fun ((text, abstract, headings, captions, footnotes, tables), position) =>
      ({ text, abstract, headings, captions, footnotes, tables }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec FileIndex where
  bytes index := bytes (index.labels, index.publications, index.commands, index.uses, index.meanings, index.words, index.program,
    index.language, index.mainLanguage, index.reads)
  read input position := (read input position).map
    fun ((labels, publications, commands, uses, meanings, words, program, language, mainLanguage, reads), position) =>
      ({ labels, publications, commands, uses, meanings, words, program, language, mainLanguage, reads }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Product where
  bytes
    | .bibliography => tagged 0 .empty
    | .index => tagged 1 .empty
    | .glossary => tagged 2 .empty
    | .nomenclature => tagged 3 .empty
    | .labels => tagged 4 .empty
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => some (.bibliography, position)
    | 1 => some (.index, position)
    | 2 => some (.glossary, position)
    | 3 => some (.nomenclature, position)
    | 4 => some (.labels, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Progress where
  bytes progress := bytes (progress.pass, progress.pages, progress.whole, progress.making)
  read input position :=
    (read input position).map fun ((pass, pages, whole, making), position) =>
      ({ pass, pages, whole, making }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Span where
  bytes span := bytes (span.start, span.stop)
  read input position :=
    (read input position).map fun ((start, stop), position) => ({ start, stop }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Mark where
  bytes mark := bytes (mark.span, mark.isGone)
  read input position :=
    (read input position).map fun ((span, isGone), position) => ({ span, isGone }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec SuggestionId where
  bytes id := bytes (id.author, id.name)
  read input position :=
    (read input position).map fun ((author, name), position) => ({ author, name }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Suggestion where
  bytes suggestion := bytes (suggestion.id, suggestion.time)
  read input position :=
    (read input position).map fun ((id, time), position) => ({ id, time }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Part where
  bytes
    | .here count added => tagged 0 (bytes (count, added))
    | .struck words suggestion added => tagged 1 (bytes (words, suggestion, added))
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun ((count, added), next) => (.here count added, next)
    | 1 => (read input position).map fun ((words, suggestion, added), next) => (.struck words suggestion added, next)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Manner where
  bytes
    | .edit brings => tagged 0 (bytes brings)
    | .suggest name areApart brings => tagged 1 (bytes (name, areApart, brings))
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun (brings, next) => (.edit brings, next)
    | 1 => (read input position).map fun ((name, areApart, brings), next) => (.suggest name areApart brings, next)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Submission where
  bytes edit := bytes (edit.op, edit.manner)
  read input position :=
    (read input position).map fun ((op, manner), position) => ({ op, manner }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Effect where
  bytes
    | .made manner => tagged 0 (bytes manner)
    | .merged => tagged 1 .empty
    | .accepted which => tagged 2 (bytes which)
    | .rejected which => tagged 3 (bytes which)
    | .reopened review => tagged 4 (bytes review)
    | .restored review => tagged 5 (bytes review)
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun (manner, next) => (.made manner, next)
    | 1 => some (.merged, position)
    | 2 => (read input position).map fun (which, next) => (.accepted which, next)
    | 3 => (read input position).map fun (which, next) => (.rejected which, next)
    | 4 => (read input position).map fun (review, next) => (.reopened review, next)
    | 5 => (read input position).map fun (review, next) => (.restored review, next)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec Stamp where
  bytes stamp := bytes (stamp.author, stamp.time, stamp.effect)
  read input position :=
    (read input position).map fun ((author, time, effect), position) => ({ author, time, effect }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Remark where
  bytes remark := bytes (remark.id, remark.author, remark.time, remark.text, remark.revised)
  read input position :=
    (read input position).map fun ((id, author, time, text, revised), position) =>
      ({ id, author, time, text, revised }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Comment where
  bytes comment := bytes (comment.doc, comment.words, comment.remarks, comment.done)
  read input position :=
    (read input position).map fun ((doc, words, remarks, done), position) => ({ doc, words, remarks, done }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Deed where
  bytes
    | .start doc revision span text => tagged 0 (bytes (doc, revision, span, text))
    | .answer text => tagged 1 (bytes text)
    | .revise remark text => tagged 2 (bytes (remark, text))
    | .withdraw remark => tagged 3 (bytes remark)
    | .settle isDone => tagged 4 (bytes isDone)
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun ((doc, revision, span, text), next) => (.start doc revision span text, next)
    | 1 => (read input position).map fun (text, next) => (.answer text, next)
    | 2 => (read input position).map fun ((remark, text), next) => (.revise remark text, next)
    | 3 => (read input position).map fun (remark, next) => (.withdraw remark, next)
    | 4 => (read input position).map fun (isDone, next) => (.settle isDone, next)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec ClientMessage where
  bytes
    | .join project => tagged 0 (bytes project)
    | .openDoc doc => tagged 1 (bytes doc)
    | .submit doc base edit => tagged 2 (bytes (doc, base, edit))
    | .place doc caret => tagged 3 (bytes (doc, caret))
    | .compile root utcOffset => tagged 4 (bytes (root, utcOffset))
    | .changeTree change => tagged 5 (bytes change)
    | .readHistory doc => tagged 6 (bytes doc)
    | .readRevision doc revision => tagged 7 (bytes (doc, revision))
    | .restore doc revision => tagged 8 (bytes (doc, revision))
    | .resume session doc revision fingerprint sent => tagged 9 (bytes (session, doc, revision, fingerprint, sent))
    | .setRoot doc => tagged 10 (bytes doc)
    | .ping => tagged 11 .empty
    | .readIndex known => tagged 12 (bytes known)
    | .stop => tagged 13 .empty
    | .readChanges doc since => tagged 14 (bytes (doc, since))
    | .follow root utcOffset => tagged 15 (bytes (root, utcOffset))
    | .checkWords language words => tagged 16 (bytes (language, words))
    | .suggestWords language word => tagged 17 (bytes (language, word))
    | .learnWord word isLearned => tagged 18 (bytes (word, isLearned))
    | .comment id comment deed => tagged 19 (bytes (id, comment, deed))
    | .accept doc which => tagged 20 (bytes (doc, which))
    | .reject doc which => tagged 21 (bytes (doc, which))
    | .reopen doc revision => tagged 22 (bytes (doc, revision))
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun (project, next) => (.join project, next)
    | 1 => (read input position).map fun (doc, next) => (.openDoc doc, next)
    | 2 => (read input position).map fun ((doc, base, edit), next) => (.submit doc base edit, next)
    | 3 => (read input position).map fun ((doc, caret), next) => (.place doc caret, next)
    | 4 => (read input position).map fun ((root, utcOffset), next) => (.compile root utcOffset, next)
    | 5 => (read input position).map fun (change, next) => (.changeTree change, next)
    | 6 => (read input position).map fun (doc, next) => (.readHistory doc, next)
    | 7 => (read input position).map fun ((doc, revision), next) => (.readRevision doc revision, next)
    | 8 => (read input position).map fun ((doc, revision), next) => (.restore doc revision, next)
    | 9 => (read input position).map fun ((session, doc, revision, fingerprint, sent), next) =>
      (.resume session doc revision fingerprint sent, next)
    | 10 => (read input position).map fun (doc, next) => (.setRoot doc, next)
    | 11 => some (.ping, position)
    | 12 => (read input position).map fun (known, next) => (.readIndex known, next)
    | 13 => some (.stop, position)
    | 14 => (read input position).map fun ((doc, since), next) => (.readChanges doc since, next)
    | 15 => (read input position).map fun ((root, utcOffset), next) => (.follow root utcOffset, next)
    | 16 => (read input position).map fun ((language, words), next) => (.checkWords language words, next)
    | 17 => (read input position).map fun ((language, word), next) => (.suggestWords language word, next)
    | 18 => (read input position).map fun ((word, isLearned), next) => (.learnWord word isLearned, next)
    | 19 => (read input position).map fun ((id, comment, deed), next) => (.comment id comment deed, next)
    | 20 => (read input position).map fun ((doc, which), next) => (.accept doc which, next)
    | 21 => (read input position).map fun ((doc, which), next) => (.reject doc which, next)
    | 22 => (read input position).map fun ((doc, revision), next) => (.reopen doc revision, next)
    | _ => none
  read_bytes value before after := by cases value <;> refine (bind_tagged ..).trans ?_ <;> simp

instance : Codec Role where
  bytes
    | .viewer => tagged 0 .empty
    | .editor => tagged 1 .empty
    | .owner => tagged 2 .empty
    | .commenter => tagged 3 .empty
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => some (.viewer, position)
    | 1 => some (.editor, position)
    | 2 => some (.owner, position)
    | 3 => some (.commenter, position)
    | _ => none
  read_bytes value before after := by cases value <;> simp

instance : Codec ServerMessage where
  bytes
    | .joined user docs => tagged 0 (bytes (user, docs))
    | .snapshot doc revision text review => tagged 1 (bytes (doc, revision, text, review))
    | .accepted doc revision author time => tagged 2 (bytes (doc, revision, author, time))
    | .remote doc revision op stamp => tagged 3 (bytes (doc, revision, op, stamp))
    | .cursor doc user position => tagged 4 (bytes (doc, user, position))
    | .compiled succeeded log pdfPath => tagged 5 (bytes (succeeded, log, pdfPath))
    | .failed reason => tagged 6 (bytes reason)
    | .tree nodes => tagged 7 (bytes nodes)
    | .treeChanged author change => tagged 8 (bytes (author, change))
    | .history doc versions => tagged 9 (bytes (doc, versions))
    | .revisionText doc revision text => tagged 10 (bytes (doc, revision, text))
    | .session session => tagged 11 (bytes session)
    | .root doc => tagged 12 (bytes doc)
    | .installing package => tagged 13 (bytes package)
    | .pong => tagged 14 .empty
    | .outdated => tagged 15 .empty
    | .commands address => tagged 16 (bytes address)
    | .index files => tagged 17 (bytes files)
    | .progress progress => tagged 18 (bytes progress)
    | .heard => tagged 19 .empty
    | .changes doc since op => tagged 20 (bytes (doc, since, op))
    | .pages pdfPath isDraft => tagged 21 (bytes (pdfPath, isDraft))
    | .compiling => tagged 22 .empty
    | .renamed name => tagged 23 (bytes name)
    | .misspelled language words wrong => tagged 24 (bytes (language, words, wrong))
    | .suggestions language word suggestions => tagged 25 (bytes (language, word, suggestions))
    | .learnedWords words => tagged 26 (bytes words)
    | .page pdfPath number pagePath sourcePath => tagged 27 (bytes (pdfPath, number, pagePath, sourcePath))
    | .comments areAll comments => tagged 28 (bytes (areAll, comments))
    | .marks doc revision marks => tagged 29 (bytes (doc, revision, marks))
    | .settled id refusal => tagged 30 (bytes (id, refusal))
    | .role role => tagged 31 (bytes role)
    | .refused doc reason => tagged 32 (bytes (doc, reason))
    | .postponed doc => tagged 33 (bytes doc)
    | .people people => tagged 34 (bytes people)
    | .membersChanged => tagged 35 .empty
    | .colours colours => tagged 36 (bytes colours)
    | .differs doc => tagged 48 (bytes doc)
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun ((user, docs), next) => (.joined user docs, next)
    | 1 => (read input position).map fun ((doc, revision, text, review), next) =>
      (.snapshot doc revision text review, next)
    | 2 => (read input position).map fun ((doc, revision, author, time), next) => (.accepted doc revision author time, next)
    | 3 => (read input position).map fun ((doc, revision, op, stamp), next) => (.remote doc revision op stamp, next)
    | 4 => (read input position).map fun ((doc, user, position), next) =>
      (.cursor doc user position, next)
    | 5 => (read input position).map fun ((succeeded, log, pdfPath), next) =>
      (.compiled succeeded log pdfPath, next)
    | 6 => (read input position).map fun (reason, next) => (.failed reason, next)
    | 7 => (read input position).map fun (nodes, next) => (.tree nodes, next)
    | 8 => (read input position).map fun ((author, change), next) => (.treeChanged author change, next)
    | 9 => (read input position).map fun ((doc, versions), next) => (.history doc versions, next)
    | 10 => (read input position).map fun ((doc, revision, text), next) =>
      (.revisionText doc revision text, next)
    | 11 => (read input position).map fun (session, next) => (.session session, next)
    | 12 => (read input position).map fun (doc, next) => (.root doc, next)
    | 13 => (read input position).map fun (package, next) => (.installing package, next)
    | 14 => some (.pong, position)
    | 15 => some (.outdated, position)
    | 16 => (read input position).map fun (address, next) => (.commands address, next)
    | 17 => (read input position).map fun (files, next) => (.index files, next)
    | 18 => (read input position).map fun (progress, next) => (.progress progress, next)
    | 19 => some (.heard, position)
    | 20 => (read input position).map fun ((doc, since, op), next) => (.changes doc since op, next)
    | 21 => (read input position).map fun ((pdfPath, isDraft), next) => (.pages pdfPath isDraft, next)
    | 22 => some (.compiling, position)
    | 23 => (read input position).map fun (name, next) => (.renamed name, next)
    | 24 => (read input position).map fun ((language, words, wrong), next) => (.misspelled language words wrong, next)
    | 25 => (read input position).map fun ((language, word, suggestions), next) =>
      (.suggestions language word suggestions, next)
    | 26 => (read input position).map fun (words, next) => (.learnedWords words, next)
    | 27 => (read input position).map fun ((pdfPath, number, pagePath, sourcePath), next) =>
      (.page pdfPath number pagePath sourcePath, next)
    | 28 => (read input position).map fun ((areAll, comments), next) => (.comments areAll comments, next)
    | 29 => (read input position).map fun ((doc, revision, marks), next) => (.marks doc revision marks, next)
    | 30 => (read input position).map fun ((id, refusal), next) => (.settled id refusal, next)
    | 31 => (read input position).map fun (role, next) => (.role role, next)
    | 32 => (read input position).map fun ((doc, reason), next) => (.refused doc reason, next)
    | 33 => (read input position).map fun (doc, next) => (.postponed doc, next)
    | 34 => (read input position).map fun (people, next) => (.people people, next)
    | 35 => some (.membersChanged, position)
    | 36 => (read input position).map fun (colours, next) => (.colours colours, next)
    | 48 => (read input position).map fun (doc, next) => (.differs doc, next)
    | _ => none
  read_bytes value before after := by cases value <;> refine (bind_tagged ..).trans ?_ <;> simp

end Codec

/-- One WebSocket frame. -/
def encode {α : Type} [Codec α] (value : α) : ByteArray :=
  Codec.bytes value

/-- Fails on malformed input and on bytes left over. -/
def decode {α : Type} [Codec α] (input : ByteArray) : Option α :=
  match Codec.read input 0 with
  | some (value, position) => if position = input.size then some value else none
  | none => none

theorem decode_encode {α : Type} [Codec α] (value : α) : decode (encode value) = some value := by
  have := Codec.read_bytes value .empty .empty
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] at this
  simp [decode, encode, this]

end Collab
