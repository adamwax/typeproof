import Web.TreeLemmas
import Collab.Op

namespace Web

def countNewlines (text : String.Slice) : Nat :=
  text.foldl (fun count c => if c == '\n' then count + 1 else count) 0

theorem countNewlines_eq (text : String.Slice) :
    countNewlines text = text.copy.toList.count '\n' := by
  have accumulate (chars : List Char) (start : Nat) :
      chars.foldl (fun count c => if c == '\n' then count + 1 else count) start =
        start + chars.count '\n' := by
    induction chars generalizing start with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.foldl_cons, ih, List.count_cons]
      split <;> omega
  rw [countNewlines, String.Slice.foldl_eq_foldl_toList, accumulate, Nat.zero_add]

structure TextSize where
  chars : Nat
  newlines : Nat
deriving BEq, Repr, Inhabited

/-- A short run of text that knows how many newlines it holds. -/
structure Chunk where
  text : String
  newlines : Nat
  counted : newlines = text.toList.count '\n'

namespace Chunk

def ofString (text : String) : Chunk where
  text := text
  newlines := countNewlines text.toSlice
  counted := by simp [countNewlines_eq]

@[inline] def length (chunk : Chunk) : Nat := chunk.text.length

end Chunk

instance : Measure Chunk TextSize where
  zero := { chars := 0, newlines := 0 }
  add a b := { chars := a.chars + b.chars, newlines := a.newlines + b.newlines }
  measure chunk := { chars := chunk.length, newlines := chunk.newlines }

instance : LawfulMeasure Chunk inferInstance where
  zero_add a := by simp [Measure.add, Measure.zero]
  add_zero a := by simp [Measure.add, Measure.zero]
  add_assoc a b c := by simp [Measure.add, Nat.add_assoc]

/--
The text of a document. Edits, and conversions between character positions and lines, take time
logarithmic in the length of the document.
-/
structure Buffer where
  chunks : Tree Chunk TextSize
  sound : chunks.Sound

namespace Buffer

/-- Neighbouring chunks are merged while they fit in this many characters. -/
def chunkLimit : Nat := 1024

/-- The size of the chunks that new text is cut into. -/
def chunkTarget : Nat := 512

def empty : Buffer := { chunks := .empty, sound := trivial }

instance : Inhabited Buffer where
  default := empty

def pieces (text : String) : Array Chunk :=
  cut text.toSlice #[]
where
  cut (rest : String.Slice) (out : Array Chunk) : Array Chunk :=
    if _more : rest.isEmpty then
      out
    else
      cut (rest.drop chunkTarget) (out.push (.ofString (rest.take chunkTarget).copy))
  termination_by rest.copy.toList.length
  decreasing_by
    have : rest.copy.toList ≠ [] := by
      simpa [String.toList_eq_nil_iff, String.Slice.copy_eq_empty_iff] using _more
    have := List.length_pos_iff.2 this
    rw [String.Slice.toList_copy_drop, List.length_drop]
    simp only [chunkTarget]
    omega

def ofString (text : String) : Buffer where
  chunks := .ofArray (pieces text)
  sound := Tree.sound_ofArray _

def toString (buffer : Buffer) : String :=
  buffer.chunks.foldl (fun out chunk => out ++ chunk.text) ""

instance : ToString Buffer where
  toString := toString

@[inline] def length (buffer : Buffer) : Nat := buffer.chunks.total.chars

@[inline] def lineCount (buffer : Buffer) : Nat := buffer.chunks.total.newlines + 1

/-- Splits a buffer after `count` characters. -/
def split (buffer : Buffer) (count : Nat) : Buffer × Buffer :=
  match result : buffer.chunks.split (fun size => size.chars > count) (Measure.zero Chunk) with
  | (first, chunk, rest) =>
    have sound := Tree.sound_split buffer.sound (fun size => size.chars > count) (Measure.zero Chunk)
    have soundFirst : first.Sound := by simpa [result] using sound.1
    have soundRest : rest.Sound := by simpa [result] using sound.2
    match chunk with
    | none => ({ chunks := first, sound := soundFirst }, { chunks := rest, sound := soundRest })
    | some chunk =>
      let offset := count - first.total.chars
      if offset = 0 then
        ({ chunks := first, sound := soundFirst },
          { chunks := (Tree.leaf chunk).append rest, sound := Tree.sound_append trivial soundRest })
      else
        ({ chunks := first.append (.leaf (.ofString (chunk.text.take offset).copy))
           sound := Tree.sound_append soundFirst trivial },
          { chunks := (Tree.leaf (.ofString (chunk.text.drop offset).copy)).append rest
            sound := Tree.sound_append trivial soundRest })

/-- Concatenates two buffers, merging the chunks that meet when both are small. -/
def append (left right : Buffer) : Buffer :=
  match front : left.chunks.popLast, back : right.chunks.popFirst with
  | (first, some a), (some b, rest) =>
    if a.length + b.length ≤ chunkLimit then
      { chunks := first.append ((Tree.leaf (.ofString (a.text ++ b.text))).append rest)
        sound := by
          have soundFirst : first.Sound := by simpa [front] using Tree.sound_popLast left.sound
          have soundRest : rest.Sound := by simpa [back] using Tree.sound_popFirst right.sound
          exact Tree.sound_append soundFirst (Tree.sound_append trivial soundRest) }
    else
      { chunks := left.chunks.append right.chunks
        sound := Tree.sound_append left.sound right.sound }
  | _, _ =>
    { chunks := left.chunks.append right.chunks
      sound := Tree.sound_append left.sound right.sound }

instance : Append Buffer where
  append := append

/-- Replaces the characters from `start` to `stop` with `text`. -/
def replace (buffer : Buffer) (start stop : Nat) (text : String) : Buffer :=
  (buffer.split start).1 ++ ofString text ++ (buffer.split stop).2

/-- The characters from `start` to `stop`. -/
def slice (buffer : Buffer) (start stop : Nat) : String :=
  collect buffer.chunks start stop ""
where
  collect : Tree Chunk TextSize → Nat → Nat → String → String
    | .empty, _, _, out => out
    | .leaf chunk, start, stop, out =>
      if start = 0 ∧ chunk.length ≤ stop then
        out ++ chunk.text
      else
        out ++ ((chunk.text.drop start).take (stop - start)).copy
    | .node _ _ left right, start, stop, out =>
      let middle := left.total.chars
      let out := if start < middle then collect left start stop out else out
      if middle < stop then collect right (start - middle) (stop - middle) out else out

/-- The character at `position`, unless that is the end. -/
def char? (buffer : Buffer) (position : Nat) : Option Char :=
  match buffer.chunks.find? (fun size => size.chars > position) (Measure.zero Chunk) with
  | some (before, chunk) => (chunk.text.startPos.nextn (position - before.chars)).get?
  | none => none

/-- How many newlines there are before `position`, which is also the number of its line. -/
def lineAt (buffer : Buffer) (position : Nat) : Nat :=
  count buffer.chunks position
where
  count : Tree Chunk TextSize → Nat → Nat
    | .empty, _ => 0
    | .leaf chunk, position =>
      if chunk.length ≤ position then
        chunk.newlines
      else
        countNewlines (chunk.text.take position)
    | .node _ _ left right, position =>
      let size := left.total
      if position ≤ size.chars then
        count left position
      else
        size.newlines + count right (position - size.chars)

/-- The number of characters up to and including newline number `nth`, counting from one. -/
def pastNewline (text : String) (pos : text.Pos) (nth passed : Nat) : Nat :=
  if atEnd : pos = text.endPos then
    passed
  else if pos.get atEnd == '\n' then
    if nth ≤ 1 then passed + 1 else pastNewline text (pos.next atEnd) (nth - 1) (passed + 1)
  else
    pastNewline text (pos.next atEnd) nth (passed + 1)
termination_by pos

/-- The position of the first character of line `line`, or the end of the text after the last line. -/
def lineStart (buffer : Buffer) (line : Nat) : Nat :=
  if line = 0 then 0 else find buffer.chunks line
where
  find : Tree Chunk TextSize → Nat → Nat
    | .empty, _ => 0
    | .leaf chunk, line =>
      if line ≤ chunk.newlines then pastNewline chunk.text chunk.text.startPos line 0 else chunk.length
    | .node _ _ left right, line =>
      let size := left.total
      if line ≤ size.newlines then find left line else size.chars + find right (line - size.newlines)

/-- The position just after the last character of line `line`, before its newline. -/
def lineEnd (buffer : Buffer) (line : Nat) : Nat :=
  if line < buffer.chunks.total.newlines then buffer.lineStart (line + 1) - 1 else buffer.length

/-- The text of line `line` without its newline. -/
def line (buffer : Buffer) (line : Nat) : String :=
  buffer.slice (buffer.lineStart line) (buffer.lineEnd line)

/-- The text of `count` lines, starting with line `first`. -/
def lines (buffer : Buffer) (first count : Nat) : Array String :=
  if count = 0 then #[] else
    let text := buffer.slice (buffer.lineStart first) (buffer.lineEnd (first + count - 1))
    cut text 0 0 #[]
where
  cut (text : String) (start index : Nat) (out : Array String) : Array String :=
    if inside : index < text.utf8ByteSize then
      if text.getUTF8Byte ⟨index⟩ inside == 0x0A then
        cut text (index + 1) (index + 1) (out.push (String.Pos.Raw.extract text ⟨start⟩ ⟨index⟩))
      else
        cut text start (index + 1) out
    else
      out.push (String.Pos.Raw.extract text ⟨start⟩ ⟨index⟩)
  termination_by text.utf8ByteSize - index

/-- Applies an operation, which must fit within the text. -/
def apply (buffer : Buffer) (op : Collab.Op) : Option Buffer :=
  go empty buffer op
where
  go (done rest : Buffer) : Collab.Op → Option Buffer
    | [] => some (done ++ rest)
    | .retain count :: op =>
      if count ≤ rest.length then
        let (kept, rest) := rest.split count
        go (done ++ kept) rest op
      else
        none
    | .insert text :: op => go (done ++ ofString text) rest op
    | .delete count :: op =>
      if count ≤ rest.length then go done (rest.split count).2 op else none

end Buffer

end Web
