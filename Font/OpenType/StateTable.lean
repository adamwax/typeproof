import Font.OpenType.Buffer

/-!
# State tables

Fonts can also be shaped by tables that Apple made for its own computers: `morx`, which replaces glyphs, and `kerx`, which moves
them. `mort` and `kern` came before these. Much of their work is done by machines that go through a text glyph by glyph. What a
machine does at a glyph depends on the class that it puts the glyph in, and on the state that the glyphs before have left it in.
-/

namespace Font.OpenType

open Pdf (word16 word32)
open Pdf.Syntax (byteAt)

/-- What takes the place of a glyph that one of these tables has removed. -/
def goneGlyph : GlyphId := 0xFFFF

/-- Finds what a sorted list has for a glyph. Its records are for one glyph each, or for a range, of which they have the last glyph
and then the first one. -/
private def record? (data : ByteArray) (list : Nat) (areRanges : Bool) (glyph : Nat) : Option Nat :=
  let record (i : Nat) : Nat := list + 12 + word16 data (list + 2) * i
  (search? (word16 data (list + 4)) fun i =>
    let last := word16 data (record i)
    locate glyph (if areRanges then word16 data (record i + 2) else last) last).map record

/-- The position of the value that a list has for a glyph. A value takes `size` bytes. -/
def valueAt? (data : ByteArray) (list size glyphCount : Nat) (glyph : GlyphId) : Option Nat :=
  let id := glyph.toNat
  -- A list may have this one last, to mark its end.
  if glyph == goneGlyph then none
  else match word16 data list with
  | 0 => if id < glyphCount then some (list + 2 + size * id) else none
  | 2 => (record? data list true id).map (· + 4)
  | 4 => (record? data list true id).map fun record => list + word16 data (record + 4) + size * (id - word16 data (record + 2))
  | 6 => (record? data list false id).map (· + 2)
  | 8 =>
    let first := word16 data (list + 2)
    if first ≤ id && id < first + word16 data (list + 4) then some (list + 6 + size * (id - first)) else none
  | _ => none

/-- The older tables have a simpler kind of list. This finds a value in it in the same way. -/
def oldValueAt? (data : ByteArray) (list size : Nat) (glyph : GlyphId) : Option Nat :=
  let first := word16 data list
  let id := glyph.toNat
  if first ≤ id && id < first + word16 data (list + 2) then some (list + 4 + size * (id - first)) else none

/-- One of the machines. -/
structure StateTable where
  /-- The table that it's in. Nothing that it does may depend on what is behind the end of it. -/
  data : ByteArray
  /-- Where it starts. All of its parts are found from there. -/
  position : Nat
  /-- Whether it's from `morx` or `kerx`, where numbers have more bytes. -/
  isWide : Bool
  glyphCount : Nat
  /-- How many bytes there are for what it does in some state at some class of glyphs. -/
  entrySize : Nat
  classCount : Nat
  /-- Where the classes of the glyphs are, what it does in each state, and the entries that this refers to. -/
  classes : Nat
  states : Nat
  entries : Nat
deriving Inhabited

namespace StateTable

private def number (data : ByteArray) (isWide : Bool) (position i : Nat) : Nat :=
  if isWide then word32 data (position + 4 * i) else word16 data (position + 2 * i)

def ofTable (data : ByteArray) (isWide : Bool) (position glyphCount entrySize : Nat) : StateTable :=
  let number := number data isWide position
  { data, position, isWide, glyphCount, entrySize, classCount := number 0
    classes := position + number 1, states := position + number 2, entries := position + number 3 }

variable (table : StateTable)

/-- The position of one of the parts that only some machines have. They are counted from 0. -/
def part (i : Nat) : Nat := table.position + number table.data table.isWide table.position (4 + i)

private def listedClass? (glyph : GlyphId) : Option Nat :=
  let { data, isWide, glyphCount, classes, .. } := table
  if isWide then (valueAt? data classes 2 glyphCount glyph).map (word16 data)
  else (oldValueAt? data classes 1 glyph).map fun position => (byteAt data position).toNat

/-- Class 0 is for the end of the text. Glyphs without a class are in class 1. -/
private def classOf (glyph : GlyphId) : Nat :=
  if glyph == goneGlyph then 2 else (table.listedClass? glyph).getD 1

/-- The position of the entry for a class of glyphs in a state. States are told apart by their own positions. -/
private def entry (state kind : Nat) : Nat :=
  let { data, entrySize, classCount, entries, .. } := table
  let kind := if kind < classCount then kind else 1
  entries + entrySize * if table.isWide then word16 data (state + 2 * kind) else (byteAt data (state + kind)).toNat

/-- The state that an entry leads to. -/
private def next (entry : Nat) : Nat :=
  let state := word16 table.data entry
  if table.isWide then table.states + 2 * table.classCount * state else table.position + state

def flags (entry : Nat) : Nat := word16 table.data (entry + 2)

@[inline] def has (entry flag : Nat) : Bool := table.flags entry &&& flag != 0

/-- The `i`th of the numbers that the entries of some machines go on with. -/
def argument (entry i : Nat) : Nat := word16 table.data (entry + 4 + 2 * i)

/-- What an entry can ask for in all machines: to remember the glyph, and to stay at it. -/
def remembers : Nat := 0x8000
def stays : Nat := 0x4000

/-- Whether the machine has something to do with a text of these glyphs. Otherwise HarfBuzz doesn't let it see the text. `acts` says at
which entries the machine changes something. -/
def concerns (acts : Nat → Bool) (glyphs : Array GlyphId) : Bool :=
  let isStart (kind : Nat) : Bool :=
    let entry := table.entry table.states kind
    table.next entry != table.states || table.has entry remembers || acts entry
  glyphs.any fun glyph => if glyph == goneGlyph then isStart 2 else (table.listedClass? glyph).any isStart

/-- Sends the machine through a text. `act` does what an entry asks for, and keeps what the machine remembers in a `σ`. A machine
that `keepsPlaces` neither adds nor removes glyphs. -/
@[specialize] def run {σ : Type} (keepsPlaces : Bool) (start : σ) (act : (entry : Nat) → StateT σ (StateM Buffer) Unit) (buffer : Buffer) :
    Buffer :=
  let buffer := go (buffer.glyphs.size + 2 * buffer.budget) table.states start { buffer with done := 0, next := 0 }
  if keepsPlaces then { buffer with next := 0 } else buffer.restart
where
  @[specialize] go : (steps state : Nat) → σ → Buffer → Buffer
    | 0, _, _, buffer => buffer
    | steps + 1, state, memory, buffer =>
      let entry := table.entry state (if buffer.next < buffer.glyphs.size then table.classOf buffer.current.id else 0)
      let ((_, memory), buffer) := (act entry).run memory |>.run buffer
      if buffer.next ≥ buffer.glyphs.size then buffer
      else
        let buffer :=
          if table.has entry stays && buffer.budget != 0 then { buffer with budget := buffer.budget - 1 }
          else if keepsPlaces then buffer.skip
          else buffer.advance
        go steps (table.next entry) memory buffer

end StateTable

end Font.OpenType
