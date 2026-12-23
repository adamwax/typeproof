import Web.Text
import Web.Unicode

/-!
Where the characters of a line go on a grid of equal cells. Offsets count characters from the start
of the line, and byte offsets count the bytes of its UTF-8 form.
-/

namespace Web

/-- A cluster that is not simply one character in one cell. -/
structure Special where
  start : Nat
  length : Nat
  startByte : Nat
  stopByte : Nat
  cells : Nat
deriving BEq, Repr, Inhabited

/-- One row of a line that may have been wrapped. -/
structure Row where
  start : Nat
  stop : Nat
  startByte : Nat
  stopByte : Nat
  /-- Empty cells before the first character. -/
  indent : Nat
  specials : Array Special
deriving BEq, Repr, Inhabited

namespace Layout

def tabWidth : Nat := 4

/-- Whether every character is printable ASCII, so that offsets, bytes, and cells all agree. -/
def isPlain (text : String) : Bool :=
  Text.scan text (fun byte => byte < 0x20 || 0x7F ≤ byte) 0 == text.utf8ByteSize

def indentation (text : String) : Nat :=
  go 0 0
where
  go (index cells : Nat) : Nat :=
    if inside : index < text.utf8ByteSize then
      let byte := text.getUTF8Byte ⟨index⟩ inside
      if byte == 0x20 then go (index + 1) (cells + 1)
      else if byte == 0x09 then go (index + 1) (cells + tabWidth - cells % tabWidth)
      else cells
    else
      cells
  termination_by text.utf8ByteSize - index

/-- The last index in `[low, index)` that holds a space. -/
def spaceBefore (text : String) (low : Nat) : Nat → Option Nat
  | 0 => none
  | index + 1 =>
    if index < low then none
    else if Text.byteAt text index == 0x20 then some index
    else spaceBefore text low index

/-- Whether a word that is too long for a row is best divided at `index`: after a comma or a brace, or before a command. -/
def isDivision (text : String) (index : Nat) : Bool :=
  let before := Text.byteAt text (index - 1)
  before == 0x2C || before == 0x7B || before == 0x7D || (before != 0x5C && Text.byteAt text index == 0x5C)

/-- The last such index in `(low, index]`. -/
def divisionBefore (text : String) (low : Nat) : Nat → Option Nat
  | 0 => none
  | index + 1 =>
    if index < low then none
    else if isDivision text (index + 1) then some (index + 1)
    else divisionBefore text low index

/-- `wrap` for text that is all printable ASCII. -/
partial def wrapPlain (text : String) (columns hang start indent : Nat) (out : Array Row) : Array Row :=
  let size := text.utf8ByteSize
  let row (stop : Nat) : Row :=
    { start, stop, startByte := start, stopByte := stop, indent, specials := #[] }
  let edge := start + (columns - indent)
  if size ≤ edge then
    out.push (row size)
  else
    let afterSpaces := Text.scan text (· != 0x20) edge
    let first := Text.scan text (· != 0x20) start
    let stop := if afterSpaces > edge then afterSpaces
      else ((spaceBefore text first edge).map (· + 1) <|> divisionBefore text (first + (edge - first) / 2) edge).getD edge
    if stop ≥ size then out.push (row size)
    else wrapPlain text columns hang stop hang (out.push (row stop))

/-- A place where a row can end. -/
structure Break where
  index : Nat
  byte : Nat
  /-- How many cells and specials of the row are before it. -/
  cells : Nat
  specials : Nat

structure Wrap where
  start : Nat := 0
  startByte : Nat := 0
  indent : Nat := 0
  cells : Nat := 0
  specials : Array Special := #[]
  /-- The empty cells before its first word. -/
  margin : Nat := 0
  /-- The last place between two words. -/
  gap : Option Break := none
  /-- The last place where a long word is best divided. -/
  division : Option Break := none

/-- Adds rows for the characters from `index` on. -/
partial def wrap (text : String) (columns hang index byte : Nat) (current : Wrap) (out : Array Row) :
    Array Row :=
  if byte ≥ text.utf8ByteSize then
    out.push (row current index byte current.specials.size)
  else
    let pos : String.Pos.Raw := ⟨byte⟩
    let c := pos.get text
    let after := byte + c.utf8Size
    let plain := Cluster.isPlain c &&
      (after ≥ text.utf8ByteSize || !Unicode.attaches (String.Pos.Raw.get text ⟨after⟩))
    let cluster := if plain then { length := 1, cells := 1, stop := ⟨after⟩ } else Cluster.startingAt text pos
    let isSpace := c == ' ' || c == '\t'
    let cells := if c == '\t' then tabWidth - current.cells % tabWidth else cluster.cells
    let wide := cells > 1 && !isSpace
    let here : Break := { index, byte, cells := current.cells, specials := current.specials.size }
    let isAtMargin := current.cells == current.margin
    let current := if isAtMargin then current
      else if wide then { current with gap := here }
      else if isDivision text byte then { current with division := here }
      else current
    if !isSpace && current.cells + cells > columns && index > current.start then
      let isFar (division : Break) : Bool := current.margin + (columns - current.margin) / 2 < division.cells
      let stop := (current.gap <|> current.division.filter isFar).getD here
      let next : Wrap := {
        start := stop.index, startByte := stop.byte, indent := hang, margin := hang
        cells := hang + (current.cells - stop.cells)
        specials := current.specials.extract stop.specials current.specials.size
        division := (current.division.filter (stop.index < ·.index)).map fun division => { division with
          cells := hang + (division.cells - stop.cells), specials := division.specials - stop.specials } }
      wrap text columns hang index byte next (out.push (row current stop.index stop.byte stop.specials))
    else
      let stopByte := cluster.stop.byteIdx
      let stop := index + cluster.length
      let specials := if plain then current.specials else current.specials.push
        { start := index, length := cluster.length, startByte := byte, stopByte, cells }
      let current := { current with cells := current.cells + cells, specials }
      let after : Break := { index := stop, byte := stopByte, cells := current.cells, specials := specials.size }
      let current := if isSpace && isAtMargin then { current with margin := current.cells }
        else if isSpace || wide then { current with gap := after }
        else current
      wrap text columns hang stop stopByte current out
where
  row (current : Wrap) (stop stopByte specials : Nat) : Row :=
    { start := current.start, stop, startByte := current.startByte, stopByte, indent := current.indent
      specials := current.specials.extract 0 specials }

/--
Breaks a line into rows of at most `columns` cells, after a space or beside a wide character when
there is one behind the line's first word. Spaces may run past the edge. Rows after the first start
under that word.
-/
def rows (text : String) (columns : Nat) : Array Row :=
  let columns := max columns 2
  let hang := min (indentation text) (columns / 2)
  if isPlain text then wrapPlain text columns hang 0 0 #[] else wrap text columns hang 0 0 {} #[]

end Layout

namespace Row

/-- The same row after so many more characters and bytes. -/
def move (row : Row) (characters bytes : Nat) : Row :=
  { row with
    start := row.start + characters, stop := row.stop + characters
    startByte := row.startByte + bytes, stopByte := row.stopByte + bytes
    specials := row.specials.map fun special => { special with
      start := special.start + characters, startByte := special.startByte + bytes, stopByte := special.stopByte + bytes } }

/-- The row with a line break at its end, which shows as a sign of its own. -/
def withBreak (row : Row) : Row :=
  let sign : Special := { start := row.stop, length := 1, startByte := row.stopByte, stopByte := row.stopByte + 1, cells := 1 }
  { row with stop := row.stop + 1, stopByte := row.stopByte + 1, specials := row.specials.push sign }

/-- The cell where the character at `offset` starts, measured from the left edge of the row. -/
def cellAt (row : Row) (offset : Nat) : Nat :=
  row.specials.foldl (init := row.indent + (offset - row.start)) fun cell special =>
    if special.start + special.length ≤ offset then cell + special.cells - special.length
    else if special.start < offset then cell - (offset - special.start)
    else cell

/-- The caret position closest to `x`, which counts cells from the left edge. The end of a row that
is followed by another belongs to the next row, so `last` tells whether it may be returned. -/
def offsetAt (row : Row) (x : Float) (last : Bool) : Nat :=
  go row.start row.indent 0 (row.stop - row.start + 1)
where
  go (offset cell special : Nat) : Nat → Nat
    | 0 => offset
    | fuel + 1 =>
      let (length, cells, special) := match row.specials[special]? with
        | some found => if found.start == offset then (found.length, found.cells, special + 1) else (1, 1, special)
        | none => (1, 1, special)
      if offset ≥ row.stop || (!last && offset + length ≥ row.stop) || x < cell.toFloat + cells.toFloat / 2 then
        offset
      else
        go (offset + length) (cell + cells) special fuel

end Row

namespace Layout

/-- How wide a line is in a field that does not wrap it. The first number counts cells. The second counts letters that have two cells
of the page, but are only as wide as the font is high. -/
def widthInField (line : String) : Nat × Nat :=
  let row := (rows line (tabWidth * line.length))[0]?.getD default
  let wide := row.specials.countP fun { startByte, cells, .. } => cells == 2 && Text.byteAt line startByte != 0x09
  (row.cellAt line.length - 2 * wide, wide)

/-- The rows of lines that show as one, with the breaks between them. -/
def rowsOfLines (lines : List String) (columns : Nat) : Array Row :=
  go lines 0 0 #[]
where
  go : List String → (characters bytes : Nat) → Array Row → Array Row
    | [], _, _, out => out
    | line :: lines, characters, bytes, out =>
      let rows := (rows line columns).map (·.move characters bytes)
      let rows := if lines.isEmpty then rows else rows.modify (rows.size - 1) Row.withBreak
      go lines (characters + line.length + 1) (bytes + line.utf8ByteSize + 1) (out ++ rows)

/-- The row that holds the caret when it is at `offset`. -/
def rowOf (rows : Array Row) (offset : Nat) : Nat :=
  go (rows.size - 1)
where
  go : Nat → Nat
    | 0 => 0
    | index + 1 => if (rows[index + 1]?.any (·.start ≤ offset)) then index + 1 else go index

/-- The caret position after the one at `offset`, or the end of the line. -/
def nextOffset (text : String) (offset : Nat) : Nat :=
  if text.length == text.utf8ByteSize then min (offset + 1) text.length
  else go 0 0
where
  go (index : Nat) (pos : String.Pos.Raw) : Nat :=
    if _more : pos.byteIdx < text.utf8ByteSize then
      let cluster := Cluster.startingAt text pos
      have := Cluster.byteIdx_lt_startingAt text pos
      let index := index + cluster.length
      if index > offset then index else go index cluster.stop
    else
      index
  termination_by text.utf8ByteSize - pos.byteIdx

/-- The caret position before the one at `offset`, or the start of the line. -/
def previousOffset (text : String) (offset : Nat) : Nat :=
  if text.length == text.utf8ByteSize then offset - 1
  else go 0 0
where
  go (index : Nat) (pos : String.Pos.Raw) : Nat :=
    if _more : pos.byteIdx < text.utf8ByteSize then
      let cluster := Cluster.startingAt text pos
      have := Cluster.byteIdx_lt_startingAt text pos
      let after := index + cluster.length
      if after ≥ offset then index else go after cluster.stop
    else
      index
  termination_by text.utf8ByteSize - pos.byteIdx

end Layout

end Web
