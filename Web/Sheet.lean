import Web.Lines
import Web.Selection

/-! Text laid out in rows, and the ways a caret can move through it. -/

namespace Web

structure Sheet where
  buffer : Buffer
  lines : Lines
  /-- What people suggest in the text. -/
  suggested : Suggested := {}
deriving Inhabited

/-- Where a character stands. `row` counts from the top of the text and `cell` from the left edge. -/
structure Place where
  line : Nat
  offset : Nat
  row : Nat
  cell : Nat
deriving BEq, Repr, Inhabited

inductive Motion where
  | left
  | right
  | wordLeft
  | wordRight
  | rowStart
  | rowEnd
  | up (rows : Nat)
  | down (rows : Nat)
  | documentStart
  | documentEnd
deriving BEq, Repr, Inhabited

namespace Sheet

open Collab (Op)

def ofBuffer (buffer : Buffer) (language : Highlight.Language) (columns : Nat) (firstId : Nat := 0)
    (suggested : Suggested := {}) : Sheet :=
  { buffer, lines := .build language columns buffer firstId suggested, suggested }

def length (sheet : Sheet) : Nat := sheet.buffer.length

def rowCount (sheet : Sheet) : Nat := sheet.lines.rowCount

def rewrap (sheet : Sheet) (columns : Nat) : Sheet :=
  if columns == sheet.lines.columns then sheet
  else { sheet with lines := sheet.lines.rewrap columns sheet.buffer sheet.suggested }

def replace (sheet : Sheet) (change : Change) : Sheet :=
  let first := sheet.buffer.lineAt change.start
  let removed := sheet.buffer.lineAt change.stop - first + 1
  let buffer := sheet.buffer.replace change.start change.stop change.text
  let added := countNewlines change.text.toSlice + 1
  let suggested := sheet.suggested.follow change
  { buffer, suggested, lines := sheet.lines.replace buffer first removed added suggested }

/-- An operation with more changes than this lays out the whole text again. -/
def changeLimit : Nat := 200

def apply (sheet : Sheet) (op : Op) : Sheet :=
  let changes := Change.ofOp op
  if changes.size > changeLimit then
    ofBuffer ((sheet.buffer.apply op).getD sheet.buffer) sheet.lines.language sheet.lines.columns
      sheet.lines.nextId
  else
    changes.foldr (fun change sheet => sheet.replace change) sheet

/-- Takes over what people suggest in the text now. -/
def suggest (sheet : Sheet) (suggested : Suggested) : Sheet :=
  let (old, new) := (sheet.suggested.struck, suggested.struck)
  let isSame (one other : Struck) : Bool := one.position == other.position && one.words == other.words
  let rec common (from_ : Array Struck → Nat → Option Struck) (count : Nat) : Nat → Nat
    | 0 => count
    | left + 1 => match from_ old count, from_ new count with
      | some one, some other => if isSame one other then common from_ (count + 1) left else count
      | _, _ => count
  let before := common (·[·]?) 0 (min old.size new.size)
  let after := common (fun all count => all[all.size - 1 - count]?) 0 (min old.size new.size - before)
  let changed := old.extract before (old.size - after) ++ new.extract before (new.size - after)
  let lines := changed.foldl (init := #[]) fun (lines : Array Nat) one =>
    let line := sheet.buffer.lineAt one.position
    if lines.back? == some line then lines else lines.push line
  { sheet with suggested, lines := sheet.lines.recount sheet.buffer suggested lines }

/-- A line as it shows, and its rows. -/
def rowsOf (sheet : Sheet) (line : Nat) : ShownLine × Array Row :=
  let { buffer, suggested, lines } := sheet
  let shown := ShownLine.of (buffer.line line) (suggested.struckIn (buffer.lineStart line) (buffer.lineEnd line))
  (shown, shown.rows lines.columns)

/-- Where a caret is. `isBefore` tells whether it is before what is struck out there. -/
def place (sheet : Sheet) (position : Nat) (isBefore : Bool := false) : Place :=
  let line := sheet.buffer.lineAt position
  let offset := position - sheet.buffer.lineStart line
  let (shown, rows) := sheet.rowsOf line
  let place := shown.placeOf offset isBefore
  let index := Layout.rowOf rows place
  { line, offset, row := sheet.lines.rowsBefore line + index
    cell := (rows.getD index default).cellAt place }

/-- The caret in a row that is closest to a point on the grid. A row in the middle of struck words has none, and so the next one
`up` or down counts. -/
def caretFrom (sheet : Sheet) (row : Nat) (x : Float) (up : Bool) : Selection :=
  let (line, index) := sheet.lines.lineAtRow row
  let (shown, rows) := sheet.rowsOf line
  let (offset, isBefore) := shown.caretFrom rows index x up
  .caret (sheet.buffer.lineStart line + offset) isBefore

/-- The caret closest to a point on the grid. -/
def caretAt (sheet : Sheet) (row : Nat) (x : Float) : Selection :=
  let up := sheet.caretFrom row x true
  let down := sheet.caretFrom row x false
  let rowOf (caret : Selection) : Nat := (sheet.place caret.head caret.isBefore).row
  if row - rowOf up ≤ rowOf down - row then up else down

/-- The position closest to a point on the grid. -/
def positionAt (sheet : Sheet) (row : Nat) (x : Float) : Nat := (sheet.caretFrom row x false).head

/-- How many words start before a position. -/
def wordsBefore (sheet : Sheet) (position : Nat) : Collab.WordCount :=
  let line := sheet.buffer.lineAt position
  let (before, info) := sheet.lines.find (·.lines > line)
  if sheet.lines.language != .tex then {}
  else
    let text := sheet.buffer.line line
    let offset := (text.take (position - sheet.buffer.lineStart line)).utf8ByteSize
    before.words + .ofLine text info.state 0 offset

/-- How many words start between two positions. -/
def wordsIn (sheet : Sheet) (start stop : Nat) : Collab.WordCount := sheet.wordsBefore stop - sheet.wordsBefore start

inductive CharClass where
  | space
  | word
  | mark
deriving BEq

def classOf (c : Char) : CharClass :=
  if c == ' ' || c == '\t' || c == '\n' then .space
  else if c.isAlphanum || c.toNat ≥ 0x80 then .word
  else .mark

/-- The first position from `position` on where `stop` holds, or the end. -/
@[specialize] partial def seek (sheet : Sheet) (stop : Char → Bool) (position : Nat) : Nat :=
  match sheet.buffer.char? position with
  | some c => if stop c then position else seek sheet stop (position + 1)
  | none => sheet.length

/-- The last position up to `position` with `stop` holding just before it, or the start. -/
@[specialize] def seekBack (sheet : Sheet) (stop : Char → Bool) : Nat → Nat
  | 0 => 0
  | position + 1 =>
    match sheet.buffer.char? position with
    | some c => if stop c then position + 1 else seekBack sheet stop position
    | none => seekBack sheet stop position

/-- The end of the word at or after `position`. A command and its backslash count as one word. -/
def wordEnd (sheet : Sheet) (position : Nat) : Nat :=
  let start := sheet.seek (classOf · != .space) position
  match sheet.buffer.char? start with
  | none => start
  | some '\\' =>
    if (sheet.buffer.char? (start + 1)).any (classOf · == .word) then
      sheet.seek (classOf · != .word) (start + 1)
    else start + 1
  | some c => sheet.seek (classOf · != classOf c) start

/-- The start of the word at or before `position`. -/
def wordStart (sheet : Sheet) (position : Nat) : Nat :=
  let stop := sheet.seekBack (classOf · != .space) position
  if stop = 0 then 0
  else match sheet.buffer.char? (stop - 1) with
    | none => stop
    | some c =>
      let start := sheet.seekBack (classOf · != classOf c) stop
      if classOf c == .word && start > 0 && sheet.buffer.char? (start - 1) == some '\\' then start - 1
      else start

/-- Where the word, the command or the single character ends that has the character at `position`. -/
def tokenEnd (sheet : Sheet) (position : Nat) : Nat :=
  match sheet.buffer.char? position with
  | none => position
  | some '\\' => max (sheet.wordEnd position) (min sheet.length (position + 2))
  | some c => if classOf c == .word then sheet.wordEnd position else position + 1

/-- Where the word starts that has the character at `position`, or the command that ends with that star. Anything else
starts there. -/
def tokenStart (sheet : Sheet) (position : Nat) : Nat :=
  let start := sheet.seekBack (classOf · != .word) position
  match sheet.buffer.char? position with
  | none => position
  | some '*' => if start < position && start > 0 && sheet.buffer.char? (start - 1) == some '\\' then start - 1 else position
  | some c => if classOf c == .word then start else position

/-- The word around `position`, without a command's backslash, or whatever else is there. -/
def wordAround (sheet : Sheet) (position : Nat) : Nat × Nat :=
  let after := (sheet.buffer.char? position).filter (· != '\n')
  let before := if position = 0 then none else (sheet.buffer.char? (position - 1)).filter (· != '\n')
  let class? := match after.map classOf, before.map classOf with
    | some .word, _ | _, some .word => some CharClass.word
    | some class_, _ => some class_
    | none, class_ => class_
  match class? with
  | none => (position, position)
  | some class_ =>
    let differs (c : Char) : Bool := classOf c != class_ || c == '\n'
    (sheet.seekBack differs position, sheet.seek differs position)

/-- The caret where the head of a selection goes. Moving up and down returns to the cell in `goal`. A caret goes past what is
struck out as if that were one character. -/
def move (sheet : Sheet) (selection : Selection) (motion : Motion) : Selection :=
  let { buffer, .. } := sheet
  let position := selection.head
  let isBefore := selection.headIsBefore
  let line := buffer.lineAt position
  let start := buffer.lineStart line
  let isAtStruck := selection.isEmpty && sheet.suggested.isStruckAt position
  match motion with
  | .left =>
    if isAtStruck && !isBefore then .caret position (isBefore := true)
    else .caret (if position > start then start + Layout.previousOffset (buffer.line line) (position - start) else position - 1)
  | .right =>
    if isAtStruck && isBefore then .caret position
    else if position < buffer.lineEnd line then
      .caret (start + Layout.nextOffset (buffer.line line) (position - start)) (isBefore := true)
    else .caret (min (position + 1) sheet.length) (isBefore := position < sheet.length)
  | .wordLeft => .caret (sheet.wordStart position)
  | .wordRight => .caret (sheet.wordEnd position) (isBefore := true)
  | .up count =>
    let place := sheet.place position isBefore
    let goal := selection.goal.getD place.cell
    let caret := if place.row = 0 then .caret 0 (isBefore := true) else sheet.caretFrom (place.row - count) goal.toFloat (up := true)
    { caret with goal }
  | .down count =>
    let place := sheet.place position isBefore
    let goal := selection.goal.getD place.cell
    let caret := if place.row + 1 ≥ sheet.rowCount then .caret sheet.length
      else sheet.caretFrom (min (place.row + count) (sheet.rowCount - 1)) goal.toFloat (up := false)
    { caret with goal }
  | .rowStart =>
    let (shown, rows) := sheet.rowsOf line
    let place := shown.placeOf (position - start) isBefore
    let index := Layout.rowOf rows place
    let first := shown.offsetOf (Text.scan shown.text (· != 0x20) 0)
    let (offset, isBefore) := if index > 0 then shown.caretFrom rows index 0 (up := true)
      else (if place == shown.placeOf first true then 0 else first, true)
    .caret (start + offset) isBefore
  | .rowEnd =>
    let (shown, rows) := sheet.rowsOf line
    let place := shown.placeOf (position - start) isBefore
    let index := Layout.rowOf rows place
    let row := rows.getD index default
    let (offset, side) := shown.caretFrom rows index (row.cellAt row.stop + 1).toFloat (up := false)
    if shown.placeOf offset side == place then .caret (buffer.lineEnd line) else .caret (start + offset) side
  | .documentStart => .caret 0 (isBefore := true)
  | .documentEnd => .caret sheet.length

end Sheet

end Web
