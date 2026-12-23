import Collab.Message
import Web.Change
import Web.Highlight
import Web.Layout

/-!
What people suggest in a text, as it shows there. Words that somebody suggests to delete are not in the text any more, but stand
where they were and take up room. A caret goes past them as if they were one character.
-/

namespace Web

open Collab (Effect Op Review SuggestionId)

/-- Words that somebody suggests to delete. -/
structure Struck where
  /-- Which character of the text, or of a line, they stand before. -/
  position : Nat
  words : String
  id : SuggestionId
deriving BEq, Repr, Inhabited

/-- Words of the text that somebody suggests to add. -/
structure Added where
  start : Nat
  stop : Nat
  id : SuggestionId
deriving BEq, Repr, Inhabited

/-- The number of the first one that `isPast` holds for, as it does for all after that. -/
@[specialize] def firstPast {α : Type} (all : Array α) (isPast : α → Bool) : Nat :=
  go 0 all.size
where
  go (low high : Nat) : Nat :=
    if low < high then
      let middle := (low + high) / 2
      if all[middle]?.all isPast then go low middle else go (middle + 1) high
    else low
  termination_by high - low

/-- Everything that people suggest in a text, in order. -/
structure Suggested where
  struck : Array Struck := #[]
  added : Array Added := #[]
deriving BEq, Repr, Inhabited

namespace Suggested

def ofReview (review : Review) : Suggested :=
  (review.foldl (init := (({} : Suggested), 0)) fun ({ struck, added }, position) part => match part with
    | .here count none => ({ struck, added }, position + count)
    | .here count (some { id, .. }) =>
      ({ struck, added := added.push { start := position, stop := position + count, id } }, position + count)
    | .struck words { id, .. } _ => ({ struck := struck.push { position, words, id }, added }, position)).1

def isEmpty (suggested : Suggested) : Bool := suggested.struck.isEmpty && suggested.added.isEmpty

/-- What is struck out in a line from `start` to `stop`. Positions count from its start then. -/
def struckIn (suggested : Suggested) (start stop : Nat) : Array Struck :=
  let { struck, .. } := suggested
  if struck.isEmpty then struck
  else (struck.extract (firstPast struck (start ≤ ·.position)) (firstPast struck (stop < ·.position))).map fun one =>
    { one with position := one.position - start }

def isStruckAt (suggested : Suggested) (position : Nat) : Bool :=
  let { struck, .. } := suggested
  !struck.isEmpty && struck[firstPast struck (position ≤ ·.position)]?.any (·.position == position)

/-- How many characters are struck out at a position. -/
def lengthAt (suggested : Suggested) (position : Nat) : Nat :=
  ((suggested.struckIn position position).map (·.words.length)).sum

/-- The words that somebody suggests to add between two positions, or right beside them. -/
def addedIn (suggested : Suggested) (start stop : Nat) : Array Added :=
  let { added, .. } := suggested
  if added.isEmpty then added
  else added.extract (firstPast added (start ≤ ·.stop)) (firstPast added (stop < ·.start))

/-- The suggestion that a caret is at, and how long its words are there. Those that are struck out beside it come first. -/
def at? (suggested : Suggested) (caret : Nat) (isBefore : Bool) : Option (SuggestionId × Nat) :=
  let struck := suggested.struckIn caret caret
  match if isBefore then struck[0]? else struck.back? with
  | some { id, .. } => some (id, 0)
  | none =>
    let touching := suggested.addedIn caret caret
    (if isBefore then touching.back? else touching[0]?).map fun { start, stop, id } => (id, stop - start)

/-- The suggestions that some text has a part of. What is struck out at its ends is not in it. -/
def within (suggested : Suggested) (start stop : Nat) : Array SuggestionId :=
  let struck := (suggested.struckIn start stop).filter fun { position, .. } => 0 < position && position < stop - start
  let added := (suggested.addedIn start stop).filter fun one => one.start < stop && start < one.stop
  struck.map (·.id) ++ added.map (·.id)

/-- Whether an edit changes what people suggest, and not only where that is. -/
def isAbout (suggested : Suggested) (op : Op) : Effect → Bool
  | .made (.edit []) | .merged => (Change.ofOp op).any fun { start, stop, .. } =>
      !(suggested.addedIn start stop).isEmpty || !(suggested.struckIn start stop).isEmpty
  | _ => true

/-- Takes all of it along with a change of the text. Whoever makes that knows better what becomes of what is right beside it. -/
def follow (suggested : Suggested) (change : Change) : Suggested :=
  let { start, stop, text } := change
  if suggested.isEmpty then suggested
  else
    let come := text.length
    let moved (position : Nat) : Nat :=
      if position ≤ start then position else if position < stop then start else position - (stop - start) + come
    { struck := suggested.struck.map fun one => { one with position := moved one.position }
      added := suggested.added.map fun one => { one with start := moved one.start, stop := moved one.stop } }

end Suggested

/-- Struck words in a line. -/
structure Inlay where
  /-- Where they are in the text of the line, in characters and in bytes. -/
  offset : Nat
  byte : Nat
  /-- What they take up of the line as it shows. -/
  start : Nat
  stop : Nat
  startByte : Nat
  stopByte : Nat
  id : SuggestionId
deriving Repr, Inhabited

/-- A line as it shows, with the struck words among its text. Places count the characters of all that. -/
structure ShownLine where
  text : String
  inlays : Array Inlay := #[]
deriving Repr, Inhabited

namespace ShownLine

/-- Puts struck words into a line. Their positions count from its start. -/
def of (text : String) (struck : Array Struck) : ShownLine :=
  if struck.isEmpty then { text }
  else
    let (line, _, byte) := struck.foldl (init := (({ text := "" } : ShownLine), 0, 0)) fun (line, more, byte) { position, words, id } =>
      let passed := (line.inlays.back?.map (·.offset)).getD 0
      let next := Text.advance text byte (position - passed)
      let before := line.text ++ Text.between text byte next
      let (start, startByte) := (position + more, before.utf8ByteSize)
      let inlay : Inlay := {
        offset := position, byte := next, id
        start, stop := start + words.length, startByte, stopByte := startByte + words.utf8ByteSize }
      ({ text := before ++ words, inlays := line.inlays.push inlay }, more + words.length, next)
    { line with text := line.text ++ Text.between text byte text.utf8ByteSize }

/-- Where the caret is that is at `offset` in the text: after what is struck out there, or before it. -/
def placeOf (line : ShownLine) (offset : Nat) (isBefore : Bool := false) : Nat :=
  line.inlays.foldl (init := offset) fun place inlay =>
    if inlay.offset < offset || inlay.offset == offset && !isBefore then place + (inlay.stop - inlay.start) else place

/-- Where a place is in the text. All of what is struck out is where it stood. -/
def offsetOf (line : ShownLine) (place : Nat) : Nat :=
  line.inlays.foldl (init := place) fun offset { start, stop, .. } => offset - (min place stop - min place start)

/-- The rows of the line. A line break that is struck out ends a row, too. -/
def rows (line : ShownLine) (columns : Nat) : Array Row :=
  if line.inlays.isEmpty then Layout.rows line.text columns else Layout.rowsOfLines (line.text.splitOn "\n") columns

/-- The row where the line itself starts, after the lines that are struck out before it. -/
def firstRow (line : ShownLine) (rows : Array Row) : Nat :=
  let above := (line.inlays.filter (·.offset == 0)).foldl (init := 0) fun above { start, startByte, stopByte, .. } =>
    match (Text.between line.text startByte stopByte).splitOn "\n" with
    | [] | [_] => above
    | parts => start + (parts.dropLast.map (·.length + 1)).sum
  if above = 0 then 0 else Layout.rowOf rows above

/-- The caret in a row that is closest to `x`, as an offset in the text and whether it is before what is struck out there. There is
none if the row only has a part of struck words that go on in both directions. -/
def caretAt? (line : ShownLine) (rows : Array Row) (index : Nat) (x : Float) : Option (Nat × Bool) :=
  let row := rows.getD index default
  let isLast := index + 1 ≥ rows.size
  let offset := line.offsetOf (row.offsetAt x isLast)
  let (before, after) := (line.placeOf offset true, line.placeOf offset)
  if before == after then some (offset, false)
  else match decide (row.start ≤ before), isLast || after < row.stop with
    | true, true => some (offset, x < (row.cellAt before + row.cellAt after).toFloat / 2)
    | true, false => some (offset, true)
    | false, true => some (offset, false)
    | false, false => none

/-- The same in the next row `up` or down that has any if this one has none. -/
def caretFrom (line : ShownLine) (rows : Array Row) (index : Nat) (x : Float) (up : Bool) : Nat × Bool :=
  let (offset, isBefore) : Nat × Bool := (line.offsetOf (rows.getD index default).start, up)
  (line.caretAt? rows index x).getD <|
    (line.caretAt? rows (Layout.rowOf rows (line.placeOf offset isBefore)) x).getD (offset, isBefore)

/-- The style of everything in the line. `tokens` are those of its text. -/
def tokens (line : ShownLine) (tokens : Array Highlight.Token) : Array Highlight.Token :=
  if line.inlays.isEmpty then tokens
  else
    let put (state : Array Highlight.Token × Nat) (inlay : Inlay) : Array Highlight.Token × Nat :=
      (state.1.push { style := .struck, stop := inlay.stopByte }, state.2 + (inlay.stopByte - inlay.startByte))
    let start := ((#[] : Array Highlight.Token), 0, line.inlays.toList)
    let (out, more, rest) := tokens.foldl (init := start) fun (out, more, inlays) token =>
      let (inside, rest) := inlays.span (·.byte < token.stop)
      let (out, more) := inside.foldl (init := (out, more)) fun state inlay =>
        put (state.1.push { token with stop := inlay.startByte }, state.2) inlay
      (out.push { token with stop := token.stop + more }, more, rest)
    (rest.foldl put (out, more)).1

end ShownLine

end Web
