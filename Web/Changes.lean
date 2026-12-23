import Web.Diff
import Web.EditorView

/-! What has changed since an older text, line by line and in the editor's colours. -/

namespace Web

/-- A piece of a line in one colour. -/
structure Stroke where
  fate : Fate
  style : Highlight.Style
  text : String
deriving BEq, Repr, Inhabited

/-- A row of the comparison. Its key stays the same when the new text changes somewhere else. -/
inductive ChangeRow where
  /-- The number of a line is the one it has in the new text. A line whose words changed counts as kept. -/
  | line (key : String) (number : Option Nat) (fate : Fate) (strokes : Array Stroke)
  /-- Lines left out because nothing changed near them. -/
  | skipped (key : String) (count : Nat)
deriving BEq, Repr, Inhabited

namespace Changes

/-- A line that is read from left to right in its colours. -/
structure Reader where
  line : String
  tokens : Array Highlight.Token
  /-- The first token that has not been read to its end. -/
  token : Nat := 0
  /-- How many bytes have been read. -/
  read : Nat := 0

namespace Reader

/-- Reads on up to a byte offset. -/
def upTo (reader : Reader) (stop : Nat) (fate : Fate) (out : Array Stroke) : Array Stroke × Reader :=
  if inside : reader.token < reader.tokens.size then
    let token := reader.tokens[reader.token]
    let read := min token.stop stop
    let out := if reader.read < read then
        out.push { fate, style := token.style, text := Text.between reader.line reader.read read }
      else out
    if token.stop ≤ stop then upTo { reader with token := reader.token + 1, read } stop fate out
    else (out, { reader with read })
  else (out, reader)
termination_by reader.tokens.size - reader.token

/-- Reads as much as `text` has. -/
def past (reader : Reader) (text : String) (fate : Fate) (out : Array Stroke) : Array Stroke × Reader :=
  reader.upTo (reader.read + text.utf8ByteSize) fate out

end Reader

/-- How far the comparison has been gone through. -/
structure Walk where
  rows : Array ChangeRow := #[]
  /-- How many lines of either text have passed. -/
  old : Nat := 0
  new : Nat := 0
  /-- How many of the new text have passed since the last one of the old. -/
  added : Nat := 0
  /-- What is open here in the old text, unless it is the same as in the new one. -/
  state : Option Highlight.State := none

def step (sheet : Sheet) (walk : Walk) (shown : Diff.Shown) : Walk :=
  let language := sheet.lines.language
  let newState := (sheet.lines.info walk.new).state
  let oldState := walk.state.getD newState
  let reader (line : String) (state : Highlight.State) : Reader :=
    { line, tokens := Highlight.tokens language line state }
  let whole (line : String) (state : Highlight.State) (fate : Fate) : Array Stroke :=
    ((reader line state).past line fate #[]).1
  let key := toString walk.old
  let number := some (walk.new + 1)
  match shown with
  | .skipped count => {
      rows := walk.rows.push (.skipped key count), old := walk.old + count, new := walk.new + count }
  | .row (.same line) => {
      rows := walk.rows.push (.line key number .kept (whole line newState .kept))
      old := walk.old + 1, new := walk.new + 1 }
  | .row (.gone line) => { walk with
      rows := walk.rows.push (.line key none .gone (whole line oldState .gone))
      old := walk.old + 1, added := 0, state := some (Highlight.after language line oldState) }
  | .row (.added line) => { walk with
      rows := walk.rows.push (.line s!"{key}+{walk.added}" number .added (whole line newState .added))
      new := walk.new + 1, added := walk.added + 1, state := some oldState }
  | .row (.changed runs) =>
    let oldLine := String.join (runs.toList.map Diff.Run.old)
    let newLine := String.join (runs.toList.map Diff.Run.new)
    let (strokes, _) := runs.foldl (init := (#[], reader oldLine oldState, reader newLine newState))
      fun (strokes, old, new) run =>
        let (_, old) := old.past run.kept .kept #[]
        let (strokes, new) := new.past run.kept .kept strokes
        let (strokes, old) := old.past run.gone .gone strokes
        let (strokes, new) := new.past run.added .added strokes
        (strokes, old, new)
    { rows := walk.rows.push (.line key number .kept strokes)
      old := walk.old + 1, new := walk.new + 1
      state := some (Highlight.after language oldLine oldState) }

/-- Compares an older text with the one in the editor. There are no rows if nothing changed. -/
def since (old : String) (sheet : Sheet) : Array ChangeRow :=
  let rows := Diff.compareLines (old.splitOn "\n") (sheet.buffer.toString.splitOn "\n")
  ((Diff.shown rows).foldl (step sheet) {}).rows

variable {μ : Type}

open Html Attribute

/-- The words of a line, with those that are gone or added in elements of their own. -/
def words (strokes : Array Stroke) : Array (Html μ) :=
  let close (out : Array (Html μ)) (fate : Fate) (part : Array (Html μ)) : Array (Html μ) :=
    match fate with
    | .kept => out ++ part
    | .gone => out.push (node "del" #[] part)
    | .added => out.push (node "ins" #[] part)
  let (out, fate, part) := strokes.foldl (init := (#[], Fate.kept, #[])) fun (out, fate, part) stroke =>
    let text := EditorView.visible stroke.text
    let piece := if stroke.style == .text then .text text
      else textIn "span" #[cls (EditorView.className stroke.style)] text
    if stroke.fate == fate then (out, fate, part.push piece) else (close out fate part, stroke.fate, #[piece])
  close out fate part

def rowView : ChangeRow → Html μ
  | .line key number fate strokes =>
    let kind := classes [("change", true), ("gone", fate == .gone), ("added", fate == .added)]
    let number := number.toArray.map fun number => .attribute "data-line" (toString number)
    (div (#[kind] ++ number) (words strokes)).keyed key
  | .skipped key count => (textIn "div" #[cls "skipped"] s!"{count} lines without changes").keyed key

end Changes

end Web
