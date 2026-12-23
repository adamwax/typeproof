import Web.EditorView
import Web.Reel

/-! Draws a list at the word that it is for. The focus stays in the text. -/

namespace Web.CaretList

variable {μ : Type}

open Html Attribute

/-- In pixels, which the stylesheet has to agree with. -/
private def border : Nat := 5

/-- From the left edge of the list to its text, which stands right under the word. -/
private def indent : Nat := 13

/-- How many rows show at most. The others can be scrolled to. -/
def rowsInView : Nat := 8

/-- Room between the list and the edge of what shows of the text. -/
private def gap : Nat := 4

/-- Where a list of so many rows starts, and how high it is, if its word is in the row of the text that starts at `line` and the
text shows from `top` to `bottom`. It is under the word, unless it only fits above or has more room there. -/
def placed (rows line top bottom : Nat) (rowHeight : Nat := 26) : Nat × Nat :=
  let height (rows : Nat) : Nat := rows * rowHeight + 2 * border
  let whole := height (min rowsInView rows)
  let under := line + Frame.rowHeight
  let (roomAbove, roomUnder) := (line - top - gap, bottom - under - gap)
  let isUnder := whole ≤ roomUnder || roomAbove ≤ roomUnder
  let height := min whole (max (height 1) (if isUnder then roomUnder else roomAbove))
  (if isUnder then under else line - height, height)

/-- A row with something that can be taken. The Enter key takes the chosen one, and `key` says what takes this one if it is not. -/
def row (index : Nat) (isChosen : Bool) (key hint : String) (content : Array (Html μ)) (tell : EditorEvent → μ) : Html μ :=
  let key := if isChosen then "⏎" else key
  let press : Detail → Option μ
    | .pointer { button := 0, .. } => some (tell (.take index))
    | _ => none
  button (#[classes [("offer", true), ("chosen", isChosen)], role "option", aria "selected" (toString isChosen), tabIndex (-1),
      .known (if isChosen then "offer" else ""), .title hint, .on .mouseDown press] ++ if isChosen then #[.id "offer"] else #[]) <|
    content ++ if key.isEmpty then #[] else #[textIn "span" #[cls "key"] key]

/-- The list for the word from `start` to `stop`, which is `width` pixels wide. -/
def view (name kind : String) (width : Nat) (editor : Editor) (frame : Frame) (isTouch : Bool) (start stop : Nat)
    (rows : Array (Html μ)) : Html μ :=
  let sheet := editor.shown
  let last := sheet.place stop
  let first := sheet.place start
  let cell := Frame.gutter sheet.lines.lineCount + if first.row == last.row then first.cell else last.cell
  let rowHeight := Reel.rowHeight 26 isTouch
  let (top, height) := placed rows.size (last.row * Frame.rowHeight) frame.top.toUInt64.toNat
    (frame.top + frame.height).toUInt64.toNat rowHeight
  div #[cls s!"offers {kind}", .id "offers", role "listbox", label name, .style "top" s!"{top}px", .style "height" s!"{height}px",
    .style "--row" s!"{rowHeight}px", .style "width" s!"{width}px",
    .style "left" s!"min({cell}ch - {indent}px, max(0px, 100% - {width}px))"] rows

end Web.CaretList
