import Web.Sheet

/-!
The hidden text area that receives typing. It holds the text around the caret, so that the system's
accent menu, dictation, and input methods can see and replace what is there. What the person did is
worked out by comparing its contents before and after. For many a keyboard on a screen that is the only way to know, because
it does not tell which keys are pressed.
-/

namespace Web

/-- What the text area holds: a stretch of the document with the selection inside. -/
structure InputWindow where
  /-- The position of the first character. -/
  start : Nat := 0
  before : String := ""
  selected : String := ""
  after : String := ""
  /-- The end of the selection. A long selection is shortened in `selected`. -/
  stop : Nat := 0
deriving BEq, Repr, Inhabited

namespace InputWindow

def reach : Nat := 200
def longest : Nat := 4000

def ofSheet (sheet : Sheet) (selection : Selection) : InputWindow :=
  let start := selection.start
  let stop := selection.stop
  -- The line break before the line is in it, so that a keyboard on the screen can delete that, too.
  let windowStart := max (sheet.buffer.lineStart (sheet.buffer.lineAt start) - 1) (start - reach)
  let windowStop := min (sheet.buffer.lineEnd (sheet.buffer.lineAt stop)) (stop + reach)
  let selected := if stop - start ≤ longest then sheet.buffer.slice start stop
    else sheet.buffer.slice start (start + reach) ++ "…" ++ sheet.buffer.slice (stop - reach) stop
  { start := windowStart, before := sheet.buffer.slice windowStart start, selected
    after := sheet.buffer.slice stop windowStop, stop }

def value (window : InputWindow) : String :=
  window.before ++ window.selected ++ window.after

/-- The part of the text area to select. -/
def range (window : InputWindow) : Nat × Nat :=
  (window.before.length, window.before.length + window.selected.length)

/-- Where a position of the document is in the text area. Those that a long selection leaves out are all in one place. -/
def offsetOf (window : InputWindow) (position : Nat) : Nat :=
  let first := window.before.length + reach
  if position ≤ window.start + first then position - window.start
  else max first (window.value.length - (window.stop + window.after.length - position))

/-- The position in the document of a place in the text area. -/
def positionOf (window : InputWindow) (offset : Nat) : Nat :=
  if offset ≤ window.before.length + reach then window.start + offset
  else window.stop + window.after.length - (window.value.length - offset)

/-- How many characters two lists have in common at the start. -/
def common : List Char → List Char → Nat → Nat
  | a :: as, b :: bs, count => if a == b then common as bs (count + 1) else count
  | _, _, count => count

/-- What was typed: `back` characters before the selection and `ahead` after it were replaced along with it by `text`. -/
structure Typed where
  back : Nat
  ahead : Nat := 0
  text : String
deriving BEq, Repr, Inhabited

/-- Reads an edit from the new contents of the text area, where nothing behind `caret` is new. Typing leaves alone what follows
the selection. Only a keyboard that corrects the word around it does not. -/
def typed (window : InputWindow) (value : String) (caret : Nat := 0) : Typed :=
  let left := min (common window.after.toList.reverse value.toList.reverse 0) (value.length - caret)
  let body := (value.dropEnd left).copy
  let kept := common window.before.toList body.toList 0
  { back := window.before.length - kept, ahead := window.after.length - left, text := (body.drop kept).copy }

end InputWindow

/-- Text an input method is still working on. It is shown in place but is not yet part of the
document, so nobody else sees it and undo ignores it. -/
structure Composition where
  /-- What the composed text will replace. -/
  start : Nat
  stop : Nat
  text : String := ""
  /-- The caret, counted from `start`. -/
  caret : Nat := 0
  /-- What the text area held when the composition began. -/
  window : InputWindow
  sheet : Sheet
deriving Inhabited

end Web
