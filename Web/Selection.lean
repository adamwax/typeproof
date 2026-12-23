import Web.Change

namespace Web

/-- Selected text. `head` is the end that moves, where the caret is. -/
structure Selection where
  anchor : Nat
  head : Nat
  /-- The cell that moving up or down aims for, while it differs from the caret's own. -/
  goal : Option Nat := none
  /-- Whether a caret is before the words that are struck out in its place, and not after them. -/
  isBefore : Bool := false
deriving Repr, Inhabited

namespace Selection

def caret (position : Nat) (isBefore : Bool := false) : Selection := { anchor := position, head := position, isBefore }

def start (selection : Selection) : Nat := min selection.anchor selection.head
def stop (selection : Selection) : Nat := max selection.anchor selection.head
def isEmpty (selection : Selection) : Bool := selection.anchor == selection.head

/-- Whether `head` is before what is struck out in its place. Struck words at the ends of selected text are not a part of it. -/
def headIsBefore (selection : Selection) : Bool :=
  if selection.isEmpty then selection.isBefore else selection.anchor < selection.head

instance : BEq Selection where
  beq a b := a.anchor == b.anchor && a.head == b.head

/-- Follows an edit made by someone else. Text they insert at either end stays outside. -/
def follow (op : Collab.Op) (selection : Selection) : Selection :=
  if selection.isEmpty then
    caret (shift op selection.head .before) selection.isBefore
  else
    let stop := shift op selection.stop .before
    let start := min (shift op selection.start .after) stop
    if selection.anchor ≤ selection.head then { anchor := start, head := stop }
    else { anchor := stop, head := start }

/-- Whether two selections share text, or a caret touches the other one. -/
def meets (a b : Selection) : Bool :=
  if a.isEmpty || b.isEmpty then a.start ≤ b.stop && b.start ≤ a.stop
  else a.start < b.stop && b.start < a.stop

def join (a b : Selection) : Selection :=
  let start := min a.start b.start
  let stop := max a.stop b.stop
  if a.anchor ≤ a.head then { anchor := start, head := stop } else { anchor := stop, head := start }

end Selection

/-- How much a click or a drag selects at a time. -/
inductive Grain where
  | character
  | word
  | line
deriving BEq, Repr, Inhabited

/-- What the last of several clicks in a row selects. -/
def Grain.ofClicks (clicks : Nat) : Grain :=
  match clicks % 3 with
  | 2 => .word
  | 0 => if clicks = 0 then .character else .line
  | _ => .character

/-- How far a view scrolls at each step while a drag that selects is at an end of it or beyond, faster the further it is. The
bottom can be the end of the screen, which the pointer cannot leave, so the last points before it count as well. -/
def dragScroll (place room : Float) : Float :=
  if place < 0 then place / 2 - 6 else if place > room - 8 then (place - room) / 2 + 10 else 0

/-- One selection that stays in view, and any others edited along with it. No two of them meet. -/
structure Selections where
  main : Selection
  others : Array Selection := #[]
deriving BEq, Repr, Inhabited

namespace Selections

def single (selection : Selection) : Selections := { main := selection }

/-- Joins the ones that meet. -/
def ofMain (main : Selection) (others : Array Selection) : Selections :=
  let sorted := others.qsort fun a b => a.start < b.start || (a.start == b.start && a.stop < b.stop)
  let (main, kept) := sorted.foldl (init := (main, #[])) fun (main, kept) selection =>
    if main.meets selection then (main.join selection, kept)
    else match kept.back? with
      | some last => if last.meets selection then (main, kept.pop.push (last.join selection))
        else (main, kept.push selection)
      | none => (main, kept.push selection)
  { main, others := kept.filter (!main.meets ·) }

/-- Every selection in text order, each with whether it is the main one. -/
def inOrder (selections : Selections) : Array (Selection × Bool) :=
  let before := selections.others.filter (·.start < selections.main.start)
  let after := selections.others.filter fun other => !(other.start < selections.main.start)
  before.map (·, false) ++ #[(selections.main, true)] ++ after.map (·, false)

def map (selections : Selections) (f : Selection → Selection) : Selections :=
  ofMain (f selections.main) (selections.others.map f)

def follow (op : Collab.Op) (selections : Selections) : Selections :=
  selections.map (·.follow op)

end Selections

end Web
