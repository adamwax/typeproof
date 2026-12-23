import Web.Html

/-!
Lists that can have thousands of rows, all of one height. Only the rows in view and some around them are
on the page.
-/

namespace Web

/-- How far such a list is scrolled, and how much of it shows. Sizes are in pixels. -/
structure Reel where
  top : Float := 0
  /-- Until the browser has said how much it is, this is more than most windows show. -/
  height : Float := 1200
deriving BEq, Repr, Inhabited

namespace Reel

def ofView (view : View) : Reel := { top := view.top, height := view.height }

/-- Rows on the page beyond each edge, so that fast scrolling does not show a gap. -/
def spare : Nat := 12

/-- The rows to put on the page, out of `count`. Those in `always` are on it wherever they stand. -/
def rows (reel : Reel) (rowHeight count : Nat) (always : List Nat := []) : Array Nat :=
  let at_ (y : Float) : Nat := (y / rowHeight.toFloat).floor.toUInt64.toNat
  let first := min count (at_ reel.top - spare)
  let stop := min count (at_ (reel.top + reel.height) + 1 + spare)
  let others := (always.filter fun row => row < count && !(first ≤ row && row < stop)).eraseDups.mergeSort
  (others.filter (· < first)).toArray ++ Array.range' first (stop - first) ++ others.filter (stop ≤ ·)

/-- How high a row is, in pixels. A finger needs more room than the pointer of a mouse, which gets the `usual` height. -/
def rowHeight (usual : Nat) (isTouch : Bool) : Nat := if isTouch then max 40 usual else usual

variable {μ : Type}

open Html Attribute

/-- Says how far down the list a row stands. -/
def place (rowHeight row : Nat) : Attribute μ := .style "top" s!"{rowHeight * row}px"

/-- Holds the rows, each of which has its `place`. -/
def holder (rowHeight count : Nat) (rows : Array (Html μ)) : Html μ :=
  div #[cls "reel", .style "--row" s!"{rowHeight}px", .style "height" s!"{rowHeight * count}px"] rows

/-- Tells how much of the list is in view, whenever that changes. For the element that scrolls. -/
def watch (tell : View → μ) : Array (Attribute μ) := #[onView .scroll tell, onView .resize tell]

end Reel

end Web
