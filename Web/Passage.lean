import Web.Moves
import Web.Selection

/-! Places in the text of a PDF, and the text between them. -/

namespace Web

/-- A place in the text of a PDF, before one of its characters. -/
structure TextSpot where
  page : Nat
  position : Nat
deriving BEq, Repr, Inhabited

def TextSpot.isBefore (spot other : TextSpot) : Bool :=
  spot.page < other.page || (spot.page == other.page && spot.position < other.position)

/-- The text from one place to another, which can be on different pages. -/
structure Passage where
  start : TextSpot
  stop : TextSpot
deriving BEq, Repr, Inhabited

namespace Passage

def isEmpty (passage : Passage) : Bool := passage.start == passage.stop

/-- Whether a place is in it or at one of its ends. -/
def touches (passage : Passage) (spot : TextSpot) : Bool := !spot.isBefore passage.start && !passage.stop.isBefore spot

/-- The shortest passage that has both. -/
def join (passage other : Passage) : Passage := {
  start := if other.start.isBefore passage.start then other.start else passage.start
  stop := if passage.stop.isBefore other.stop then other.stop else passage.stop }

/-- The pages that it is on. -/
def pages (passage : Passage) : List Nat :=
  List.range' passage.start.page (passage.stop.page + 1 - passage.start.page)

/-- Where the part on a page starts and stops. -/
def on (passage : Passage) (page : Nat) (text : PageText) : Nat × Nat :=
  if page < passage.start.page || passage.stop.page < page then (0, 0)
  else (if page == passage.start.page then passage.start.position else 0,
    if page == passage.stop.page then passage.stop.position else text.length)

/-- The same passage after something has moved on a page, unless nothing is left of it. -/
def follow? (passage : Passage) (page : Nat) (moves : Moves) : Option Passage :=
  let move (spot : TextSpot) (to : Nat → Nat) : TextSpot := if spot.page == page then { spot with position := to spot.position } else spot
  let start := move passage.start moves.start
  let stop := move passage.stop moves.stop
  if passage.isEmpty then some { start, stop := start } else if start.isBefore stop then some { start, stop } else none

/-- What the pointer selects at a place. -/
def around (spot : TextSpot) (text : PageText) (grain : Grain) : Passage :=
  let (start, stop) := match grain with
    | .character => (spot.position, spot.position)
    | .word => text.wordAround spot.position
    | .line => text.paragraphAround spot.position
  { start := { spot with position := start }, stop := { spot with position := stop } }

end Passage

end Web
