import Web.Effect
import Web.Html

/-! One finger on some text: a tap, several taps in a row, or a rest that starts to select. Scrolling is left to the browser. -/

namespace Web

/-- What the fingers on some text do. -/
inductive Touching where
  | down (fingers : Array Finger)
  | move (fingers : Array Finger)
  | up (fingers : Array Finger)
  /-- The browser has taken them over. -/
  | away
deriving Repr, Inhabited

/-- What is known of the last finger that came down. -/
structure Fingertip where
  place : Finger := default
  /-- Whether it is still where it came down. -/
  isResting : Bool := false
  /-- Whether it has rested long enough to select, and is still there. -/
  isHolding : Bool := false
  /-- How often it has tapped by now, each time close to the last one. -/
  taps : Nat := 0
deriving Repr, Inhabited

namespace Fingertip

/-- How far a finger can move, in pixels, and still rest. -/
private def steadiness : Float := 10

/-- How far the next tap can be from the last one, in pixels, to count as one more of them. -/
private def tapRange : Float := 30

/-- How long a finger has to rest before it selects, in milliseconds. -/
private def restTime : Nat := 450

/-- How soon the next tap has to follow. -/
private def tapPause : Nat := 350

private def isNear (tip : Fingertip) (finger : Finger) (range : Float) : Bool :=
  (finger.x - tip.place.x).abs + (finger.y - tip.place.y).abs ≤ range

/-- Whether a finger is down that has not begun to scroll. -/
def isDown (tip : Fingertip) : Bool := tip.isResting || tip.isHolding

/-- Whether something follows from where these fingers have moved. While the browser scrolls, it still tells about each move. -/
def heeds (tip : Fingertip) (fingers : Array Finger) : Bool :=
  tip.isHolding || tip.isResting && fingers.any (!tip.isNear · steadiness)

/-- Follows the fingers. The alarm comes when one has rested, and when no other tap has followed. While one selects, the
browser does nothing with it. -/
def follow (touching : Touching) : Act Fingertip Unit := do
  let tip ← get
  match touching with
  | .down #[finger] =>
    set { place := finger, isResting := true, taps := if tip.isNear finger tapRange then tip.taps else 0 : Fingertip }
    cause (.setAlarm .finger restTime)
  | .up _ =>
    if tip.isHolding then cause .preventDefault
    set { tip with isResting := false, isHolding := false, taps := if tip.isResting then tip.taps + 1 else 0 }
    cause (.setAlarm .finger tapPause)
  | .down _ | .move _ =>
    if tip.isHolding then cause .preventDefault
    else
      set { tip with isResting := false, taps := 0 }
      cause (.stopAlarm .finger)
  | .away =>
    set { place := tip.place : Fingertip }
    cause (.stopAlarm .finger)

/-- The alarm has come. Tells whether the finger has rested since it came down. -/
def rested : Act Fingertip Bool := do
  let tip ← get
  set { tip with isResting := false, isHolding := tip.isHolding || tip.isResting, taps := 0 }
  return tip.isResting

/-- How many clicks in a row a press is. Browsers do not count taps. -/
def clicks (tip : Fingertip) (pointer : Pointer) : Nat := if tip.taps = 0 then pointer.clicks else tip.taps

variable {μ : Type}

/-- Tells what the fingers do on an element, unless nothing follows from it. -/
def watch (heeds : Array Finger → Bool) (tell : Touching → μ) : Array (Attribute μ) :=
  let on (kind : EventKind) (touching : Array Finger → Option Touching) : Attribute μ :=
    .on kind fun
      | .touch fingers => (touching fingers).map tell
      | _ => none
  #[on .touchStart (some ∘ .down), on .touchMove fun fingers => if heeds fingers then some (.move fingers) else none,
    on .touchEnd (some ∘ .up), on .touchCancel fun _ => some .away]

end Fingertip

end Web
