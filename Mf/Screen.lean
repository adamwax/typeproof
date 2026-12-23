import Mf.Edges

/-!
# Online displays (§564–§584)

Nobody looks at a screen while this Metafont runs. A test can have one, and then the transcript says what it would show, as in
`mf.web`.
-/

namespace Mf

open Tex

/-- §564 -/
private def updateScreen : Proc Unit := wlogLn "Calling UPDATESCREEN"

/-- §567. Makes the columns from `left` to `right` white, in the rows from `top` to `bottom`. -/
private def blankRectangle (left right top bottom : Int32) : Proc Unit :=
  wlogLn s!"\nCalling BLANKRECTANGLE({left},{right},{top},{bottom})"

private abbrev white : Int32 := 0
private abbrev black : Int32 := 1

/-- §568. Paints row `r` with the colour `b` first, and another one after each of the `n` columns in `rowTransition`. -/
private def paintRow (r b n : Int32) : Proc Unit := proc do
  wlog s!"Calling PAINTROW({r},{b};"
  for k in upTo 0 n do
    wlog (toString (← rowTransition.get k))
    if k != n then wlog ","
  wlogLn ")"

/-- §575. The part between two edges of a window that fits on a screen of this size. -/
private def clip (start stop : Scaled) (size : Int32) : Int32 × Int32 :=
  let start := if start < 0 then 0 else roundUnscaled start
  let stop := min (roundUnscaled stop) size
  if stop >= start then (start, stop) else if start > size then (stop, stop) else (start, start)

/-- §574. Opens window `k` between the points `(r0, c0)` and `(r1, c1)` of the screen, where the first is `(x, y)` for the user. -/
def openWindow (k : Int32) (r0 c0 r1 c1 x y : Scaled) : Proc Unit := proc do
  let (top, bottom) := clip r0 r1 (← config (·.screenDepth))
  let (left, right) := clip c0 c1 (← config (·.screenWidth))
  windowOpen.set k 1
  windowTime.modify k (· + 1)
  leftCol.set k left
  rightCol.set k right
  topRow.set k top
  botRow.set k bottom
  mWindow.set k (left - roundUnscaled x)
  nWindow.set k (top + roundUnscaled y - 1)
  if ← config (·.hasScreen) then
    blankRectangle left right top bottom
    updateScreen

/-- §577. Shows the pixels of `curEdges` that have a positive weight in window `k`. -/
partial def displayEdges (k : Int32) : Proc Unit := proc do
  let left ← leftCol.get k
  let right ← rightCol.get k
  let top ← topRow.get k
  let bottom ← botRow.get k
  if !(← config (·.hasScreen)) || left >= right || top >= bottom then return
  let h ← curEdges.get
  let isShown := (← lastWindow h) == k && (← lastWindowTime h) == (← windowTime.get k)
  if !isShown then blankRectangle left right top bottom
  let shift := (← mWindow.get k) - (← mOffset h)
  rows isShown shift left right top bottom h (← link h) ((← nWindow.get k) - ((← nMin h) - zeroField))
  updateScreen
  windowTime.modify k (· + 1)
  setLastWindow h k
  setLastWindowTime h (← windowTime.get k)
where
  rows (isShown : Bool) (shift left right top bottom h p r : Int32) : Proc Unit := proc do
    if p == h || r < top then return
    if r < bottom then showRow isShown shift left right p r
    rows isShown shift left right top bottom h (← link p) (r - 1)
  /-- §578 -/
  showRow (isShown : Bool) (shift left right p r : Int32) : Proc Unit := proc do
    if (← unsorted p) > void then sortEdges p
    else if (← unsorted p) == void && isShown then return
    setUnsorted p void
    rowTransition.set 0 left
    columns isShown shift left right r (← sorted p) (-1) 0 0 0 white
  /-- §582, §583. Goes through the edges from `q` on. The weight is `w` to the left of column `m`, and now `ww`. -/
  columns (isShown : Bool) (shift left right r q m w ww n b : Int32) : Proc Unit := proc do
    let last := 8 * (right - shift)
    let d ← if q == (← sentinel) then pure last else info q
    let mm := d / 8 + shift
    let mut n := n
    let mut b := b
    if mm != m && m > left && (w > 0) != (ww > 0) then
      let isFirst := n == 0
      if isFirst then b := if ww > 0 && isShown then white else black
      if !isFirst || ww <= 0 || isShown then n := n + 1
      rowTransition.set n m
    if d >= last then finish isShown right r ww n b
    else columns isShown shift left right r (← link q) mm (if mm != m then ww else w) (ww + d % 8 - zeroW) n b
  /-- §584 -/
  finish (isShown : Bool) (right r ww n b : Int32) : Proc Unit := proc do
    if isShown || ww > 0 then
      rowTransition.set (n + 1) right
      paintRow r (if n > 0 then b else if ww > 0 then black else white) (n + 1)
    else if n > 0 then paintRow r b n

end Mf
