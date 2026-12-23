import Mf.Specifications

/-!
# Filling a contour (§460–§468)

The boundary of a filled region follows the lines between pixels that are closest to the curve. A curve that goes exactly
through the centre of a pixel counts as if it were a little further up and still less further to the right.
-/

namespace Mf

open Tex

private def correction (table : Array Int32) (octant : Int32) : Int32 := table.getD (octant - 1).toNatClampNeg 0

/-- §462. 1 for octants where the infinitely small shift makes the skewed x coordinate smaller, and otherwise 0. -/
def xyCorr (octant : Int32) : Int32 := correction #[0, 1, 0, 1, 1, 0, 1, 0] octant
/-- §462. The same for the y coordinate. -/
def yCorr (octant : Int32) : Int32 := correction #[0, 0, 1, 1, 0, 1, 0, 1] octant
/-- §462. The same for the skewed x coordinate, compared with the original one. -/
private def zCorr (octant : Int32) : Int32 := correction #[0, 0, 1, 1, 1, 1, 0, 0] octant

/-- §464. A corner between pixels, in the coordinates of an octant, where the step to the right that belongs to the end of a row
may be missing. -/
structure Corner where
  m : Int32
  n : Int32
  /-- 1 if the path has already gone one step to the right. -/
  d : Int32

/-- §463. The corner closest to the point `(x, y)`. -/
def endRound (x y octant : Int32) : Corner :=
  let y := y + halfUnit - yCorr octant
  let x := x + y - (xyCorr octant - zCorr octant)
  let m := floorUnscaled x
  let n := floorUnscaled y
  { m, n, d := if x - unity * m >= y - unity * n + zCorr octant then 1 else 0 }

/-- §466. The boundary at the end of the octant that begins at `p`. -/
partial def endOfOctant (p : Pointer) : Proc Pointer := proc do
  if (← rightType p) == endpoint then return p else endOfOctant (← link p)

/-- §468, §512. Makes the moves for the curve from `r` to the next knot, if a point of the pen that is at `(u, v)` goes along it. -/
def curveMoves (octant r u v : Int32) : Proc Unit := proc do
  let s ← link r
  let v := v + halfUnit
  makeMoves ((← xCoord r) + u) ((← rightX r) + u) ((← leftX s) + u) ((← xCoord s) + u)
    ((← yCoord r) + v) ((← rightY r) + v) ((← leftY s) + v) ((← yCoord s) + v) (xyCorr octant) (yCorr octant)

/-- §465. Fills the region inside the cycle specification `h` in `curEdges`, and frees `h`. -/
partial def fillSpec (h : Pointer) : Proc Unit := proc do
  if (← tracingEdges.get) > 0 then beginEdgeTracing
  octants h
  tossKnotList h
  if (← tracingEdges.get) > 0 then endEdgeTracing
where
  octants (p : Pointer) : Proc Unit := proc do
    let octant ← leftOctant p
    let q ← endOfOctant p
    if q != p then
      let start := endRound (← xCoord p) (← yCoord p) octant
      let stop := endRound (← xCoord q) (← yCoord q) octant
      if stop.n - start.n >= (← config (·.moveSize)) then overflow "move table size" (← config (·.moveSize))
      move.set 0 start.d
      movePtr.set 0
      curves octant q p
      let last ← movePtr.get
      move.modify last (· - stop.d)
      if (← smoothing.get) > 0 then smoothMoves 0 last
      moveToEdges octant start.m start.n stop.m stop.n
    let next ← link q
    if next != h then octants next
  curves (octant q r : Int32) : Proc Unit := proc do
    if r != q then
      curveMoves octant r 0 0
      curves octant q (← link r)

end Mf
