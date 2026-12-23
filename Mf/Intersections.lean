import Mf.Paths

/-!
# Intersection times (§550–§563)

Two curves are divided in half again and again, as long as the boxes around their pieces overlap. The table `bisectStack` has the
pieces of both curves at each level: five numbers for each coordinate, which are the differences between the control points
and the bounds of what they add up to.
-/

namespace Mf

open Tex

/-! ## Pieces (§553, §554) -/

/-- §553. How many numbers belong to a piece of both curves. The pieces are found by their ends. -/
private abbrev intPackets : Int32 := 20
/-- §553. How many numbers belong to a level: two pieces, and five numbers more. -/
private abbrev intIncrement : Int32 := intPackets + intPackets + 5

/-- §553. Where a coordinate of a piece is: the first curve has the coordinates 1 and 2, and the second one 3 and 4. -/
@[inline] private def packet (piece coordinate : Int32) : Int32 := piece - 5 * coordinate

/-- §554. Stores the differences between the control points, and the bounds of the coordinate. -/
private def storePacket (at_ d1 d2 d3 : Int32) : Proc Unit := proc do
  bisectStack.set at_ d1
  bisectStack.set (at_ + 1) d2
  bisectStack.set (at_ + 2) d3
  let two := d1 + d2
  let all := two + d3
  let (least, greatest) :=
    if d1 < 0 then
      if d3 >= 0 then (if d2 < 0 then two else d1, max all 0) else (min all d1, max two 0)
    else if d3 <= 0 then (min all 0, if d2 > 0 then two else d1)
    else (min two 0, max all d1)
  bisectStack.set (at_ + 3) least
  bisectStack.set (at_ + 4) greatest

/-- The sum of the three differences in a packet. -/
@[inline] private def extent (at_ : Int32) : MfM Int32 :=
  return (← bisectStack.get at_) + (← bisectStack.get (at_ + 1)) + (← bisectStack.get (at_ + 2))

/-- §559. Divides one coordinate of a piece into those of the pieces `first` and `second`. -/
private def dividePacket (at_ first second : Int32) : Proc Unit := proc do
  let d1 ← bisectStack.get at_
  let d2 ← bisectStack.get (at_ + 1)
  let d3 ← bisectStack.get (at_ + 2)
  let a := half (d1 + d2)
  let b := half (d3 + d2)
  let middle := half (a + b)
  storePacket first d1 a middle
  storePacket second middle b d3

/-- §556. Whether two pieces may overlap in a coordinate, when the difference of their starts is `d`. -/
@[inline] private def overlaps (d first second : Int32) : MfM Bool := do
  let tolerance ← tol.get
  if d - tolerance > (← bisectStack.get (second + 4)) - (← bisectStack.get (first + 3)) then return false
  return d + tolerance >= (← bisectStack.get (second + 3)) - (← bisectStack.get (first + 4))

/-! ## Two curves (§555–§561) -/

/-- §559. Divides both current pieces, and goes on to the first half of each. -/
private def nextLevel : Proc Unit := proc do
  let top ← bisectPtr.get
  let first ← uv.get
  let second ← xy.get
  let mut k := top
  for v in [← delx.get, ← dely.get, ← tol.get, first, second] do
    bisectStack.set k v
    k := k + 1
  let top := top + intIncrement
  bisectPtr.set top
  curT.modify (2 * ·)
  curTt.modify (2 * ·)
  for coordinate in upTo 1 4 do
    dividePacket (packet (if coordinate <= 2 then first else second) coordinate) (packet (top - intPackets) coordinate)
      (packet top coordinate)
  uv.set (top - intPackets)
  xy.set (top - intPackets)
  delx.modify (2 * ·)
  dely.modify (2 * ·)
  let step ← tolStep.get
  let levels ← threeL.get
  tol.set (2 * ((← tol.get) - levels + step))
  threeL.set (levels + step)

/-- §560, §561. Goes to the next pair of pieces, or returns `false` if there is none. -/
private partial def nextPair : Proc Bool := proc do
  let first ← uv.get
  let second ← xy.get
  if !odd (← curTt.get) then
    curTt.incr
    tol.set ((← tol.get) + (← threeL.get))
    delx.set ((← delx.get) - (← extent (packet second 3)))
    dely.set ((← dely.get) - (← extent (packet second 4)))
    xy.set (second + intPackets)
    return true
  if !odd (← curT.get) then
    curT.incr
    delx.set ((← delx.get) + (← extent (packet first 1)))
    dely.set ((← dely.get) + (← extent (packet first 2)))
    uv.set (first + intPackets)
    curTt.decr
    let second := second - intPackets
    xy.set second
    delx.set ((← delx.get) + (← extent (packet second 3)))
    dely.set ((← dely.get) + (← extent (packet second 4)))
    return true
  curT.modify half
  curTt.modify half
  if (← curT.get) == 0 then return false
  let level := (← bisectPtr.get) - intIncrement
  bisectPtr.set level
  threeL.set ((← threeL.get) - (← tolStep.get))
  delx.set (← bisectStack.get level)
  dely.set (← bisectStack.get (level + 1))
  tol.set (← bisectStack.get (level + 2))
  uv.set (← bisectStack.get (level + 3))
  xy.set (← bisectStack.get (level + 4))
  nextPair

/-- §556. Finds where the curves after `p` and `pp` meet, and puts both times into `curT` and `curTt`, or zeros. -/
private partial def cubicIntersection (p pp : Pointer) : Proc Unit := proc do
  -- §558
  bisectPtr.set intPackets
  store p 0 1
  store p 1 2
  store pp 0 3
  store pp 1 4
  delx.set ((← xCoord p) - (← xCoord pp))
  dely.set ((← yCoord p) - (← yCoord pp))
  tol.set 0
  uv.set intPackets
  xy.set intPackets
  threeL.set 0
  curT.set 1
  curTt.set 1
  search 5000 2
where
  store (p axis coordinate : Int32) : Proc Unit := proc do
    let q ← link p
    storePacket (packet intPackets coordinate) ((← rightCoord axis p) - (← coord axis p))
      ((← leftCoord axis q) - (← rightCoord axis p)) ((← coord axis q) - (← leftCoord axis q))
  search (patience maxT : Int32) : Proc Unit := proc do
    let first ← uv.get
    let second ← xy.get
    if (← overlaps (← delx.get) (packet first 1) (packet second 3)) &&
        (← overlaps (← dely.get) (packet first 2) (packet second 4)) then
      let t ← curT.get
      let mut maxT := maxT
      if t >= maxT then
        if maxT == two then
          curT.set (half (t + 1))
          curTt.set (half ((← curTt.get) + 1))
          return
        maxT := 2 * maxT
        apprT.set t
        apprTt.set (← curTt.get)
      nextLevel
      search patience maxT
    else if patience == 0 then giveUp (← apprT.get) (← apprTt.get)
    else if ← nextPair then search (patience - 1) maxT
  giveUp (t tt : Int32) : Proc Unit := proc do
    if t < unity then giveUp (2 * t) (2 * tt)
    else
      curT.set t
      curTt.set tt

/-! ## Two paths (§562, §563) -/

/-- §563. Makes a path that is a single point a curve. -/
private def closePoint (h : Pointer) : Proc Unit := proc do
  if (← rightType h) == endpoint then
    for axis in upTo 0 1 do
      setRightCoord axis h (← coord axis h)
      setLeftCoord axis h (← coord axis h)
    setRightType h explicitKnot

/-- §562. Finds where the paths `h` and `hh` meet, and puts both times into `curT` and `curTt`, or -1. -/
partial def pathIntersection (h hh : Pointer) : Proc Unit := proc do
  closePoint h
  closePoint hh
  for step in [0, 3] do
    tolStep.set step
    if ← curves h (-unity) then return
  curT.set (-unity)
  curTt.set (-unity)
where
  curves (p n : Int32) : Proc Bool := proc do
    if (← rightType p) != endpoint then
      if ← others p n hh (-unity) then return true
    let next ← link p
    if next == h then return false else curves next (n + unity)
  others (p n pp nn : Int32) : Proc Bool := proc do
    if (← rightType pp) != endpoint then
      cubicIntersection p pp
      if (← curT.get) > 0 then
        curT.modify (· + n)
        curTt.modify (· + nn)
        return true
    let next ← link pp
    if next == hh then return false else others p n next (nn + unity)

end Mf
