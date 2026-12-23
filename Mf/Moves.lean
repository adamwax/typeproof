import Mf.Functions

/-!
# Discrete moves (§303–§322)

A curve that goes only up and to the right becomes a sequence of unit steps. The entry `move k` is the number of steps to the
right, plus 1 except for the first `k`, that come before step `k + 1` upwards.
-/

namespace Mf

open Tex

/-- §315 -/
private def moveUp (n : Int32) : Proc Unit := proc do
  for _ in upTo 1 n do
    movePtr.incr
    move.set (← movePtr.get) 1

/-- §319 -/
private def moveRightThenUp : Proc Unit := proc do
  let k ← movePtr.get
  move.modify k (· + 1)
  move.set (k + 1) 1
  movePtr.set (k + 1)

/-- §320 -/
private def moveUpThenRight : Proc Unit := proc do
  movePtr.incr
  move.set (← movePtr.get) 2

/-- §317, §318. Finds out by bisection which of the last two steps comes first. -/
private partial def lastTwoMoves (xi eta l x1 x2 x3 r y1 y2 y3 s : Int32) : Proc Unit := proc do
  if l == 30 then
    if abVsCd (x1 + x2 + x3) (s - eta) (y1 + y2 + y3) (r - xi) - xi >= 0 then moveRightThenUp else moveUpThenRight
  else
    let x2a := half (x2 + x3 + xi)
    let x2b := half (x1 + x2 + xi)
    let xm := half (x2b + x2a + xi)
    let t := x1 + x2b + xm
    let r := r + r - xi
    let y2a := half (y2 + y3 + eta)
    let y2b := half (y1 + y2 + eta)
    let ym := half (y2b + y2a + eta)
    let u := y1 + y2b + ym
    let s := s + s - eta
    if t < r then
      if u < s then lastTwoMoves xi eta (l + 1) xm x2a x3 (r - t) ym y2a y3 (s - u) else moveUpThenRight
    else if u < s then moveRightThenUp
    else lastTwoMoves xi eta (l + 1) x1 x2b xm r y1 y2b ym s

/-- §314. Makes `m` steps to the right and `n` steps up, on a curve whose control points are `x1`, `x2`, `x3` and `y1`, `y2`,
`y3` apart. It starts `r` and `s` after a line of the grid, whose lines are 2ˡ apart. -/
private partial def moves (xi eta l x1 x2 x3 r m y1 y2 y3 s n : Int32) : Proc Unit := proc do
  if m == 0 then moveUp n
  else if n == 0 then move.modify (← movePtr.get) (· + m)
  else if m + n == 2 then lastTwoMoves xi eta l x1 x2 x3 (twoToThe l - r) y1 y2 y3 (twoToThe l - s)
  else
    let l := l + 1
    let size := twoToThe l
    let x2a := half (x2 + x3 + xi)
    let x2b := half (x1 + x2 + xi)
    let xm := half (x2b + x2a + xi)
    let r := r + r + xi
    let t := x1 + x2b + xm + r
    let mFirst := t / size
    let y2a := half (y2 + y3 + eta)
    let y2b := half (y1 + y2 + eta)
    let ym := half (y2b + y2a + eta)
    let s := s + s + eta
    let u := y1 + y2b + ym + s
    let nFirst := u / size
    moves xi eta l x1 x2b xm r mFirst y1 y2b ym s nFirst
    moves xi eta l xm x2a x3 (t % size) (m - mFirst) ym y2a y3 (u % size) (n - nFirst)

/-- §311. Appends the steps of a curve that is increasing in x and y. The corrections are 0 or 1, and shift the curve by an
infinitely small amount, so that it never goes through a corner exactly. -/
def makeMoves (xx0 xx1 xx2 xx3 yy0 yy1 yy2 yy3 : Scaled) (xiCorr etaCorr : Int32) : Proc Unit := proc do
  if xx3 < xx0 || yy3 < yy0 then confusion "m"
  let r := fraction (xx0 - xiCorr)
  let s := fraction (yy0 - etaCorr)
  let m := (xx3 - xx0 + r) / unity
  let n := (yy3 - yy0 + s) / unity
  if xx3 - xx0 >= fractionOne || yy3 - yy0 >= fractionOne then
    let x (d : Scaled) := half (d + xiCorr)
    let y (d : Scaled) := half (d + etaCorr)
    moves xiCorr etaCorr 15 (x (xx1 - xx0)) (x (xx2 - xx1)) (x (xx3 - xx2)) (x r) m
      (y (yy1 - yy0)) (y (yy2 - yy1)) (y (yy3 - yy2)) (y s) n
  else moves xiCorr etaCorr 16 (xx1 - xx0) (xx2 - xx1) (xx3 - xx2) r m (yy1 - yy0) (yy2 - yy1) (yy3 - yy2) s n
where
  fraction (x : Scaled) : Scaled := ⟨x.toUInt32 &&& 0xFFFF⟩

/-- §321. Makes the steps from `b` to `t` smoother, without changing where they start and end. -/
partial def smoothMoves (b t : Int32) : Proc Unit := proc do
  if t - b >= 3 then smooth (b + 2) (← move.get b) (← move.get (b + 1))
where
  /-- The numbers are what `move (k - 2)` and `move (k - 1)` were at first. -/
  smooth (k aaa aa : Int32) : Proc Unit := proc do
    let a ← move.get k
    if a > aa + 1 && aaa >= aa && a >= (← move.get (k + 1)) then
      move.modify (k - 1) (· + 1)
      move.set k (a - 1)
    else if a < aa - 1 && aaa <= aa && a <= (← move.get (k + 1)) then
      move.modify (k - 1) (· - 1)
      move.set k (a + 1)
    if k + 1 != t then smooth (k + 1) aa a

end Mf
