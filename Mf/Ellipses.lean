import Mf.Pens

/-!
# Elliptical pens (§524–§537)

An ellipse becomes a polygon whose sides have simple directions, so that its envelopes look even. The construction is John
Hobby's.
-/

namespace Mf

open Tex

/-- §530. An ellipse, whose major axis has a direction with this sine and cosine. -/
private structure Ellipse where
  (major minor : Scaled)
  (sin cos : Fraction)

/-- §533. Which class of lines in the direction `(u, v)` touches the ellipse. -/
private def touchingClass (e : Ellipse) (u v : Scaled) : Proc Int32 := proc do
  let length ← pythAdd u v
  let distance ← if e.major == e.minor then pure e.major
    else
      let along ← makeFraction ((← takeFraction u e.cos) + (← takeFraction v e.sin)) length
      let across ← makeFraction ((← takeFraction v e.cos) - (← takeFraction u e.sin)) length
      pythAdd (← takeFraction e.major along) (← takeFraction e.minor across)
  let larger := max (abs u) (abs v)
  let smaller := min (abs u) (abs v)
  let filled ← fillin.get
  let distance ← if filled == 0 then pure distance
    else pure (distance - (← takeFraction filled (← makeFraction (smaller + smaller) length)))
  return max (← takeFraction ((distance + 4) / 8) length) (larger / halfUnit)

/-- §531. Cuts corners of the polygon from `p` on as long as that brings it closer to the ellipse. Returns the last knot that at
most one side comes after. -/
private partial def cutCorners (e : Ellipse) (p : Pointer) : Proc Pointer := proc do
  let q ← link p
  let r ← link q
  let u := (← rightU p) + (← rightU q)
  let v := (← leftV q) + (← leftV r)
  let c := (← rightClass p) + (← rightClass q)
  let steps := min (c - (← touchingClass e u v)) (← leftLength r)
  if steps > 0 then cut p q r u v c steps
  advance (if steps > 0 then p else q)
where
  /-- §532. Removes sides of length 0 from `p` on, and goes on if two sides are left. -/
  advance (p : Pointer) : Proc Pointer := proc do
    let q ← link p
    if q == null then return p
    let r ← link q
    if (← leftLength q) == 0 then
      setLink p r
      setRightClass p (← rightClass q)
      setRightU p (← rightU q)
      freeNode q knotNodeSize
      advance p
    else if r == null then return p
    else if (← leftLength r) == 0 then
      setLink p r
      freeNode q knotNodeSize
      advance r
    else cutCorners e p
  cut (p q r u v c steps : Int32) : Proc Unit := proc do
    let before ← leftLength q
    if steps >= before then
      -- §534
      setRightClass p (c - before)
      setRightU p u
      setLeftV q v
      move q r before
    else
      -- §535
      let s ← getNode knotNodeSize
      setLink p s
      setLink s q
      setXCoord s ((← xCoord q) + steps * (← leftV q))
      setYCoord s ((← yCoord q) - steps * (← rightU p))
      move q r steps
      setLeftV s (← leftV q)
      setRightU s u
      setLeftV q v
      setRightClass s (c - steps)
      setLeftLength s (before - steps)
      setLeftLength q steps
  /-- Moves the corner `q` towards `r`. -/
  move (q r steps : Int32) : Proc Unit := proc do
    setXCoord q ((← xCoord q) - steps * (← leftV r))
    setYCoord q ((← yCoord q) + steps * (← rightU q))
    setLeftLength r ((← leftLength r) - steps)

/-- §530. The number of whole units closest to `x`. -/
@[inline] private def nearest (x : Scaled) : Int32 := (x + halfUnit) / unity

/-- §527. The polygon for an ellipse with these axes, as a path. The angle `theta` is the direction of the major axis. -/
partial def makeEllipse (major minor : Scaled) (theta : Angle) : Proc Pointer := proc do
  let symmetric := major == minor || theta % ninetyDeg == 0
  if symmetric then
    -- §530
    if odd (theta / ninetyDeg) then build { major, minor, sin := fractionOne, cos := 0 } true 0 (nearest major) (nearest minor)
    else build { major, minor, sin := 0, cos := fractionOne } true 0 (nearest minor) (nearest major)
  else
    nSinCos theta
    let sin ← nSin.get
    let cos ← nCos.get
    let gamma ← takeFraction major sin
    let delta ← takeFraction minor cos
    let beta ← pythAdd gamma delta
    let alpha := (← takeFraction (← takeFraction major (← makeFraction gamma beta)) cos)
      - (← takeFraction (← takeFraction minor (← makeFraction delta beta)) sin)
    let gamma ← pythAdd (← takeFraction major cos) (← takeFraction minor sin)
    build { major, minor, sin, cos } false (nearest alpha) (nearest beta) (nearest gamma)
where
  /-- §528, §529. The ellipse reaches up to `beta`, at `alpha` from its centre, and to the right up to `gamma`. -/
  build (e : Ellipse) (symmetric : Bool) (alpha beta gamma : Int32) : Proc Pointer := proc do
    let beta := if beta == 0 then 1 else beta
    let gamma := if gamma == 0 then 1 else gamma
    let alpha := if gamma <= abs alpha then if alpha > 0 then gamma - 1 else 1 - gamma else alpha
    let p ← getNode knotNodeSize
    let q ← getNode knotNodeSize
    let r ← getNode knotNodeSize
    let s ← if symmetric then pure null else getNode knotNodeSize
    setLink p q
    setLink q r
    setLink r s
    let bottom := -beta * halfUnit
    setXCoord p (-alpha * halfUnit)
    setYCoord p bottom
    setXCoord q (gamma * halfUnit)
    setYCoord q bottom
    setXCoord r (gamma * halfUnit)
    setRightU p 0
    setLeftV q (-halfUnit)
    setRightU q halfUnit
    setLeftV r 0
    setRightU r 0
    setRightClass p beta
    setRightClass q gamma
    setRightClass r beta
    setLeftLength q (gamma + alpha)
    if symmetric then
      setYCoord r 0
      setLeftLength r beta
      let last ← cutCorners e p
      complete p (← reflectQuarter p last)
    else
      setYCoord r (-bottom)
      setLeftLength r (beta + beta)
      setXCoord s (alpha * halfUnit)
      setYCoord s (-bottom)
      setLeftV s halfUnit
      setLeftLength s (gamma - alpha)
      complete p (← cutCorners e p)
  /-- §536. Completes the right half of a symmetric ellipse, of which the lower quarter goes from `h` to `p`. Returns the last knot
  of the half before its final horizontal side. -/
  reflectQuarter (h p : Pointer) : Proc Pointer := proc do
    let s ← reflect p h null
    if (← link p) != null then freeNode (← link p) knotNodeSize
    setLink p s
    topOf (-(← yCoord h)) p
  reflect (p q s : Pointer) : Proc Pointer := proc do
    let r ← getNode knotNodeSize
    setLink r s
    setXCoord r (← xCoord q)
    setYCoord r (-(← yCoord q))
    if q == p then return r
    let next ← link q
    if (← yCoord next) == 0 then return r else reflect p next r
  topOf (y p : Int32) : Proc Pointer := proc do
    if (← yCoord p) == y then return p else topOf y (← link p)
  /-- §537. Completes the ellipse, whose right half goes from `h` to `p` and perhaps one more knot, and returns its first knot. -/
  complete (h p : Pointer) : Proc Pointer := proc do
    let q ← link p
    let mut h := h
    if q != null && (← rightU h) == 0 then
      let first := h
      h := ← link h
      freeNode first knotNodeSize
      setXCoord q (-(← xCoord h))
    let last := if q == null then p else q
    oppositeSide h last (← link h) last
    return h
  oppositeSide (h last r p : Pointer) : Proc Unit := proc do
    let s ← getNode knotNodeSize
    setLink p s
    setXCoord s (-(← xCoord r))
    setYCoord s (-(← yCoord r))
    let next ← link r
    if next == last then setLink s h else oppositeSide h last next s

end Mf
