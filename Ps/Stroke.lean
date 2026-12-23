import Ps.Operators.Path

/-! The area that a pen covers along a path. It is made of pieces that all turn the same way, so that together they cover what
the pen does. -/

namespace Ps

open Pdf (Matrix Path)

abbrev Point := Float × Float

/-- A run of straight lines. -/
structure Track where
  points : Array Point := #[]
  isClosed : Bool := false
deriving Inhabited

/-- The subpaths of a path without curves. -/
def tracksOf (path : Path) : Array Track := Id.run do
  let mut tracks := #[]
  let mut points : Array Point := #[]
  for segment in path do
    match segment with
    | .move x y =>
      if points.size > 1 then tracks := tracks.push { points }
      points := #[(x, y)]
    | .line x y | .curve _ _ _ _ x y => points := points.push (x, y)
    | .close =>
      if !points.isEmpty then tracks := tracks.push { points, isClosed := true }
      points := points.extract 0 1
  return if points.size > 1 then tracks.push { points } else tracks

/-- Goes from one point some way in a direction. -/
@[inline] def Point.go (point direction : Point) (length : Float) : Point :=
  (point.1 + direction.1 * length, point.2 + direction.2 * length)

def Point.distance (p q : Point) : Float := ((q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2)).sqrt

/-- The direction from one point to another that is not in the same place. -/
def Point.direction (p q : Point) : Point :=
  let length := p.distance q
  ((q.1 - p.1) / length, (q.2 - p.2) / length)

namespace Track

def length (track : Track) : Float :=
  (Array.range track.points.size).foldl (init := 0) fun sum index =>
    match track.points[index]?, track.points[index + 1]? with
    | some p, some q => sum + p.distance q
    | _, _ => sum

/-- Leaves out points that lie where the one before them does. -/
def distinct (track : Track) : Track :=
  let points := track.points.foldl (init := #[]) fun points point => if points.back? == some point then points else points.push point
  { track with points := if track.isClosed && points.size > 1 && points.back? == points[0]? then points.pop else points }

/-- Cuts a track into dashes. -/
def dashed (track : Track) (dash : Array Float) (phase : Float) : Array Track := Id.run do
  let points := if track.isClosed then track.points ++ track.points.extract 0 1 else track.points
  let step (index : Nat) : Float := dash.getD (index % dash.size) 1
  let around := dash.foldl (· + ·) 0 * 2
  let mut before := phase - around * (phase / around).floor
  let mut index := 0
  while before ≥ step index && index < 2 * dash.size do
    before := before - step index
    index := index + 1
  /- How far the dash or the gap still goes. -/
  let mut left := step index - before
  let mut dashes := #[]
  let mut current := if index % 2 == 0 then points.extract 0 1 else #[]
  for place in [1:points.size] do
    let p := points.getD (place - 1) (0, 0)
    let q := points.getD place (0, 0)
    let whole := p.distance q
    if whole > 0 then
      let direction := p.direction q
      let mut position := 0.0
      while whole - position > left do
        position := position + left
        let point := p.go direction position
        if index % 2 == 0 then
          dashes := dashes.push { points := current.push point }
          current := #[]
        else current := #[point]
        index := index + 1
        left := step index
      left := left - (whole - position)
      if index % 2 == 0 then current := current.push q
  return if current.size > 1 then dashes.push { points := current } else dashes

/-- What a pen covers that reaches so far to both sides of a track. -/
def covered (track : Track) (reach : Float) (pen : Stroke) (area : Path) : Path := Id.run do
  let { points, isClosed } := track.distinct
  let dot (point : Point) (area : Path) : Path := area ++ Path.circle point.1 point.2 reach
  let shape (corners : List Point) (area : Path) : Path :=
    match corners with
    | [] => area
    | first :: rest => (rest.foldl (init := area.push (.move first.1 first.2)) fun area corner => area.push (.line corner.1 corner.2)).push .close
  let turned (direction : Point) : Point := (-direction.2, direction.1)
  let block (p q direction : Point) (area : Path) : Path :=
    let side := turned direction
    shape [p.go side (-reach), q.go side (-reach), q.go side reach, p.go side reach] area
  let corner (point before after : Point) (area : Path) : Path :=
    if pen.join == 1 then dot point area
    else
      let cross := before.1 * after.2 - before.2 * after.1
      let cosine := before.1 * after.1 + before.2 * after.2
      if cross == 0 && cosine > 0 then area
      else
        let first := point.go (turned before) (if cross > 0 then -reach else reach)
        let last := point.go (turned after) (if cross > 0 then -reach else reach)
        let (first, last) := if cross > 0 then (first, last) else (last, first)
        if pen.join == 0 && 2 ≤ pen.miterLimit * pen.miterLimit * (1 + cosine) then
          let middle : Point := (first.1 + last.1 - 2 * point.1, first.2 + last.2 - 2 * point.2)
          shape [point, first, point.go middle (1 / (1 + cosine)), last] area
        else shape [point, first, last] area
  let cap (point outwards : Point) (area : Path) : Path :=
    match pen.cap with
    | 1 => dot point area
    | 2 => block point (point.go outwards reach) outwards area
    | _ => area
  let some first := points[0]? | return area
  if points.size == 1 then
    return match pen.cap with
      | 1 => dot first area
      | 2 => block (first.go (1, 0) (-reach)) (first.go (1, 0) reach) (1, 0) area
      | _ => area
  let mut area := area
  let at_ (index : Nat) : Point := points.getD (index % points.size) first
  for index in [0:if isClosed then points.size else points.size - 1] do
    let p := at_ index
    let q := at_ (index + 1)
    let direction := p.direction q
    area := block p q direction area
    if isClosed || index + 2 < points.size then area := corner q direction (q.direction (at_ (index + 2))) area
    if !isClosed then
      if index == 0 then area := cap p (-direction.1, -direction.2) area
      if index + 2 == points.size then area := cap q direction area
  return area

end Track

/-- Puts the area that the pen covers in the place of the path. -/
def outlineStroke : M Unit := do
  let { path, matrix, stroke, .. } ← graphics
  let some inverse := matrix.inverse? | fail "undefinedresult"
  spend path.size
  let tracks := tracksOf ((flattened path (·.near 0.5)).transform inverse)
  let tracks ←
    if stroke.dash.isEmpty then pure tracks
    else
      let perLength := stroke.dash.size.toFloat / stroke.dash.foldl (· + ·) 0
      let dashes := tracks.foldl (init := 0) fun sum track => sum + track.length * perLength + 1
      if dashes > 1000000 then fail "limitcheck"
      spend dashes.toUInt64.toNat
      pure (tracks.flatMap (·.dashed stroke.dash stroke.dashPhase))
  /- The thinnest line there is still covers something. -/
  let reach := max (stroke.width / 2) (0.25 / max matrix.scaleFactor 1e-9)
  let area : Path := tracks.foldl (init := #[]) fun area track => track.covered reach stroke area
  setPath (area.transform matrix)
  checkLength

end Ps
