import Svg.Values

/-!
# Paths

What the attribute `d` draws, and the paths of rectangles, circles and the other simple shapes.
-/

namespace Svg

open Pdf (Matrix Path)
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- A path that is being drawn. -/
private structure Trace where
  path : Path := #[]
  /-- Where the pen is, and where its line started. -/
  x : Float := 0
  y : Float := 0
  startX : Float := 0
  startY : Float := 0
  /-- The last control point of a curve just drawn, which a smooth curve goes on from. The first is for cubic curves, and the
  second for quadratic ones. -/
  cubic? : Option (Float × Float) := none
  quadratic? : Option (Float × Float) := none

namespace Trace

private def moveTo (x y : Float) (trace : Trace) : Trace :=
  { path := trace.path.push (.move x y), x, y, startX := x, startY := y }

/-- Adds a piece. After a closed line, a new one starts where that did. -/
private def add (piece : Pdf.Segment) (x y : Float) (trace : Trace) : Trace :=
  let path := if trace.path.back? == some .close then trace.path.push (.move trace.x trace.y) else trace.path
  { trace with path := path.push piece, x, y, cubic? := none, quadratic? := none }

private def lineTo (x y : Float) (trace : Trace) : Trace := trace.add (.line x y) x y

private def curveTo (x₁ y₁ x₂ y₂ x y : Float) (trace : Trace) : Trace :=
  { trace.add (.curve x₁ y₁ x₂ y₂ x y) x y with cubic? := some (x₂, y₂) }

/-- A curve with one control point is one with two that are two thirds of the way to it. -/
private def bendTo (x₁ y₁ x y : Float) (trace : Trace) : Trace :=
  let near (point : Float) (control : Float) : Float := point + (control - point) * 2 / 3
  { trace.add (.curve (near trace.x x₁) (near trace.y y₁) (near x x₁) (near y y₁) x y) x y with quadratic? := some (x₁, y₁) }

/-- Where the control point of a smooth curve is: opposite the last one. -/
private def mirrored (last? : Option (Float × Float)) (trace : Trace) : Float × Float :=
  last?.elim (trace.x, trace.y) fun (x, y) => (2 * trace.x - x, 2 * trace.y - y)

private def close (trace : Trace) : Trace :=
  { path := trace.path.push .close, x := trace.startX, y := trace.startY, startX := trace.startX, startY := trace.startY }

/-- Goes to a point along an ellipse whose axes are turned by an angle in degrees. Of the four ways to do so, one is the longer way
around or not, and runs clockwise or not. -/
private def arcTo (across down angle : Float) (isLong isClockwise : Bool) (x y : Float) (trace : Trace) : Trace :=
  if across == 0 || down == 0 then trace.lineTo x y
  else if x == trace.x && y == trace.y then trace
  else
    let turn := rotation angle
    let back := rotation (-angle)
    /- In a space where the axes are upright and the middle between both points is the origin, one point is this and the other is
    opposite. -/
    let halfX := (trace.x - x) / 2
    let halfY := (trace.y - y) / 2
    let (px, py) := (back.applyX halfX halfY, back.applyY halfX halfY)
    /- An ellipse that is too small to reach both points grows. -/
    let least := (px / across) * (px / across) + (py / down) * (py / down)
    let growth := if least > 1 then least.sqrt else 1
    let (across, down) := (across.abs * growth, down.abs * growth)
    /- Where the points are on a circle of size 1, and how far its middle is from the line between them. -/
    let (ux, uy) := (px / across, py / down)
    let half := ux * ux + uy * uy
    let away := (max 0 (1 / half - 1)).sqrt * if isLong == isClockwise then -1 else 1
    let (mx, my) := (uy * away, -ux * away)
    let first := Float.atan2 (uy - my) (ux - mx)
    let last := Float.atan2 (-uy - my) (-ux - mx)
    let whole := 6.283185307179586
    let sweep := last - first
    let sweep := if isClockwise && sweep < 0 then sweep + whole else if !isClockwise && sweep > 0 then sweep - whole else sweep
    let pieces := max 1 (sweep.abs / (whole / 4) - 1e-9).ceil.toUInt64.toNat
    let step := sweep / pieces.toFloat
    let reach := 4 / 3 * (step / 4).tan
    let place : Matrix := .translate mx my * .scale across down * turn * .translate ((trace.x + x) / 2) ((trace.y + y) / 2)
    let point (u v : Float) : Float × Float := (place.applyX u v, place.applyY u v)
    pieces.fold (init := trace) fun index _ trace =>
      let from_ := first + step * index.toFloat
      let to := from_ + step
      let (x₁, y₁) := point (from_.cos - reach * from_.sin) (from_.sin + reach * from_.cos)
      let (x₂, y₂) := point (to.cos + reach * to.sin) (to.sin - reach * to.cos)
      let (x₃, y₃) := if index + 1 == pieces then (x, y) else point to.cos to.sin
      trace.add (.curve x₁ y₁ x₂ y₂ x₃ y₃) x₃ y₃

end Trace

/-! ## Path data -/

/-- A 0 or 1, which needs no space after it. -/
private def flag : Parser Bool :=
  (skipChar '1' *> pure true <|> skipChar '0' *> pure false) <* separator

/-- Reads what a command needs, and does it. -/
private def draw (command : Char) (trace : Trace) : Parser Trace := do
  let isRelative := command.isLower
  let next := number <* separator
  let point : Parser (Float × Float) := do
    let x ← next
    let y ← next
    return if isRelative then (trace.x + x, trace.y + y) else (x, y)
  match command.toUpper with
  | 'M' => let (x, y) ← point; return trace.moveTo x y
  | 'L' => let (x, y) ← point; return trace.lineTo x y
  | 'H' => let x ← next; return trace.lineTo (if isRelative then trace.x + x else x) trace.y
  | 'V' => let y ← next; return trace.lineTo trace.x (if isRelative then trace.y + y else y)
  | 'C' =>
    let (x₁, y₁) ← point
    let (x₂, y₂) ← point
    let (x, y) ← point
    return trace.curveTo x₁ y₁ x₂ y₂ x y
  | 'S' =>
    let (x₁, y₁) := trace.mirrored trace.cubic?
    let (x₂, y₂) ← point
    let (x, y) ← point
    return trace.curveTo x₁ y₁ x₂ y₂ x y
  | 'Q' =>
    let (x₁, y₁) ← point
    let (x, y) ← point
    return trace.bendTo x₁ y₁ x y
  | 'T' =>
    let (x₁, y₁) := trace.mirrored trace.quadratic?
    let (x, y) ← point
    return trace.bendTo x₁ y₁ x y
  | 'A' =>
    let across ← next
    let down ← next
    let angle ← next
    let isLong ← flag
    let isClockwise ← flag
    let (x, y) ← point
    return trace.arcTo across down angle isLong isClockwise x y
  | _ => fail "an unknown command"

/-- Draws until the data end or make no sense. `last` is the command that goes on if there are only numbers. -/
private partial def drawAll (last : Char) (trace : Trace) : Parser Trace := do
  ws
  let some c ← peek? | return trace
  if c == 'Z' || c == 'z' then skip *> drawAll '?' trace.close
  else
    let command ← if c.isAlpha then skip *> pure c else pure last
    if trace.path.isEmpty && command.toUpper != 'M' then return trace
    match ← optional (attempt (ws *> draw command trace)) with
    | none => return trace
    /- More points after the first are for lines. -/
    | some trace => drawAll (if command == 'M' then 'L' else if command == 'm' then 'l' else command) trace

/-- The path that the attribute `d` describes. A mistake in it ends the path. -/
def pathOf (data : String) : Path :=
  ((drawAll '?' {}).run data).toOption.elim #[] (·.path)

/-! ## Shapes -/

def ellipse (x y across down : Float) : Path :=
  if across ≤ 0 || down ≤ 0 then #[] else (Path.circle 0 0 1).transform (.scale across down * .translate x y)

/-- A rectangle whose corners are quarters of an ellipse. -/
def rectangle (x y width height across down : Float) : Path :=
  if width ≤ 0 || height ≤ 0 then #[]
  else
    let across := min across (width / 2)
    let down := min down (height / 2)
    if across ≤ 0 || down ≤ 0 then ({ left := x, low := y, right := x + width, high := y + height } : Pdf.Rectangle).path
    else
      let (right, bottom) := (x + width, y + height)
      let trace : Trace := {}
      (trace.moveTo (x + across) y |>.lineTo (right - across) y |>.arcTo across down 0 false true right (y + down)
        |>.lineTo right (bottom - down) |>.arcTo across down 0 false true (right - across) bottom
        |>.lineTo (x + across) bottom |>.arcTo across down 0 false true x (bottom - down)
        |>.lineTo x (y + down) |>.arcTo across down 0 false true (x + across) y).path.push .close

/-- Lines through points. -/
def polyline (coordinates : Array Float) (isClosed : Bool) : Path :=
  let path := (Array.range (coordinates.size / 2)).map fun index =>
    let (x, y) := (coordinates[2 * index]!, coordinates[2 * index + 1]!)
    if index == 0 then .move x y else .line x y
  if isClosed && !path.isEmpty then path.push .close else path

end Svg
