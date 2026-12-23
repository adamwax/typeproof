import Ps.Stroke
import Svg.Scene

/-!
# The area of a drawing

An option of Inkscape cuts a page to what is drawn on it. That is all that lines and areas cover, also where they are clear, but not
what is cut off.
-/

namespace Svg

open Pdf (Matrix Path Pen Rectangle)

namespace Area

/-- An area, if there is one. -/
abbrev Area := Option Rectangle

def union (one other : Area) : Area :=
  match one, other with
  | some r, some s => some {
      left := min r.left s.left, low := min r.low s.low, right := max r.right s.right, high := max r.high s.high }
  | none, area | area, none => area

def intersection (one other : Area) : Area := do
  let common := (← one).intersect (← other)
  if common.left ≤ common.right && common.low ≤ common.high then common else none

/-- Whether a rectangle is inside an area. -/
def holds (area : Area) (r : Rectangle) : Bool :=
  area.any fun area => area.left ≤ r.left && area.low ≤ r.low && r.right ≤ area.right && r.high ≤ area.high

/-- The lowest and the highest value of a curve between two points, in one of its coordinates. -/
private def reach (p₀ p₁ p₂ p₃ : Float) : Float × Float :=
  let low := min p₀ p₃
  let high := max p₀ p₃
  if low ≤ min p₁ p₂ && max p₁ p₂ ≤ high then (low, high)
  else
    /- Where its slope a t² + 2 b t + c is 0. -/
    let a := p₃ - 3 * p₂ + 3 * p₁ - p₀
    let b := p₂ - 2 * p₁ + p₀
    let c := p₁ - p₀
    let root := (b * b - a * c).sqrt
    /- One of the two quotients can have a 0 below it, and then the other is right. -/
    [(-b - root) / a, (-b + root) / a, -c / (b + root), -c / (b - root)].foldl (init := (low, high)) fun (low, high) t =>
      if 0 < t && t < 1 then
        let u := 1 - t
        let value := u * u * u * p₀ + 3 * u * u * t * p₁ + 3 * u * t * t * p₂ + t * t * t * p₃
        (min low value, max high value)
      else (low, high)

/-- The rectangle around a path. -/
def ofPath (path : Path) : Area :=
  (path.foldl (init := (none, 0, 0)) fun (area, x₀, y₀) segment =>
    match segment with
    | .move x y | .line x y => (union area (some { left := x, low := y, right := x, high := y }), x, y)
    | .curve x₁ y₁ x₂ y₂ x y =>
      let (left, right) := reach x₀ x₁ x₂ x
      let (low, high) := reach y₀ y₁ y₂ y
      (union area (some { left, low, right, high }), x, y)
    | .close => (area, x₀, y₀)).1

end Area

/-- The pen in the terms of PostScript. Viewers disagree about dashes that start before their pattern or after its end, and about an
odd number of dashes and gaps, so there are neither. -/
def strokeOf (pen : Pen) : Ps.Stroke :=
  let dash := if pen.dash.size % 2 == 1 then pen.dash ++ pen.dash else pen.dash
  let period := dash.foldl (· + ·) 0
  { width := pen.width
    cap := match pen.cap with | .butt => 0 | .round => 1 | .square => 2
    join := match pen.join with | .miter => 0 | .round => 1 | .bevel => 2
    miterLimit := pen.miterLimit
    dash
    dashPhase := if period > 0 then pen.dashPhase - period * (pen.dashPhase / period).floor else 0 }

namespace Area

/-- What a pen covers along a path. Its curves become lines that are no further from them than `tolerance`. Very many dashes count
like the whole line. -/
def covered (path : Path) (pen : Pen) (tolerance : Float) : Option Path := do
  let inverse ← pen.nib.inverse?
  let stroke := strokeOf pen
  let tracks := Ps.tracksOf ((Ps.flattened path (·.near tolerance)).transform inverse)
  let length := tracks.foldl (init := 0) fun sum track => sum + track.length
  let isWhole := stroke.dash.isEmpty || length / stroke.dash.foldl (· + ·) 0 > 10000
  let tracks := if isWhole then tracks else tracks.flatMap (·.dashed stroke.dash stroke.dashPhase)
  let area : Path := tracks.foldl (init := #[]) fun area track => track.covered (pen.width / 2) stroke area
  return area.transform pen.nib

/-- The rectangle around what a pen covers along a path. -/
private def ofLine (path : Path) (pen : Pen) : Area := (covered path pen 0.01).bind ofPath

/-- A rectangle that a pen can't leave along a path. It takes less work to find. -/
private def generous (area : Rectangle) (pen : Pen) : Rectangle :=
  let { a, b, c, d, .. } := pen.nib
  let reach := pen.width / 2 * max 1.5 pen.miterLimit * (a.abs + b.abs + c.abs + d.abs)
  { left := area.left - reach, low := area.low - reach, right := area.right + reach, high := area.high + reach }

/-- The rectangle around the areas that items paint, without what pens add, after `matrix` has moved them. -/
partial def inside (matrix : Matrix) (items : Array Item) : Area :=
  items.foldl (init := none) fun area item => union area <| match item with
    | .shape path _ _ _ => ofPath (path.transform matrix)
    | .word _ _ _ ink _ => some (ink.transform matrix)
    | .picture _ place _ => some (({ left := 0, low := 0, right := 1, high := 1 } : Rectangle).transform (place * matrix))
    | .text _ items | .blended _ _ items | .clipped _ _ items | .masked _ _ items => inside matrix items

/-- Adds an item to an area. If that doesn't have to be exact, there can be too much room for pens. -/
private partial def with_ (isExact : Bool) (area : Area) (item : Item) : Area :=
  let all (isExact : Bool) (items : Array Item) : Area := items.foldl (with_ isExact) none
  let cut (frame : Area) (items : Array Item) : Area :=
    let most := intersection frame (all false items)
    if !isExact then union area most else if most.all (holds area) then area else union area (intersection frame (all true items))
  match item with
  | .shape path _ _ line? =>
    match ofPath path, line? with
    | some own, some (pen, _) =>
      let most := generous own pen
      if holds area most then area else union (union area own) (if isExact then ofLine path pen else some most)
    | own, _ => union area own
  | .word _ _ _ ink _ => union area ink
  | .picture _ place _ => union area (({ left := 0, low := 0, right := 1, high := 1 } : Rectangle).transform place)
  | .text _ items | .blended _ _ items => items.foldl (with_ isExact) area
  | .clipped path _ items => cut (ofPath path) items
  | .masked _ mask items => cut (all isExact mask) items

/-- The rectangle around some items. -/
def ofItems (items : Array Item) : Area := items.foldl (with_ true) none

/-- A rectangle that some items don't leave. It takes less work to find. -/
def bound (items : Array Item) : Area := items.foldl (with_ false) none

end Area

end Svg
