import Ps.Stroke
import Svg.Shape

/-!
# Paths for texts

Where the letters of a text stand if it goes along a path.
-/

namespace Svg

open Pdf (Matrix Path)
open Ps (Curve Point)
open Xml (Element)

/-- A path that letters go along. -/
structure Trail where
  name : String := ""
  /-- Its lines and curves. Gaps between them don't count. If the drawing has no such path, there are none. -/
  curves : Array Curve := #[]
  /-- How far the ends of all parts of the curves are from the start of the path. Each curve has the same number of parts. -/
  marks : Array Float := #[]
  /-- How far from its start a text begins that isn't moved. -/
  offset : Float := 0
  /-- Whether the text stands on the other side, and goes the other way. -/
  isTurned : Bool := false
deriving Inhabited

namespace Trail

/-- The parts of a curve are so short that they are almost straight. -/
private def partCount : Nat := 64

def length (trail : Trail) : Float := trail.marks.back?.getD 0

/-- The point where it ends. -/
def stop (trail : Trail) : Point :=
  if trail.isTurned then trail.curves[0]?.elim (0, 0) fun { x₀, y₀, .. } => (x₀, y₀)
  else trail.curves.back?.elim (0, 0) fun { x₃, y₃, .. } => (x₃, y₃)

private def curvesOf (path : Path) : Array Curve :=
  (path.foldl (init := (#[], (0, 0), (0, 0))) fun ((curves, (x₀, y₀), start) : Array Curve × Point × Point) segment =>
    let line (x₃ y₃ : Float) : Curve :=
      { x₀, y₀, x₁ := (2 * x₀ + x₃) / 3, y₁ := (2 * y₀ + y₃) / 3, x₂ := (x₀ + 2 * x₃) / 3, y₂ := (y₀ + 2 * y₃) / 3, x₃, y₃ }
    match segment with
    | .move x y => (curves, (x, y), (x, y))
    | .line x y => (curves.push (line x y), (x, y), start)
    | .curve x₁ y₁ x₂ y₂ x₃ y₃ => (curves.push { x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃ }, (x₃, y₃), start)
    | .close => (curves.push (line start.1 start.2), start, start)).1

def ofPath (path : Path) : Trail :=
  let curves := curvesOf path
  let marks := curves.foldl (init := .emptyWithCapacity (partCount * curves.size)) fun marks curve =>
    (partCount.fold (init := (marks, (curve.x₀, curve.y₀), marks.back?.getD 0)) fun index _ (marks, before, length) =>
      let point : Point := curve.pointAt ((index + 1).toFloat / partCount.toFloat)
      let length := length + Point.distance before point
      (marks.push length, point, length)).1
  { curves, marks }

/-- Moves what is at a place of a straight text to its place on the path, so that the text goes on the way that the path goes there.
Before the start of the path and after its end there is no such place. -/
def onto? (trail : Trail) (place : Float) : Option Matrix := do
  let { curves, marks, offset, isTurned, .. } := trail
  let distance := if isTurned then trail.length - offset - place else offset + place
  guard (0 ≤ distance && distance ≤ trail.length)
  /- The first part that ends there or later. -/
  let (index, _) := (64).fold (init := (0, marks.size - 1)) fun _ _ (low, high) =>
    let middle := (low + high) / 2
    if marks.getD middle 0 < distance then (min (middle + 1) high, high) else (low, middle)
  let curve ← curves[index / partCount]?
  let start := if index == 0 then 0 else marks.getD (index - 1) 0
  let size := marks.getD index 0 - start
  let partAt (share : Float) : Float := ((index % partCount).toFloat + share) / partCount.toFloat
  let t := partAt (if size > 0 then (distance - start) / size else 0)
  let (x, y) := curve.pointAt t
  /- A curve can stand still for a moment, but not for a whole part. -/
  let (across, down) := [t, partAt 0.5].map curve.slopeAt |>.find? (· != (0, 0)) |>.getD (1, 0)
  let size := (across * across + down * down).sqrt * if isTurned then -1 else 1
  let (across, down) := (across / size, down / size)
  return .translate (-place) 0 * { a := across, b := down, c := -down, d := across, e := x, f := y }

end Trail

/-- The path that the letters in a `textPath` go along. -/
def trailOf (scope : Scope) (element : Element) : Trail :=
  let name := ((element.value "href").dropPrefix "#").toString
  let found? : Option Trail := do
    let named@{ element := path, .. } ← scope.source.named[name]?
    let inside := scope.inside name named
    let own := ((path.value? "transform").bind (transform? · inside.style.fontSize)).getD {}
    let trail := Trail.ofPath ((← outline? inside path).transform own)
    let offset := ((element.value? "startOffset").bind (read? length)).elim 0 fun offset =>
      if offset.unit == "%" then offset.value / 100 * trail.length
      else
        /- A drawing can say how long the path is to be taken for. -/
        let said := inside.length path "pathLength" .both
        offset.units scope.style.fontSize 0 * if said > 0 then trail.length / said else 1
    return { trail with offset, isTurned := element.value "side" == "right" }
  { found?.getD {} with name }

end Svg
