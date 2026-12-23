import Pdf.ColorSpace
import Pdf.Geometry

/-! Smooth shadings. Axial and radial ones become gradients. -/

namespace Pdf

def Color.withAlpha (color : Color) (alpha : Float) : Color := { color with alpha := color.alpha * alpha }

def Paint.withAlpha (alpha : Float) : Paint → Paint
  | .solid color => .solid (color.withAlpha alpha)
  | .linear x₀ y₀ x₁ y₁ stops => .linear x₀ y₀ x₁ y₁ (stops.map fun stop => { stop with color := stop.color.withAlpha alpha })
  | .radial x₀ y₀ r₀ x₁ y₁ r₁ stops place =>
    .radial x₀ y₀ r₀ x₁ y₁ r₁ (stops.map fun stop => { stop with color := stop.color.withAlpha alpha }) place

/-- A gradient that a shading paints, and the only region it covers if that is not the whole plane. -/
structure Shading where
  paint : Paint
  extent : Option (Path × FillRule) := none
deriving Inhabited

namespace Shading

/-- Whether `middle` is, as far as anyone can see, halfway between the others. -/
def isHalfway (first middle last : Color) : Bool :=
  let isClose (a m b : Float) : Bool := ((a + b) / 2 - m).abs < 1 / 255
  isClose first.red middle.red last.red && isClose first.green middle.green last.green
    && isClose first.blue middle.blue last.blue

/-- Adds stops after `a` up to `b`, close enough together that straight blends follow `color`. -/
def refine (color : Float → Color) (a b : GradientStop) (stops : Array GradientStop) :
    (depth : Nat) → Array GradientStop
  | 0 => stops.push b
  | depth + 1 =>
    let offset := (a.offset + b.offset) / 2
    let middle := { offset, color := color offset }
    if isHalfway a.color middle.color b.color then stops.push b
    else refine color middle b (refine color a middle stops depth) depth

/-- The least distance between offsets that are told apart. -/
def closest : Float := 1e-6

/-- The colours along a gradient. `bends` are places where these may bend or jump, among others that lie outside. -/
def stops (color : Float → Color) (bends : Array Float) : Array GradientStop :=
  let inside := (bends.filter fun offset => closest < offset && offset < 1 - closest).qsort (· < ·)
  let inside := if inside.size > 1000 then (Array.range 127).map fun index => (index + 1).toFloat / 128 else inside
  let ends : Array Float := inside.foldl (init := #[0]) fun ends offset =>
    if offset - ends.back! < closest then ends else ends.push offset
  let (stops, _) := (ends.push 1).foldl (init := (#[], 0)) fun (stops, first) last =>
    if first == last then (stops, last)
    else
      let start := { offset := first, color := color first }
      let stop := { offset := last, color := color (last - (last - first) * closest) }
      (refine color start stop (if stops.back? == some start then stops else stops.push start) 7, last)
  stops

/-- Longer than any page, in the units of whatever space it is used in. -/
def far : Float := 100000

/-- The strip that an axial shading covers when it does not go on past both ends. -/
def strip (x₀ y₀ x₁ y₁ : Float) (goesBefore goesAfter : Bool) : Option Path :=
  let length := ((x₁ - x₀) * (x₁ - x₀) + (y₁ - y₀) * (y₁ - y₀)).sqrt
  if (goesBefore && goesAfter) || length == 0 then none
  else
    let dx := (x₁ - x₀) / length * far
    let dy := (y₁ - y₀) / length * far
    let (x₀, y₀) := if goesBefore then (x₀ - dx, y₀ - dy) else (x₀, y₀)
    let (x₁, y₁) := if goesAfter then (x₁ + dx, y₁ + dy) else (x₁, y₁)
    some #[.move (x₀ - dy) (y₀ + dx), .line (x₁ - dy) (y₁ + dx), .line (x₁ + dy) (y₁ - dx), .line (x₀ + dy) (y₀ - dx),
      .close]

/-- The ring that a radial shading covers when one circle holds the other and it does not go on past
both. -/
def ring (x₀ y₀ r₀ x₁ y₁ r₁ : Float) (goesBefore goesAfter : Bool) : Option (Path × FillRule) :=
  let distance := ((x₁ - x₀) * (x₁ - x₀) + (y₁ - y₀) * (y₁ - y₀)).sqrt
  if (goesBefore && goesAfter) || distance > (r₁ - r₀).abs then none
  else
    let first := Path.circle x₀ y₀ r₀
    let last := Path.circle x₁ y₁ r₁
    let (inner, goesInside, outer, goesOutside) :=
      if r₀ ≤ r₁ then (first, goesBefore, last, goesAfter) else (last, goesAfter, first, goesBefore)
    let outer := if goesOutside then ({ left := -far, low := -far, right := far, high := far } : Rectangle).path else outer
    some (if goesInside then outer else outer ++ inner, .evenOdd)

/-- Maps an axis so that the lines of equal colour, which cross it at right angles, land where `place`
puts them. -/
def placeAxis (x₀ y₀ x₁ y₁ : Float) (stops : Array GradientStop) (place : Matrix) : Paint :=
  let dx := x₁ - x₀
  let dy := y₁ - y₀
  let left := place.applyX x₀ y₀
  let top := place.applyY x₀ y₀
  match place.inverse?.filter fun _ => dx != 0 || dy != 0 with
  | none => .solid ((stops.back?.map (·.color)).getD {})
  | some inverse =>
    let gx := inverse.a * dx + inverse.b * dy
    let gy := inverse.c * dx + inverse.d * dy
    let scale := (dx * dx + dy * dy) / (gx * gx + gy * gy)
    .linear left top (left + gx * scale) (top + gy * scale) stops

/-- Reads an axial or radial shading. `place` maps its space onto the page. -/
def read? (file : File) (named : Dict) (shading : Object) (place : Matrix) : Option Shading := do
  let dict := shading.toDict
  let space ← ColorSpace.read file named (dict.get "ColorSpace") 8
  let function ← Function.read file (dict.get "Function") 8
  let coordinates := file.getFloats dict "Coords"
  let domain := file.getFloats dict "Domain"
  let low := domain.getD 0 0
  let high := domain.getD 1 1
  let color (offset : Float) : Color := space.toColor (function.eval #[low + offset * (high - low)])
  let stops := stops color (function.bends.map fun x => (x - low) / (high - low))
  let goesOn := (file.getItems dict "Extend").map (·.isTrue)
  let goesBefore := goesOn.getD 0 false
  let goesAfter := goesOn.getD 1 false
  let at_ (index : Nat) : Float := coordinates.getD index 0
  match (file.get dict "ShadingType").toNat? with
  | some 2 =>
    return {
      paint := placeAxis (at_ 0) (at_ 1) (at_ 2) (at_ 3) stops place
      extent := (strip (at_ 0) (at_ 1) (at_ 2) (at_ 3) goesBefore goesAfter).map fun path => (path.transform place, .nonzero) }
  | some 3 =>
    return {
      paint := .radial (at_ 0) (at_ 1) (at_ 2) (at_ 3) (at_ 4) (at_ 5) stops place
      extent := (ring (at_ 0) (at_ 1) (at_ 2) (at_ 3) (at_ 4) (at_ 5) goesBefore goesAfter).map fun (path, rule) =>
        (path.transform place, rule) }
  | _ => none

end Shading

end Pdf
