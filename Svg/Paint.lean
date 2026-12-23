import Svg.Scope

/-!
# Paints

Gradients and patterns, which areas and lines refer to by their names.
-/

namespace Svg

open Pdf (Matrix Path FillRule Rectangle Color GradientStop)
open Xml (Element)

/-- An element with what it takes from others that it refers to: attributes that it lacks, and what is in them if it is empty. -/
private partial def completed (source : Source) (element : Element) (seen : List String) : Element :=
  let next? := do
    let name := ((← element.value? "href").dropPrefix "#").toString
    guard (!seen.contains name)
    return completed source (← source.named[name]?).element (name :: seen)
  next?.elim element fun next => { element with
    attributes := element.attributes ++ next.attributes.filter fun (name, _) => (element.value? name).isNone
    children := if element.children.isEmpty then next.children else element.children }

/-! ## Gradients -/

/-- The colours of a gradient, in order. -/
private def stopsOf (style : Style) (element : Element) (opacity : Float) : Array GradientStop :=
  (element.all "stop").foldl (init := #[]) fun stops child =>
    let offset := ((child.value? "offset").bind share?).getD 0
    let value := child.value "stop-color"
    let color := if value.toLower != "currentcolor" then (color? value).getD {}
      else ((child.value? "color").bind color?).getD style.color
    let alpha := color.alpha * ((child.value? "stop-opacity").bind share?).getD 1 * opacity
    stops.push { offset := max offset ((stops.back?.map (·.offset)).getD 0), color := { color with alpha } }

/-- Repeats a gradient until it covers a rectangle of its own space, and turns every other one around if it is mirrored. -/
private def repeated (gradient : Gradient) (isMirrored : Bool) (area : Rectangle) : Gradient :=
  let corners := [(area.left, area.low), (area.left, area.high), (area.right, area.low), (area.right, area.high)]
  let steps := match gradient.ends with
    | #[x₀, y₀, x₁, y₁] =>
      let (dx, dy) := (x₁ - x₀, y₁ - y₀)
      corners.map fun (x, y) => ((x - x₀) * dx + (y - y₀) * dy) / (dx * dx + dy * dy)
    | #[x₀, y₀, r₀, x₁, y₁, r₁] =>
      /- Around the first circle, each one reaches further than the one before by at least this. -/
      let growth := r₁ - r₀ - ((x₁ - x₀) * (x₁ - x₀) + (y₁ - y₀) * (y₁ - y₀)).sqrt
      0 :: corners.map fun (x, y) => (((x - x₀) * (x - x₀) + (y - y₀) * (y - y₀)).sqrt - r₀) / growth
    | _ => []
  let most := 200
  let first := max (-most) (min 0 (steps.foldl min 0)).floor
  let last := min most (max 1 (steps.foldl max 1)).ceil
  if !(last - first ≤ 2 * most) then gradient
  else
    let count := last - first
    let stops := (Array.range count.toUInt64.toNat).flatMap fun index =>
      let isTurned := isMirrored && (first + index.toFloat - 2 * ((first + index.toFloat) / 2).floor) == 1
      let stops := if !isTurned then gradient.stops
        else gradient.stops.reverse.map fun stop => { stop with offset := 1 - stop.offset }
      stops.map fun stop => { stop with offset := (index.toFloat + stop.offset) / count }
    let half := gradient.ends.size / 2
    let ends := gradient.ends.mapIdx fun index _ =>
      let start := gradient.ends.getD (index % half) 0
      let step := gradient.ends.getD (index % half + half) 0 - start
      start + step * if index < half then first else last
    { gradient with stops, ends }

private def gradient? (scope : Scope) (element : Element) (opacity : Float) (box? : Option Rectangle) : Option Paint := do
  let stops := stopsOf scope.style element opacity
  let last ← stops.back?
  if stops.size == 1 then return .solid last.color
  let isOnPage := element.value "gradientUnits" == "userSpaceOnUse"
  let scope := if isOnPage then scope else { scope with viewport := (1, 1) }
  let units ← if isOnPage then pure {} else do
    let box ← box?
    guard (box.width > 0 && box.height > 0)
    pure (onto box)
  let own := ((element.value? "gradientTransform").bind transform?).getD {} * units
  let value (name : String) (axis : Axis) (part : Float) : Float := scope.length element name axis (part * scope.whole axis)
  let ends :=
    if element.name == "linearGradient" then #[value "x1" .across 0, value "y1" .down 0, value "x2" .across 1, value "y2" .down 0]
    else
      let (x, y) := (value "cx" .across 0.5, value "cy" .down 0.5)
      #[value "fx" .across (x / scope.whole .across), value "fy" .down (y / scope.whole .down), value "fr" .both 0,
        x, y, value "r" .both 0.5]
  /- Without a direction, all that is left is the last colour. -/
  let isFlat := if ends.size == 4 then ends[0]! == ends[2]! && ends[1]! == ends[3]! else ends[5]! ≤ 0
  if isFlat then return .solid last.color
  let gradient : Gradient := { ends, stops, place := own * scope.matrix }
  let method := element.value "spreadMethod"
  if method != "repeat" && method != "reflect" then return .gradient gradient
  let { left, low, right, high } ← box?
  let margin := scope.style.pen.width
  let area : Rectangle := { left := left - margin, low := low - margin, right := right + margin, high := high + margin }
  return .gradient (repeated gradient (method == "reflect") (area.transform (← own.inverse?)))

/-! ## Patterns -/

private def pattern (draw : Draw) (name : String) (named : Named) (opacity : Float) (box? : Option Rectangle) :
    DrawM (Option Paint) := do
  let scope ← read
  let { element, .. } := named
  let isBoxed := element.value "patternUnits" != "userSpaceOnUse"
  if box?.isNone && isBoxed then return none
  let box := box?.getD default
  let measure := if isBoxed then { scope with viewport := (1, 1) } else scope
  let cell : Rectangle :=
    let (x, y) := (measure.length element "x" .across, measure.length element "y" .down)
    { left := x, low := y, right := x + measure.length element "width" .across, high := y + measure.length element "height" .down }
  let cell := if isBoxed then cell.transform (onto box) else cell
  if !(cell.width > 0 && cell.height > 0) then return none
  let size : Matrix := match viewBox? element with
    | some view => fit view cell.width cell.height (element.value "preserveAspectRatio")
    | none => if element.value "patternContentUnits" == "objectBoundingBox" then .scale box.width box.height else {}
  let content := size * .translate cell.left cell.low
  let place := ((element.value? "patternTransform").bind transform?).getD {} * scope.matrix
  /- As everywhere else, lengths in the picture are in points of the page. -/
  let points := place.scaleFactor
  if !(points > 0) then return none
  let inside := { scope.inside name named with matrix := content * .scale points points, forLatex := false }
  let items ← withReader (fun _ => inside) (element.children.flatMapM draw)
  if items.isEmpty then return none
  return some (.tiles (cell.transform (.scale points points)) (.scale (1 / points) (1 / points) * place) opacity items)

/-- What an area shows whose paint is a picture that is only there once. As a pattern, it would be coarse in many viewers. -/
def alone? (path : Path) (rule : FillRule) : Paint → Option (Array Item)
  | .solid _ | .gradient _ => none
  | .tiles cell place opacity items => do
    let seen := (← Area.ofPath path).transform (← place.inverse?)
    let copy? (low high start size : Float) : Option Float := do
      let near := 0.001
      let index := ((low - start) / size + near).floor
      guard ((high - start) / size ≤ index + 1 + near)
      return index * size
    let across ← copy? seen.left seen.right cell.left cell.width
    let down ← copy? seen.low seen.high cell.low cell.height
    return #[.clipped path rule (faded opacity (items.flatMap (·.moved (.translate across down * place))))]

/-- What an element is painted with. `box` is around its area, in the space that lengths are in. -/
def paintOf (draw : Draw) (ink : Ink) (opacity : Float) (box : Thunk (Option Rectangle)) : DrawM (Option Paint) := do
  let scope ← read
  let solid (color : Color) : Option Paint := some (.solid { color with alpha := color.alpha * opacity })
  match ink with
  | .none => return none
  | .color color => return solid color
  | .current => return solid scope.style.color
  | .context isLine => return (if isLine then scope.context.2 else scope.context.1).map (·.faded opacity)
  | .named name otherwise? =>
    let some named ← find? name ["linearGradient", "radialGradient", "pattern"] | return otherwise?.bind solid
    let element := completed scope.source named.element [name]
    if element.name == "pattern" then pattern draw name { named with element } opacity box.get
    else return gradient? scope element opacity box.get

end Svg
