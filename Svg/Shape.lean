import Svg.Paint
import Svg.Path

/-!
# Shapes

Paths, rectangles, circles and lines, with the markers along them.
-/

namespace Svg

open Pdf (Matrix Path Rectangle)
open Xml (Element)

/-- The path of an element, if it is a shape. -/
def outline? (scope : Scope) (element : Element) : Option Path :=
  let length (name : String) (axis : Axis) : Float := scope.length element name axis
  match element.name with
  | "path" => pathOf (element.value "d")
  | "rect" =>
    let (across?, down?) := (scope.length? element "rx" .across, scope.length? element "ry" .down)
    rectangle (length "x" .across) (length "y" .down) (length "width" .across) (length "height" .down)
      ((across?.or down?).getD 0) ((down?.or across?).getD 0)
  | "circle" => ellipse (length "cx" .across) (length "cy" .down) (length "r" .both) (length "r" .both)
  | "ellipse" => ellipse (length "cx" .across) (length "cy" .down) (length "rx" .across) (length "ry" .down)
  | "line" => some #[.move (length "x1" .across) (length "y1" .down), .line (length "x2" .across) (length "y2" .down)]
  | "polyline" | "polygon" => polyline ((read? numbers (element.value "points")).getD #[]) (element.name == "polygon")
  | _ => none

/-! ## Markers -/

/-- A point where a path starts, ends or goes on in another direction. -/
private structure Corner where
  x : Float
  y : Float
  /-- The directions from which the path comes and in which it goes on. -/
  into? : Option (Float × Float) := none
  out? : Option (Float × Float) := none
deriving Inhabited

/-- The direction from the first point to the next one that is elsewhere. -/
private def direction? : List (Float × Float) → Option (Float × Float)
  | (x, y) :: (x', y') :: rest =>
    if x == x' && y == y' then direction? ((x, y) :: rest)
    else
      let length := ((x' - x) * (x' - x) + (y' - y) * (y' - y)).sqrt
      some ((x' - x) / length, (y' - y) / length)
  | _ => none

private def corners (path : Path) : Array Corner :=
  (path.foldl (init := (#[], 0)) fun ((corners, start) : Array Corner × Nat) segment =>
    let last := corners.back?.getD { x := 0, y := 0 }
    let goOn (points : List (Float × Float)) : Array Corner :=
      let out? := direction? ((last.x, last.y) :: points)
      let into? := (direction? (points.reverse ++ [(last.x, last.y)])).map fun (x, y) => (-x, -y)
      let (x, y) := points.getLastD (0, 0)
      (corners.pop.push { last with out? }).push { x, y, into? }
    match segment with
    | .move x y => (corners.push { x, y }, corners.size)
    | .line x y => (goOn [(x, y)], start)
    | .curve x₁ y₁ x₂ y₂ x y => (goOn [(x₁, y₁), (x₂, y₂), (x, y)], start)
    | .close =>
      let first := corners.getD start last
      let corners := if first.x == last.x && first.y == last.y then corners else goOn [(first.x, first.y)]
      let into? := (corners.back?.getD last).into?
      ((corners.modify start ({ · with into? })).modify (corners.size - 1) ({ · with out? := first.out? }), start)).1

private def Corner.angle (corner : Corner) : Float :=
  let (x, y) := match corner.into?, corner.out? with
    | some (x, y), some (x', y') => (x + x', y + y')
    | some direction, none | none, some direction => direction
    | none, none => (1, 0)
  y.atan2 x * 57.29577951308232

private def marker (draw : Draw) (name : String) (corner : Corner) (isStart : Bool) (context : Option Paint × Option Paint) :
    DrawM (Array Item) := do
  let some named ← find? name ["marker"] | return #[]
  let scope ← read
  let { element, .. } := named
  let inside := { scope.inside name named with context }
  let (width, height) := (inside.length element "markerWidth" .across 3, inside.length element "markerHeight" .down 3)
  if !(width > 0 && height > 0) then return #[]
  let angle := match element.value "orient" with
    | "auto" => corner.angle
    | "auto-start-reverse" => if isStart then corner.angle + 180 else corner.angle
    | value => (read? length value).elim 0 (·.degrees)
  let size := if element.value "markerUnits" == "userSpaceOnUse" then 1 else scope.style.pen.width
  let view? := viewBox? element
  let fitted := view?.elim {} fun view => fit view width height (element.value "preserveAspectRatio")
  let (x, y) := (inside.length element "refX" .across, inside.length element "refY" .down)
  let onLine : Matrix := .translate (-fitted.applyX x y) (-fitted.applyY x y) * .scale size size * rotation angle
    * .translate corner.x corner.y * scope.matrix
  let inside := { inside with
    matrix := fitted * onLine, viewport := view?.elim (width, height) fun view => (view.width, view.height) }
  let items ← withReader (fun _ => inside) (element.children.flatMapM draw)
  if ["visible", "auto"].contains (element.value "overflow") then return items
  let window : Rectangle := { left := 0, low := 0, right := width, high := height }
  return #[.clipped (window.path.transform onLine) .nonzero items]

/-- The markers of a path, which its attributes name. -/
private def markers (draw : Draw) (path : Path) (context : Option Paint × Option Paint) : DrawM (Array Item) := do
  let { style := { markers, .. }, .. } ← read
  if markers.toArray.all (·.isNone) then return #[]
  let corners := corners path
  let last := corners.size - 1
  corners.zipIdx.flatMapM fun (corner, index) => do
    let atStart ← if index == 0 then markers[0].elim (pure #[]) (marker draw · corner true context) else pure #[]
    let between ← if 0 < index && index < last then markers[1].elim (pure #[]) (marker draw · corner false context) else pure #[]
    let atEnd ← if index == last then markers[2].elim (pure #[]) (marker draw · corner false context) else pure #[]
    return atStart ++ between ++ atEnd

/-! ## Painting -/

/-- Whether a path has only lines without an area between them. Where an area is empty, many viewers show a thin line. -/
private def isFlat (path : Path) : Bool :=
  let (isSingle, _) := path.foldl (init := (true, 0)) fun (isSingle, lines) segment =>
    match segment with
    | .move .. => (isSingle, 0)
    | .line .. => (isSingle && lines == 0, lines + 1)
    | .curve .. => (false, lines)
    | .close => (isSingle, lines)
  isSingle || (Area.ofPath path).all fun area => area.width == 0 || area.height == 0

/-- Draws a path of an element. -/
def drawPath (draw : Draw) (element : Element) (path : Path) : DrawM (Array Item) := do
  if path.isEmpty then return #[]
  let { style, matrix, isStencil, .. } ← read
  let onPage := path.transform matrix
  if isStencil then return if style.isVisible then #[.shape onPage style.clipRule (some (.solid {})) none] else #[]
  if !style.isVisible then return #[.shape onPage style.fillRule none none]
  let box := Thunk.mk fun _ => Area.ofPath path
  let inside? ← paintOf draw (style.fill?.getD (.color {})) style.fillOpacity box
  let paint? ← if style.pen.width > 0 then paintOf draw style.stroke style.strokeOpacity box else pure none
  let nib := if element.value "vector-effect" == "non-scaling-stroke" then .scale 0.75 0.75 else matrix
  let line? := paint?.map ({ style.pen with nib }, ·)
  let fill? := if isFlat path then none else inside?
  let line : Item := .shape onPage style.fillRule none line?
  let shape := match fill?.bind (alone? onPage style.fillRule) with
    | some area => if style.isFillLast then #[line] ++ area else area.push line
    | none =>
      if style.isFillLast && fill?.isSome && line?.isSome then #[line, .shape onPage style.fillRule fill? none]
      else #[.shape onPage style.fillRule fill? line?]
  let hasMarkers := ["path", "line", "polyline", "polygon"].contains element.name
  let markers ← if hasMarkers then markers draw path (inside?, paint?) else pure #[]
  return shape ++ markers

end Svg
