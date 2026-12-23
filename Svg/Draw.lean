import Svg.Filter
import Svg.Image
import Svg.Label
import Svg.Shape
import Svg.Text

/-!
# Drawing

Turns the elements of an SVG file into what they show.
-/

namespace Svg

open Pdf (Matrix Rectangle)
open Xml (Element)

/-- Whether a `switch` can take an element. -/
private def fits (element : Element) : Bool :=
  let languages := ((element.value "systemLanguage").splitOn ",").map (·.trimAscii.toString)
  let isKnown := ["", "http://www.w3.org/1999/xhtml"].contains (element.value "requiredExtensions")
  isKnown && (languages == [""] || languages.any (·.startsWith "en"))

/-- Cuts items to the area that others cover. -/
private def cut (stencil items : Array Item) : Array Item :=
  match stencil with
  | #[] => #[.clipped #[] .nonzero items]
  | #[.shape path rule _ _] => #[.clipped path rule items]
  | _ =>
    /- A path can only have one rule, and shapes over each other could undo one another in it. -/
    let shapes := stencil.filterMap fun
      | .shape path rule _ _ => (Area.ofPath path).map (path, rule, ·)
      | _ => none
    let areApart := shapes.size == stencil.size && shapes.zipIdx.all fun ((_, rule, area), index) =>
      rule == .nonzero && (shapes.extract 0 index).all fun (_, _, other) =>
        area.right ≤ other.left || other.right ≤ area.left || area.high ≤ other.low || other.high ≤ area.low
    if areApart then #[.clipped (shapes.flatMap (·.1)) .nonzero items] else #[.masked .alpha stencil items]

mutual

/-- Draws an element with all that is in it. -/
partial def draw (element : Element) : DrawM (Array Item) := do
  if element.value "display" == "none" then return #[]
  let { left, .. } ← get
  if left == 0 then remark "there are too many parts to draw all of them"; return #[]
  modify ({ · with left := left - 1 })
  let scope ← read
  let style := scope.style.within element scope.viewport
  let own := ((element.value? "transform").bind (transform? · style.fontSize)).getD {}
  withReader ({ · with style, matrix := own * scope.matrix }) do
    finish element (← content element)

private partial def content (element : Element) : DrawM (Array Item) := do
  let scope ← read
  let length (name : String) (axis : Axis) : Float := scope.length element name axis
  let x := length "x" .across
  let y := length "y" .down
  match element.name with
  | "g" | "a" => element.children.flatMapM draw
  | "switch" => ((element.children.find? fits).elim (pure #[]) draw)
  | "svg" =>
    let width := scope.length element "width" .across scope.viewport.1
    let height := scope.length element "height" .down scope.viewport.2
    window element x y width height
  | "use" =>
    let name := ((element.value "href").dropPrefix "#").toString
    let some { element := target, .. } := scope.source.named[name]? | return #[]
    if scope.users.contains name then return #[]
    withReader ({ · with matrix := .translate x y * scope.matrix, users := name :: scope.users }) do
      if target.name != "symbol" && target.name != "svg" then draw target
      else
        /- The size that it gets here counts more than its own. -/
        let sizes := ["width", "height"].filterMap fun size => (element.value? size).map (size, ·)
        let attributes := sizes.toArray ++ target.attributes.filter fun (name, _) => sizes.all (·.1 != name)
        draw { target with name := "svg", attributes }
  | "image" =>
    let some address := element.value? "href" | return #[]
    let isSmooth := !["pixelated", "crisp-edges", "optimizeSpeed"].contains (element.value "image-rendering")
    match ← picture? address isSmooth with
    | none =>
      /- Its place stays empty, so that everything else is where it would be. -/
      let frame : Rectangle := { left := x, low := y, right := x + length "width" .across, high := y + length "height" .down }
      return #[.shape (frame.path.transform scope.matrix) .nonzero none none]
    | some (.drawing root path?) =>
      if path?.any scope.files.contains then return #[]
      let (across, down) := sizeOf root
      let (width, height) := (scope.length element "width" .across across, scope.length element "height" .down down)
      let view := if (viewBox? root).isSome then #[] else #[("viewBox", s!"0 0 {across} {down}")]
      let aspect := (element.value? "preserveAspectRatio").elim #[] fun aspect => #[("preserveAspectRatio", aspect)]
      let root := { root with attributes := aspect ++ view ++ root.attributes.filter (·.1 != "preserveAspectRatio") }
      drawFile root (path?.getD scope.source.path) x y width height true
    | some (.bitmap number across down) =>
      let (across, down) := (across.toFloat, down.toFloat)
      /- If only one side is given, the other follows from it. -/
      let (width?, height?) := (scope.length? element "width" .across, scope.length? element "height" .down)
      let width := width?.getD (height?.elim across (· * across / down))
      let height := height?.getD (width?.elim down (· * down / across))
      if !scope.style.isVisible then return #[]
      let box : Rectangle := { left := 0, low := 0, right := across, high := down }
      let place := fit box width height (element.value "preserveAspectRatio") * .translate x y * scope.matrix
      let picture : Item := .picture number (({ a := across, d := -down, f := down } : Matrix) * place) 1
      let isCut := ((element.value "preserveAspectRatio").splitOn "slice").length > 1
      let frame : Rectangle := { left := x, low := y, right := x + width, high := y + height }
      let frame := frame.path.transform scope.matrix
      /- An image takes up all of its frame, even if it leaves some of that empty. -/
      return if isCut then #[.clipped frame .nonzero #[picture]] else #[.shape frame .nonzero none none, picture]
  | "text" => drawText draw element
  | "foreignObject" => if scope.isStencil then return #[] else drawLabel draw element x y
  | _ => (outline? scope element).elim (pure #[]) (drawPath draw element)

/-- Draws a file, which goes by nothing outside of it, into a rectangle. -/
partial def drawFile (root : Element) (path : String) (x y width height : Float) (isCut : Bool) : DrawM (Array Item) := do
  let style := ({} : Style).within root (width, height)
  let { matrix, viewport, files, forLatex, hasParts, .. } ← read
  withReader (fun _ => { source := .of root path, style, matrix, viewport, files := path :: files, forLatex, hasParts }) do
    finish root (← window root x y width height isCut)

/-- Draws what is in an element that has a coordinate system of its own. -/
private partial def window (element : Element) (x y width height : Float) (isCut : Bool := true) : DrawM (Array Item) := do
  if !(width > 0 && height > 0) then return #[]
  let scope ← read
  let view? := viewBox? element
  let place := view?.elim {} (fit · width height (element.value "preserveAspectRatio"))
  let matrix := place * .translate x y * scope.matrix
  let viewport := view?.elim (width, height) fun view => (view.width, view.height)
  let items ← withReader ({ · with matrix, viewport }) (element.children.flatMapM draw)
  let frame := (({ left := x, low := y, right := x + width, high := y + height } : Rectangle).path).transform scope.matrix
  let isInside := (Area.bound items).all (Area.holds (Area.ofPath frame))
  return if !isCut || isInside || ["visible", "auto"].contains (element.value "overflow") then items
    else #[.clipped frame .nonzero items]

/-- Does what an element says of all that is in it together. -/
private partial def finish (element : Element) (items : Array Item) : DrawM (Array Item) := do
  if items.isEmpty then return items
  let named (property : String) : Option String := (element.value? property).bind fun value => (reference? value).map (·.1)
  let { isStencil, .. } ← read
  let items ← if isStencil then pure items else (element.value? "filter").elim (pure items) (filtered draw · items)
  let items ← (named "clip-path").elim (pure items) (clip · items)
  if isStencil then return items
  let items ← (named "mask").elim (pure items) (mask · items)
  let opacity := ((element.value? "opacity").bind share?).getD 1
  match blendMode? (element.value "mix-blend-mode") with
  | some mode => return #[.blended opacity mode items]
  | none => return if element.value "isolation" == "isolate" then #[.blended opacity .normal items] else faded opacity items

/-- Draws what is in an element that others refer to, in the space that lengths are in, or in the one of a box. -/
private partial def drawInside (name : String) (named : Named) (box? : Option Rectangle) (change : Scope → Scope := id) :
    DrawM (Array Item) := do
  let own := ((named.element.value? "transform").bind transform?).getD {}
  let units := box?.elim {} onto
  withReader (fun scope => change { scope.inside name named with matrix := own * units * scope.matrix }) do
    named.element.children.flatMapM draw

private partial def clip (name : String) (items : Array Item) : DrawM (Array Item) := do
  let some named ← find? name ["clipPath"] | return items
  let isBoxed := named.element.value "clipPathUnits" == "objectBoundingBox"
  let box? ← if isBoxed then pure (some ((← boxOf items).getD default)) else pure none
  let stencil ← drawInside name named box? ({ · with isStencil := true, forLatex := false })
  let items := cut stencil items
  match (named.element.value? "clip-path").bind reference? with
  | some (other, _) => withReader (fun scope => { scope with users := name :: scope.users }) (clip other items)
  | none => return items

private partial def mask (name : String) (items : Array Item) : DrawM (Array Item) := do
  let some named ← find? name ["mask"] | return items
  let { element, .. } := named
  let box := (← boxOf items).getD default
  let isBoxed := element.value "maskContentUnits" == "objectBoundingBox"
  let content ← drawInside name named (if isBoxed then some box else none) ({ · with isStencil := false, forLatex := false })
  let scope ← read
  let frame := (scope.frame element (element.value "maskUnits" == "userSpaceOnUse") box).path.transform scope.matrix
  let isInside := (Area.bound content).all (Area.holds (Area.ofPath frame))
  let content := if isInside then content else #[.clipped frame .nonzero content]
  return #[.masked (if element.value "mask-type" == "alpha" then .alpha else .luminosity) content items]

end

end Svg
