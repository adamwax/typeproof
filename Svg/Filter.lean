import Svg.Effects
import Svg.Noise
import Svg.Paint
import Svg.Raster

/-!
# Filters

A filter goes through steps, each of which makes a picture out of others. Inkscape and browsers turn all of it into pixels. Here,
what a step only moves, cuts, covers or gives other colours stays lines and areas. So a box with a shadow is as sharp as one
without, and LaTeX sets the texts in it. Only the shadow has pixels.
-/

namespace Svg

open Pdf (Matrix Path Rectangle Color GradientStop)
open Xml (Element)

/-! ## Colours -/

/-- The stops that a gradient needs between two others if what is between them doesn't change as evenly as they do. -/
private def between (change : Color → Color) (one other : GradientStop) : Nat → Array GradientStop
  | 0 => #[]
  | depth + 1 =>
    let mix (part : Float) (one other : Color) : Color :=
      let mix (pick : Color → Float) : Float := pick one + part * (pick other - pick one)
      { red := mix (·.red), green := mix (·.green), blue := mix (·.blue), alpha := mix (·.alpha) }
    let isEven := (List.range 16).all fun index =>
      let part := (index + 1).toFloat / 17
      let (own, even) := (change (mix part one.color other.color), mix part (change one.color) (change other.color))
      max (own.red - even.red).abs (max (own.green - even.green).abs (own.blue - even.blue).abs) < 0.005
    if isEven || one.offset == other.offset then #[] else
      let middle : GradientStop := { offset := (one.offset + other.offset) / 2, color := mix 0.5 one.color other.color }
      between change one middle depth ++ #[{ middle with color := change middle.color }] ++ between change middle other depth

/-- Gives lines and areas other colours. An image gets new pixels. That is not possible if colours mix in special ways. -/
private partial def repainted (changes : List Change) (items : Array Item) : OptionT DrawM (Array Item) := do
  let own (color : Color) : Color := changes.foldl (fun color change => change.tint color) color
  let rec paint : Paint → OptionT DrawM Paint
    | .solid color => return .solid (own color)
    | .gradient gradient =>
      let stops := gradient.stops.zipIdx.flatMap fun (stop, index) =>
        #[{ stop with color := own stop.color }] ++ (gradient.stops[index + 1]?).elim #[] (between own stop · 8)
      return .gradient { gradient with stops }
    | .tiles cell place opacity items => return .tiles cell place opacity (← repainted changes items)
  items.mapM fun item => do match item with
    | .shape path rule fill? line? =>
      return .shape path rule (← fill?.mapM paint) (← line?.mapM fun (pen, own) => return (pen, ← paint own))
    | .word font word place ink paint? => return .word font word place ink (← paint?.mapM paint)
    | .picture number place opacity =>
      let some image := (← get).images[number]? | return item
      let pixels := Thunk.mk fun _ => changes.foldl (fun pixels change => pixels.changed change.withoutFade) image.pixels.get
      let number ← modifyGet fun state =>
        (state.images.size, { state with images := state.images.push { file? := none, isSmooth := image.isSmooth, pixels } })
      return .picture number place opacity
    | .text labels items =>
      /- A label without a colour is black. -/
      let labels := labels.map fun label => { label with
        color? := if label.color?.isNone && own {} == {} then none else some (own (label.color?.getD {}))
        lines := label.lines.map (·.map fun span => { span with color? := span.color?.map own }) }
      return .text labels (← repainted changes items)
    | .clipped path rule items => return .clipped path rule (← repainted changes items)
    | .masked kind mask items => return .masked kind mask (← repainted changes items)
    | .blended opacity mode items =>
      guard (mode == .normal)
      return .blended opacity mode (← repainted changes items)

/-! ## Steps -/

/-- A part of what a step makes. `mixesLight` says whether light mixes where it is half clear and lies over another part. A PDF
mixes the numbers of colours instead. -/
private inductive Part where
  /-- Lines and areas, with their pixels in case another step asks for them. -/
  | items (items : Array Item) (pixels : Thunk Pixels) (mixesLight : Bool := false)
  /-- Pixels, and whether their numbers go by how much light there is. -/
  | pixels (pixels : Pixels) (isLight : Bool) (mixesLight : Bool := false)

private def Part.mixesLight : Part → Bool
  | .items _ _ mixesLight | .pixels _ _ mixesLight => mixesLight

/-- Lays parts over others. -/
private def lay (mixesLight : Bool) (above below : Array Part) : Array Part :=
  below ++ above.modify 0 fun
    | .items items pixels _ => .items items pixels mixesLight
    | .pixels pixels isLight _ => .pixels pixels isLight mixesLight

/-- What a step makes. -/
private structure Made where
  /-- The parts lie over each other, the lowest one first. -/
  parts : Array Part
  /-- Where it is, in the space that lengths are in. -/
  area : Rectangle
deriving Inhabited

/-- Where a filter works. -/
private structure Bench where
  /-- What the filter doesn't leave, in the space that lengths are in. -/
  area : Rectangle
  /-- How many pixels there are, and how many a length of 1 has. -/
  width : Nat
  height : Nat
  across : Float
  down : Float
  /-- Maps the page onto the pixels. -/
  toPixels : Matrix
  /-- Maps the space that lengths are in onto the page. -/
  matrix : Matrix
  /-- What the lengths of steps are parts of, if they go by the element that has the filter. -/
  box? : Option Rectangle

namespace Bench

variable (bench : Bench)

private def drawn (items : Array Item) : DrawM Part := do
  let { fonts, images, .. } ← get
  let painter : Painter := { fonts, images, place := bench.toPixels }
  return .items items <| .mk fun _ =>
    { width := bench.width, height := bench.height
      data := (painter.draw items none (.clear { right := bench.width, bottom := bench.height })).data }

/-- An area in pixels. -/
private def inPixels (area : Rectangle) : Rectangle where
  left := (area.left - bench.area.left) * bench.across
  right := (area.right - bench.area.left) * bench.across
  low := (area.low - bench.area.low) * bench.down
  high := (area.high - bench.area.low) * bench.down

/-- Lays all parts over each other. -/
private def flat (made : Made) (isLight : Bool) : Pixels :=
  let within (isLight : Bool) : Part → Pixels
    | .items _ pixels _ => if isLight then pixels.get.changed .toLight else pixels.get
    | .pixels pixels own _ => if own == isLight then pixels else pixels.changed (if isLight then .toLight else .ofLight)
  let all? : Option Part := made.parts.foldl (init := none) fun below? part => some <| below?.elim part fun below =>
    let mixesLight := part.mixesLight
    .pixels ((within mixesLight part).over (within mixesLight below)) mixesLight
  all?.elim (.filled bench.width bench.height { alpha := 0 }) (within isLight)

private def onPage (area : Rectangle) : Path := area.path.transform bench.matrix

/-- Leaves only what is in an area. -/
private def cut (area : Rectangle) (made : Made) : Made :=
  let { left, low, right, high } := bench.area
  if area.left ≤ left && area.low ≤ low && right ≤ area.right && high ≤ area.high then made else
  let parts := made.parts.map fun
    | .items items pixels mixesLight =>
      .items #[.clipped (bench.onPage area) .nonzero items] (.mk fun _ => pixels.get.limited (bench.inPixels area)) mixesLight
    | .pixels pixels isLight mixesLight => .pixels (pixels.limited (bench.inPixels area)) isLight mixesLight
  { parts, area }

/-- Moves what is on the page by lengths. -/
private def moving (right down : Float) : Matrix :=
  let { a, b, c, d, .. } := bench.matrix
  .translate (right * a + down * c) (right * b + down * d)

private def moved (right down : Float) (made : Made) : Made :=
  if right == 0 && down == 0 then made else
  let onPage := bench.moving right down
  let shifted (pixels : Pixels) : Pixels := pixels.shifted (right * bench.across) (down * bench.down)
  { made with parts := made.parts.map fun
      | .items items pixels mixesLight => .items (items.flatMap (·.moved onPage)) (.mk fun _ => shifted pixels.get) mixesLight
      | .pixels pixels isLight mixesLight => .pixels (shifted pixels) isLight mixesLight }

/-- Gives something other colours. -/
private def changed (change : Change) (isLight : Bool) (made : Made) : DrawM Made := do
  if change.isNothing then return made
  let inPixels (parts : Array Part) : Part := .pixels ((bench.flat { made with parts } isLight).changed change) isLight
  let some (.line share start) := change.fade? | return { made with parts := #[inPixels made.parts] }
  /- The colours of what lies over each other have to mix before they change. -/
  let staysItems := made.parts.size ≤ 1 && start == 0 && 0 ≤ share && share ≤ 1
  if !staysItems then return { made with parts := #[inPixels made.parts] }
  let changes := if isLight then [.toLight, change, .ofLight] else [change]
  return { made with parts := ← made.parts.mapM fun part => do
    let .items items .. := part | return inPixels #[part]
    let some items ← (repainted changes items).run | return inPixels #[part]
    bench.drawn (faded share items) }

/-- What a PDF gets for something. It is as large as `bound`, unless more can be seen, such as a background. -/
private def shown (bound : Rectangle) (made : Made) : DrawM (Array Item) := do
  let parts : Array Part := made.parts.foldl (init := #[]) fun parts part => match parts.back?, part with
    | some (.pixels below isLight mixesLight), .pixels .. =>
      parts.pop.push (.pixels (bench.flat { made with parts := #[.pixels below isLight, part] } isLight) isLight mixesLight)
    | _, _ => parts.push part
  let around (columns rows : Nat × Nat) : Rectangle :=
    { left := columns.1.toFloat, low := rows.1.toFloat, right := columns.2.toFloat, high := rows.2.toFloat }
  let boundOf (items : Array Item) : Option Rectangle := Area.ofItems (items.flatMap (·.moved bench.toPixels))
  let room := parts.foldl (init := bench.inPixels bound) fun room part =>
    let seen? : Option Rectangle := match part with
      | .items items _ _ => boundOf items
      | .pixels pixels _ _ =>
        let (columns, rows) := pixels.seen 0.02
        if columns.1 < columns.2 then some (around columns rows) else none
    seen?.elim room room.join
  let room := room.intersect (around (0, bench.width) (0, bench.height))
  if !(room.width > 0 && room.height > 0) then return #[]
  let toPage : Matrix := .scale (1 / bench.across) (1 / bench.down) * .translate bench.area.left bench.area.low * bench.matrix
  let frame := room.path.transform toPage
  let cut (area? : Option Rectangle) (items : Array Item) : Array Item :=
    if area?.all (Area.holds (room.widen 0.001)) then items else #[.clipped frame .nonzero items]
  let items ← parts.zipIdx.flatMapM fun (part, index) => do match part with
    | .items items .. => return cut (boundOf items) items
    | .pixels _ _ mixesLight =>
      let flat (parts : Array Part) (isLight : Bool) : Pixels := bench.flat { made with parts } isLight
      let pixels :=
        if mixesLight && 0 < index then (flat #[part] true).lightOver (flat (parts.extract 0 index) false) else flat #[part] false
      let ((left, right), (top, bottom)) := pixels.seen 0.002
      let (left, right) := (max left room.left.toUInt64.toNat, min right room.right.ceil.toUInt64.toNat)
      let (top, bottom) := (max top room.low.toUInt64.toNat, min bottom room.high.ceil.toUInt64.toNat)
      if right ≤ left || bottom ≤ top then return #[]
      /- Where nothing is sharp, fewer pixels are enough. -/
      let step := ([8, 4, 2].find? (4 * ·.toFloat ≤ pixels.softness)).getD 1
      let (left, top) := (left / step * step, top / step * step)
      let (columns, rows) := ((right - left + step - 1) / step, (bottom - top + step - 1) / step)
      let pixels := (pixels.cropped left top (columns * step) (rows * step)).shrunk step step
      let number ← modifyGet fun state =>
        (state.images.size, { state with images := state.images.push { file? := none, pixels := .mk fun _ => pixels } })
      let area := around (left, left + columns * step) (top, top + rows * step)
      let place : Matrix := { a := area.width, d := -area.height, e := area.left, f := area.high }
      return cut area #[.picture number (place * toPage) 1]
  return #[.shape frame .nonzero none none] ++ items

end Bench

/-! ## Reading filters -/

/-- Reads the name of a blend mode, which is `ColorDodge` in a PDF and `color-dodge` here. -/
def blendMode? (name : String) : Option Pdf.BlendMode :=
  Pdf.BlendMode.names.lookup ("".intercalate ((name.splitOn "-").map String.capitalize))

/-- A matrix that keeps some of the colours of a picture. -/
private def saturation (part : Float) : Array Float := #[
  0.213 + 0.787 * part, 0.715 - 0.715 * part, 0.072 - 0.072 * part, 0, 0,
  0.213 - 0.213 * part, 0.715 + 0.285 * part, 0.072 - 0.072 * part, 0, 0,
  0.213 - 0.213 * part, 0.715 - 0.715 * part, 0.072 + 0.928 * part, 0, 0,
  0, 0, 0, 1, 0]

/-- A matrix that turns all colours around. -/
private def hues (degrees : Float) : Array Float :=
  let angle := degrees / 57.29577951308232
  let (c, s) := (angle.cos, angle.sin)
  #[0.213 + c * 0.787 - s * 0.213, 0.715 - c * 0.715 - s * 0.715, 0.072 - c * 0.072 + s * 0.928, 0, 0,
    0.213 - c * 0.213 + s * 0.143, 0.715 + c * 0.285 + s * 0.14, 0.072 - c * 0.072 - s * 0.283, 0, 0,
    0.213 - c * 0.213 - s * 0.787, 0.715 - c * 0.715 + s * 0.715, 0.072 + c * 0.928 + s * 0.072, 0, 0,
    0, 0, 0, 1, 0]

/-- What a function does with a channel. -/
private def curveOf (element : Element) : Curve :=
  let number (name : String) (otherwise : Float) : Float := ((element.value? name).bind (read? number)).getD otherwise
  let values := (((element.value? "tableValues").bind (read? numbers)).getD #[]).map within
  let kind := element.value "type"
  if kind == "linear" then .line (number "slope" 1) (number "intercept" 0)
  else if kind == "gamma" then
    let (size, power, start) := (number "amplitude" 1, number "exponent" 1, number "offset" 0)
    .of fun part => size * part.pow power + start
  else if values.isEmpty then .line 1 0
  else if kind == "discrete" then
    .of fun part => values.getD (min (values.size - 1) (part * values.size.toFloat).toUInt64.toNat) 0
  else if kind == "table" then
    match values with
    | #[one] => .line 0 one
    | #[start, stop] => .line (stop - start) start
    | _ => .through ⟨values⟩
  else .line 1 0

/-- The two numbers of an attribute. If there is only one, it counts twice. -/
private def pair (element : Element) (name : String) (otherwise : Float) : Float × Float :=
  match (element.value? name).bind (read? numbers) with
  | some #[both] => (both, both)
  | some #[across, down] => (across, down)
  | _ => (otherwise, otherwise)

private def kernel? (element : Element) (bench : Bench) : Option Pixels.Kernel := do
  let (columns, rows) := pair element "order" 3
  let (columns, rows) := (columns.toUInt64.toNat, rows.toUInt64.toNat)
  let weights ← read? numbers (← element.value? "kernelMatrix")
  guard (0 < columns && columns ≤ 32 && 0 < rows && rows ≤ 32 && weights.size == columns * rows)
  let number (name : String) : Option Float := (element.value? name).bind (read? number)
  let sum := weights.foldl (· + ·) 0
  let divisor := ((number "divisor").filter (· != 0)).getD (if sum == 0 then 1 else sum)
  let edge := element.value "edgeMode"
  let step (scale : Float) : Nat := max 1 scale.round.toUInt64.toNat
  return {
    columns, rows, weights := weights.map (· / divisor)
    column := min (columns - 1) ((number "targetX").elim (columns / 2) (·.toUInt64.toNat))
    row := min (rows - 1) ((number "targetY").elim (rows / 2) (·.toUInt64.toNat))
    stepAcross := step bench.across, stepDown := step bench.down
    more := (number "bias").getD 0, goesOn := edge == "" || edge == "duplicate", repeats := edge == "wrap"
    keepsAlpha := element.value "preserveAlpha" == "true" }

private def light? (element : Element) (bench : Bench) : Option Pixels.Light := do
  let source ← element.children.find? fun child => ["feDistantLight", "fePointLight", "feSpotLight"].contains child.name
  let number (name : String) (otherwise : Float := 0) : Float := ((source.value? name).bind (read? number)).getD otherwise
  let radians (degrees : Float) : Float := degrees / 57.29577951308232
  let across (value : Float) : Float := (value - bench.area.left) * bench.across
  let down (value : Float) : Float := (value - bench.area.low) * bench.down
  let up (value : Float) : Float := value * (bench.across * bench.down).sqrt
  let (x, y, z) := (across (number "x"), down (number "y"), up (number "z"))
  return match source.name with
    | "feDistantLight" =>
      let (turn, rise) := (radians (number "azimuth"), radians (number "elevation"))
      .far (turn.cos * rise.cos) (turn.sin * rise.cos) rise.sin
    | "fePointLight" => .near x y z
    | _ =>
      let edge := (source.value? "limitingConeAngle").elim (-1) fun _ => (radians (number "limitingConeAngle")).abs.cos
      let (toX, toY, toZ) := (across (number "pointsAtX"), down (number "pointsAtY"), up (number "pointsAtZ"))
      .lamp x y z toX toY toZ (number "specularExponent" 1) edge

/-! ## Doing them -/

/-- How far something reaches after some steps, as Inkscape has it. `box?` is what lengths are parts of, if they are. -/
private def reached (steps : Array Element) (box? : Option Rectangle) (bound : Rectangle) : Rectangle :=
  steps.foldl (init := bound) fun bound step =>
    let scaled (right down : Float) : Float × Float := box?.elim (right, down) fun box => (right * box.width, down * box.height)
    let grown (part : Float) (name : String) (otherwise : Float) : Rectangle :=
      let (right, down) := pair step name otherwise
      let (right, down) := scaled (part * right) (part * down)
      { left := bound.left - right, low := bound.low - down, right := bound.right + right, high := bound.high + down }
    let moved (bound : Rectangle) (otherwise : Float) : Rectangle :=
      let number (name : String) : Float := ((step.value? name).bind (read? number)).getD otherwise
      let (right, down) := scaled (number "dx") (number "dy")
      bound.join { left := bound.left + right, low := bound.low + down, right := bound.right + right, high := bound.high + down }
    match step.name with
    | "feGaussianBlur" => grown 2.4 "stdDeviation" 0
    | "feOffset" => moved bound 0
    | "feDropShadow" => moved (grown 2.4 "stdDeviation" 2) 2
    | "feMorphology" => if step.value "operator" == "dilate" then grown 1 "radius" 0 else bound
    | _ => bound

/-- What the steps of a filter have made so far. -/
private structure Progress where
  /-- What later steps ask for by its name. -/
  named : Std.HashMap String Made := {}
  last : Made

/-- Whether a step takes what has a name. -/
private def takes (element : Element) (name : String) : Bool :=
  element.value "in" == name || element.value "in2" == name || element.children.any (·.value "in" == name)

/-- Does a step of a filter. `around` is what it takes properties from that it lacks. -/
private def step (draw : Draw) (bench : Bench) (around : List Element) (source : Made) (progress : Progress) (element : Element) :
    DrawM Made := do
  let scope ← read
  let property (name : String) : String :=
    ((element :: around).findSome? fun element => (element.value? name).filter (· != "inherit")).getD ""
  let isLight := (property "color-interpolation-filters").toLower != "srgb"
  let input (name : String := "in") (element : Element := element) : Made :=
    match element.value name with
    | "SourceGraphic" => source
    | "SourceAlpha" => { source with parts := #[.pixels (bench.flat source false).shade isLight] }
    | "BackgroundImage" | "BackgroundAlpha" | "FillPaint" | "StrokePaint" => { source with parts := #[] }
    | name => progress.named.getD name progress.last
  let first : Made := input
  let pixels (name : String := "in") : Pixels := bench.flat (input name) isLight
  let made (pixels : Pixels) : Made := { parts := #[.pixels pixels isLight], area := bench.area }
  let number (name : String) (otherwise : Float := 0) : Float := ((element.value? name).bind (read? number)).getD otherwise
  let across (value : Float) : Float := bench.box?.elim value (value * ·.width)
  let down (value : Float) : Float := bench.box?.elim value (value * ·.height)
  let color (name : String) (otherwise : Color) : Color :=
    let value := property name
    if value.toLower == "currentcolor" then scope.style.color else (color? value).getD otherwise
  let flood :=
    let color := color "flood-color" {}
    { color with alpha := color.alpha * ((share? (property "flood-opacity")).getD 1) }
  let area : Rectangle :=
    let side? (name : String) (axis : Axis) : Option Float := match bench.box? with
      | none => scope.length? element name axis
      | some _ => { scope with viewport := (1, 1) }.length? element name axis
    let left := (side? "x" .across).elim bench.area.left fun x => bench.box?.elim x (fun box => box.left + x * box.width)
    let top := (side? "y" .down).elim bench.area.low fun y => bench.box?.elim y (fun box => box.low + y * box.height)
    { left, low := top, right := left + ((side? "width" .across).map across).getD bench.area.width
      high := top + ((side? "height" .down).map down).getD bench.area.height }
  let blur (pixels : Pixels) (otherwise : Float) : Pixels :=
    let (right, low) := pair element "stdDeviation" otherwise
    pixels.blurred (across (max 0 right) * bench.across) (down (max 0 low) * bench.down)
  let result : Made ← match element.name with
    | "feGaussianBlur" =>
      let (right, low) := pair element "stdDeviation" 0
      pure (if max right low ≤ 0 then first else made (blur pixels 0))
    | "feOffset" => pure (bench.moved (across (number "dx")) (down (number "dy")) first)
    | "feDropShadow" =>
      let (right, low) := (across (number "dx" 2) * bench.across, down (number "dy" 2) * bench.down)
      let shadow := (blur (bench.flat first false).shade 2).shifted right low
      let { red, green, blue, .. } := flood
      let shadow := { shadow.withAlpha (shadow.alphaAt · * flood.alpha) with red, green, blue }
      pure { first with parts := lay isLight first.parts #[.pixels shadow false] }
    | "feFlood" =>
      let items : Array Item := #[.shape (bench.onPage bench.area) .nonzero (some (.solid flood)) none]
      pure { parts := #[.items items (.mk fun _ => .filled bench.width bench.height flood)], area := bench.area }
    | "feMerge" =>
      let parts := (element.all "feMergeNode").foldl (init := #[]) fun below node => lay isLight (input "in" node).parts below
      pure { parts, area := bench.area }
    | "feBlend" =>
      pure <| match blendMode? (element.value "mode") with
        | none | some .normal => { first with parts := lay isLight first.parts (input "in2").parts }
        | some mode => made (Pixels.blended mode pixels (pixels "in2"))
    | "feComposite" =>
      let how? : Option Pixels.Composite := match element.value "operator" with
        | "in" => some .inside
        | "out" => some .outside
        | "atop" => some .atop
        | "xor" => some .either
        | "lighter" => some .sum
        | "arithmetic" => some (.arithmetic (number "k1") (number "k2") (number "k3") (number "k4"))
        | _ => none
      pure <| match how? with
        | none => { first with parts := lay isLight first.parts (input "in2").parts }
        | some how => made (Pixels.composed how pixels (pixels "in2"))
    | "feColorMatrix" =>
      let change : Change := match element.value "type" with
        | "saturate" => .mix ⟨saturation (number "values" 1)⟩
        | "hueRotate" => .mix ⟨hues (number "values")⟩
        | "luminanceToAlpha" => .mix ⟨.replicate 15 0 ++ #[0.2125, 0.7154, 0.0721, 0, 0]⟩
        | _ => (((element.value? "values").bind (read? numbers)).filter (·.size == 20)).elim .nothing (.mix ⟨·⟩)
      bench.changed change isLight first
    | "feComponentTransfer" =>
      let curve (name : String) : Curve := ((element.all name).back?).elim (.line 1 0) curveOf
      bench.changed (.each (curve "feFuncR") (curve "feFuncG") (curve "feFuncB") (curve "feFuncA")) isLight first
    | "feMorphology" =>
      let (right, low) := pair element "radius" 0
      let count (reach : Float) : Nat := reach.round.toUInt64.toNat
      let (right, low) := (count (across right * bench.across), count (down low * bench.down))
      pure (made (pixels.grown (element.value "operator" == "dilate") right low))
    | "feTile" => pure (made (pixels.tiled (bench.inPixels first.area)))
    | "feTurbulence" =>
      let (right, low) := pair element "baseFrequency" 0
      pure (made (Noise.pixels {
        across := right, down := low, octaves := (number "numOctaves" 1).toUInt64.toNat, seed := (number "seed").toInt64.toInt
        isCloudy := element.value "type" == "fractalNoise"
        tile? := if element.value "stitchTiles" == "stitch" then some (area.left, area.low, area.width, area.height) else none }
        bench.width bench.height fun column row =>
          (bench.area.left + (column.toFloat + 0.5) / bench.across, bench.area.low + (row.toFloat + 0.5) / bench.down)))
    | "feImage" =>
      let address := element.value "href"
      let draw (element : Element) : DrawM (Array Item) := withReader ({ · with forLatex := false }) (draw element)
      let (items, place) ← match address.dropPrefix? "#" with
        | some name => do
          let name := name.toString
          let some named := (scope.source.named[name]?).filter fun _ => !scope.users.contains name | pure (#[], {})
          pure (← withReader (·.inside name named) (draw named.element), bench.moving area.left area.low)
        | none =>
          let sides := #[("x", area.left), ("y", area.low), ("width", area.width), ("height", area.height)].map fun (name, side) =>
            (name, toString side)
          let attributes := sides ++ element.attributes.filter fun (name, _) => name == "href" || name == "preserveAspectRatio"
          pure (← draw { element with name := "image", attributes, children := #[] }, {})
      pure { parts := #[← bench.drawn (items.flatMap (·.moved place))], area := bench.area }
    | "feConvolveMatrix" => pure ((kernel? element bench).elim first fun kernel => made (pixels.convolved kernel))
    | "feDisplacementMap" =>
      let channel (name : String) : Nat := match element.value name with | "R" => 0 | "G" => 1 | "B" => 2 | _ => 3
      let scale := number "scale"
      let (right, low) := (across scale * bench.across, down scale * bench.down)
      let displaced := (bench.flat first false).displaced (pixels "in2") right low
      pure { parts := #[.pixels (displaced (channel "xChannelSelector") (channel "yChannelSelector")) false], area := bench.area }
    | "feDiffuseLighting" | "feSpecularLighting" =>
      let shines := element.name == "feSpecularLighting"
      let color := color "lighting-color" { red := 1, green := 1, blue := 1 }
      let color := if isLight then Change.toLight.tint color else color
      let height := number "surfaceScale" 1 * (bench.across * bench.down).sqrt
      let strength := number (if shines then "specularConstant" else "diffuseConstant") 1
      let gloss? := if shines then some (number "specularExponent" 1) else none
      pure <| (light? element bench).elim { first with parts := #[] } fun light =>
        made (pixels.lit light color height strength gloss?)
    | name =>
      remark s!"the step {name} of a filter is left out"
      pure first
  /- Steps that show the same thing several times would make more and more parts. -/
  let result := if result.parts.size > 64 then made (bench.flat result isLight) else result
  return bench.cut area { result with area }

/-- Applies the steps of a filter to some items. It doesn't leave an area, which is in the space that lengths are in. -/
private def apply (draw : Draw) (filter : Element) (around : List Element) (area box : Rectangle) (items : Array Item) :
    DrawM (Array Item) := do
  let { matrix, .. } ← read
  let { density, room, .. } ← get
  if !(area.width > 0 && area.height > 0) then return #[]
  let some back := matrix.inverse? | return items
  let steps := filter.children.filter (·.name.startsWith "fe")
  if steps.isEmpty then return #[]
  /- What takes far more steps than usual gets fewer pixels. -/
  let cost := max 1 (steps.foldl (fun count step => count + 1 + step.children.size) 0 / 32)
  let most := min 2500000 (room / 8) / cost
  let scale := min (density * matrix.scaleFactor) (most.toFloat / (area.width * area.height)).sqrt
  /- So that groups of 8 pixels can become one. -/
  let count (length : Float) : Nat := 8 * max 1 (min 2500 (length * scale / 8).ceil.toUInt64.toNat)
  let (width, height) := (count area.width, count area.height)
  modify ({ · with room := room - width * height * cost })
  let (across, down) := (width.toFloat / area.width, height.toFloat / area.height)
  let bench : Bench := {
    area, width, height, across, down, matrix
    toPixels := back * .translate (-area.left) (-area.low) * .scale across down
    box? := if filter.value "primitiveUnits" == "objectBoundingBox" then some box else none }
  let source : Made := { parts := #[← bench.drawn items], area }
  let { last, .. } ← steps.zipIdx.foldlM (init := ({ last := source } : Progress)) fun progress (element, index) => do
    let made ← step draw bench (filter :: around) source progress element
    let named := (element.value? "result").elim progress.named (progress.named.insert · made)
    let isNeeded (name : String) : Bool := (steps.extract (index + 1) steps.size).any (takes · name)
    return { named := named.filter fun name _ => isNeeded name, last := made }
  let isGiven := filter.value "filterUnits" == "userSpaceOnUse" && ["x", "y", "width", "height"].all (filter.value? · |>.isSome)
  let own := (Area.ofItems (items.flatMap (·.moved back))).getD area
  bench.shown (if isGiven then area else reached steps bench.box? own) last

/-! ## Style sheets -/

/-- The functions in a value, each with what is in its parentheses. -/
private def functionsIn (value : String) : List (String × String) :=
  go value.toList 0 "" ""
where
  go : List Char → Nat → String → String → List (String × String)
    | [], _, _, _ => []
    | '(' :: rest, 0, name, _ => go rest 1 name ""
    | '(' :: rest, depth + 1, name, inside => go rest (depth + 2) name (inside.push '(')
    | ')' :: rest, 1, name, inside => (name.trimAscii.toString.toLower, inside.trimAscii.toString) :: go rest 0 "" ""
    | ')' :: rest, depth, name, inside => go rest (depth - 1) name (inside.push ')')
    | char :: rest, 0, name, inside => go rest 0 (name.push char) inside
    | char :: rest, depth, name, inside => go rest depth name (inside.push char)

/-- The words of a text. A function with its arguments is one word. -/
private def wordsOf (text : String) : List String :=
  (go text.toList 0 "").filter (!·.isEmpty)
where
  go : List Char → Nat → String → List String
    | [], _, word => [word]
    | char :: rest, depth, word =>
      if depth == 0 && char.isWhitespace then word :: go rest 0 ""
      else go rest (if char == '(' then depth + 1 else if char == ')' then depth - 1 else depth) (word.push char)

/-- The step that a function in a style sheet stands for, and how far it can reach beyond what it is for. -/
private def stepOf? (style : Style) (name arguments : String) : Option (Element × Float) := do
  let element (name : String) (attributes : List (String × String)) (children : List Element := []) : Element :=
    { name, attributes := attributes.toArray, children := children.toArray }
  let share (otherwise : Float) : Float := ((read? length arguments).map (·.units 0 1)).getD otherwise
  let matrix (values : Array Float) : Element :=
    element "feColorMatrix" [("values", " ".intercalate (values.map toString).toList)]
  let transfer (names : List String) (attributes : List (String × String)) : Element :=
    element "feComponentTransfer" [] (names.map (element · attributes))
  let colors := ["feFuncR", "feFuncG", "feFuncB"]
  let line (slope start : Float) : List (String × String) :=
    [("type", "linear"), ("slope", toString slope), ("intercept", toString start)]
  match name with
  | "blur" =>
    let size := ((read? length arguments).map (·.units style.fontSize 0)).getD 0
    return (element "feGaussianBlur" [("stdDeviation", toString size)], 3 * size)
  | "drop-shadow" =>
    let words := wordsOf arguments
    let lengths := (words.filterMap (read? length)).map (·.units style.fontSize 0)
    let color := (words.filter fun word => (read? length word).isNone).head?.getD "currentcolor"
    let (right, down) := (← lengths[0]?, ← lengths[1]?)
    let blur := (lengths[2]?).getD 0
    let attributes := [("dx", toString right), ("dy", toString down), ("stdDeviation", toString blur), ("flood-color", color)]
    return (element "feDropShadow" attributes, 3 * blur + max right.abs down.abs)
  | "brightness" => return (transfer colors (line (share 1) 0), 0)
  | "contrast" => return (transfer colors (line (share 1) (0.5 - 0.5 * share 1)), 0)
  | "invert" => return (transfer colors [("type", "table"), ("tableValues", s!"{share 1} {1 - share 1}")], 0)
  | "opacity" => return (transfer ["feFuncA"] [("type", "table"), ("tableValues", s!"0 {share 1}")], 0)
  | "saturate" => return (matrix (saturation (share 1)), 0)
  | "grayscale" =>
    let rest := 1 - min 1 (share 1)
    return (matrix #[
      0.2126 + 0.7874 * rest, 0.7152 - 0.7152 * rest, 0.0722 - 0.0722 * rest, 0, 0,
      0.2126 - 0.2126 * rest, 0.7152 + 0.2848 * rest, 0.0722 - 0.0722 * rest, 0, 0,
      0.2126 - 0.2126 * rest, 0.7152 - 0.7152 * rest, 0.0722 + 0.9278 * rest, 0, 0,
      0, 0, 0, 1, 0], 0)
  | "sepia" =>
    let rest := 1 - min 1 (share 1)
    return (matrix #[
      0.393 + 0.607 * rest, 0.769 - 0.769 * rest, 0.189 - 0.189 * rest, 0, 0,
      0.349 - 0.349 * rest, 0.686 + 0.314 * rest, 0.168 - 0.168 * rest, 0, 0,
      0.272 - 0.272 * rest, 0.534 - 0.534 * rest, 0.131 + 0.869 * rest, 0, 0,
      0, 0, 0, 1, 0], 0)
  | "hue-rotate" => return (matrix (hues ((read? length arguments).getD { value := 0 }).degrees), 0)
  | _ => none

/-- Does what the property `filter` says, one filter after the other. If one of them isn't there, none counts, as in browsers. -/
def filtered (draw : Draw) (value : String) (items : Array Item) : DrawM (Array Item) := do
  let scope ← read
  let functions := functionsIn value
  let named (name arguments : String) : Option String :=
    if name == "url" then some ((withoutMarks arguments).dropWhile (· == '#')).toString else none
  let filters ← functions.mapM fun (name, arguments) => do match named name arguments with
    | some name => return (← find? name ["filter"]).map (some ·, name)
    | none => return some (none, "")
  if filters.any (·.isNone) then return items
  (functions.zip filters).foldlM (init := items) fun items ((name, arguments), filter?) => do
    let some box ← boxOf items | return items
    match filter? with
    | some (some named, _) =>
      /- A line that is straight across has no height for a filter to be a part of. -/
      let isOnPage := named.element.value "filterUnits" == "userSpaceOnUse"
      if !isOnPage && !(box.width > 0 && box.height > 0) then return items
      apply draw named.element named.around (scope.frame named.element isOnPage box) box items
    | _ =>
      let some (step, reach) := stepOf? scope.style name arguments | return items
      let some back := scope.matrix.inverse? | return items
      let some bound := Area.bound items | return items
      let { left, low, right, high } := bound.transform back
      let area : Rectangle := { left := left - reach, low := low - reach, right := right + reach, high := high + reach }
      let filter : Element := { name := "filter", attributes := #[("color-interpolation-filters", "sRGB")], children := #[step] }
      apply draw filter [] area box items

end Svg
