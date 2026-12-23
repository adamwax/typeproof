import Std.Data.HashMap
import Std.Data.HashSet
import Web.Command
import Web.Html
import Web.Scene
import Web.Unpack

/-! Turns the drawing of a PDF page into steps for a canvas. -/

namespace Web

/-- What a canvas shows. -/
structure Painted where
  canvas : NodeId
  /-- The size of the canvas in screen pixels. -/
  width : Nat
  height : Nat
  scene : Scene
  /-- Its images that come packed, and how small each may become and still have a pixel for every one of the canvas. -/
  packed : Array (Pdf.Image × Pdf.Grain)

/-- An image that the browser has. -/
structure Loaded where
  id : ImageId
  /-- How many of its pixels the picture takes up, across and down. -/
  width : Float
  height : Float
  /-- How small it was allowed to become. -/
  grain : Pdf.Grain := {}

/-- An image that the browser is making. -/
structure Awaited where
  name : UInt64
  /-- How small it may become. -/
  grain : Pdf.Grain := {}

/-- What the browser keeps for the pages that are drawn: an outline for each glyph, and the images. They go by their names, so the
next PDF finds those that it has, too. -/
structure Painter where
  outlines : Std.HashMap UInt64 PathId := {}
  /-- Images that can be painted. -/
  images : Std.HashMap UInt64 Loaded := {}
  awaited : Std.HashMap ImageId Awaited := {}
  /-- The image that the browser unpacks at the moment. -/
  unpacking : Option ImageId := none
  /-- Images that the browser cannot make. -/
  failed : Std.HashSet UInt64 := {}
  next : Nat := 0
  /-- How many outlines there can be before those go that no page needs. -/
  room : Nat := 4000
  /-- The canvas of each page that has one now, by the name of its viewer and its index there. -/
  painted : Std.HashMap (String × Nat) Painted := {}
deriving Inhabited

namespace Painter

def ink (color : Pdf.Color) : Color :=
  let channel (value : Float) : UInt8 := (value * 255).round.toUInt8
  { red := channel color.red, green := channel color.green, blue := channel color.blue
    alpha := channel color.alpha }

def segment : Pdf.Segment → Segment
  | .move x y => .move x y
  | .line x y => .line x y
  | .curve x₁ y₁ x₂ y₂ x y => .curve x₁ y₁ x₂ y₂ x y
  | .close => .close

def rule : Pdf.FillRule → FillRule
  | .nonzero => .nonzero
  | .evenOdd => .evenOdd

/-- The step that chooses a paint, as it is in the space of its gradient. -/
def choose (color : Color → Draw) (gradient : Gradient → Draw) : Pdf.Paint → Draw
  | .solid one => color (ink one)
  | .linear x₁ y₁ x₂ y₂ stops => gradient (.linear x₁ y₁ x₂ y₂ (stops.map stop))
  | .radial x₁ y₁ r₁ x₂ y₂ r₂ stops _ => gradient (.radial x₁ y₁ r₁ x₂ y₂ r₂ (stops.map stop))
where
  stop (stop : Pdf.GradientStop) : Float × Color := (stop.offset, ink stop.color)

/-- A paint seen from the space that `map` takes the page to. A canvas has only circles, so they stay circles there. -/
def seenFrom (map : Pdf.Matrix) : Pdf.Paint → Pdf.Paint
  | .solid color => .solid color
  | .linear x₁ y₁ x₂ y₂ stops => Pdf.Shading.placeAxis x₁ y₁ x₂ y₂ stops map
  | .radial x₁ y₁ r₁ x₂ y₂ r₂ stops place =>
    let place := place * map
    .radial (place.applyX x₁ y₁) (place.applyY x₁ y₁) (r₁ * place.scaleFactor)
      (place.applyX x₂ y₂) (place.applyY x₂ y₂) (r₂ * place.scaleFactor) stops {}

def blendName : Pdf.BlendMode → String
  | .normal => "source-over"
  | .multiply => "multiply"
  | .screen => "screen"
  | .overlay => "overlay"
  | .darken => "darken"
  | .lighten => "lighten"
  | .colorDodge => "color-dodge"
  | .colorBurn => "color-burn"
  | .hardLight => "hard-light"
  | .softLight => "soft-light"
  | .difference => "difference"
  | .exclusion => "exclusion"
  | .hue => "hue"
  | .saturation => "saturation"
  | .color => "color"
  | .luminosity => "luminosity"

/-- A canvas as large as the part of the page that it is for. -/
structure Layer where
  /-- That part, in screen pixels. -/
  box : Box
  /-- Set if the group on the layer before shows only through this one. -/
  mask : Option Pdf.MaskKind := none

/-- How an outline is set, apart from its place. -/
structure Look where
  matrix : Matrix := {}
  fill? : Option (Pdf.FillRule × Pdf.Color) := none
  stroke? : Option (Pdf.Pen × Pdf.Color) := none
deriving BEq

/-- Steps so far, and what the canvas is set to where that is known. -/
structure Canvas where
  /-- Screen pixels for each point. -/
  scale : Float
  layer : Layer
  /-- The layers that wait until this one is done, newest first. -/
  below : List Layer := []
  steps : Array Draw := #[]
  matrix : Option Matrix := none
  fill : Option Draw := none
  ink : Option Draw := none
  pen : Option Pdf.Pen := none
  /-- Outlines that are set alike and can be painted together, and how they are set. -/
  run : Array (PathId × Float × Float) := #[]
  look : Look := {}

namespace Canvas

def add (canvas : Canvas) (step : Draw) : Canvas := { canvas with steps := canvas.steps.push step }

def moveTo (canvas : Canvas) (matrix : Matrix) : Canvas :=
  if canvas.matrix == some matrix then canvas
  else { canvas.add (.setTransform matrix) with matrix := some matrix }

def paint (canvas : Canvas) (paint : Pdf.Paint) : Canvas :=
  let step := choose .fillColor .fillGradient paint
  if canvas.fill == some step then canvas
  else { canvas.add step with fill := some step }

/-- Chooses what lines are drawn with, apart from the shape of the nib. -/
def hold (canvas : Canvas) (pen : Pdf.Pen) (paint : Pdf.Paint) : Canvas :=
  let step := choose .strokeColor .strokeGradient paint
  let canvas := if canvas.ink == some step then canvas else { canvas.add step with ink := some step }
  let width := if pen.width == 0 then 1 / canvas.scale else pen.width
  let pen := { pen with width, nib := {} }
  if canvas.pen == some pen then canvas
  else { canvas with
    pen := some pen
    steps := canvas.steps ++ #[.lineWidth width,
      .lineCap (match pen.cap with | .butt => .butt | .round => .round | .square => .square),
      .lineJoin (match pen.join with | .miter => .miter | .round => .round | .bevel => .bevel),
      .miterLimit pen.miterLimit, .lineDash pen.dash pen.dashPhase] }

/-- Paints the outlines that have been put off. -/
def flush (canvas : Canvas) : Canvas :=
  let { run, look := { matrix, fill?, stroke? }, .. } := canvas
  if run.isEmpty then canvas
  else
    let canvas := { canvas with run := #[] }.moveTo matrix
    let canvas := match fill? with
      | some (_, color) => canvas.paint (.solid color)
      | none => canvas
    let canvas := match stroke? with
      | some (pen, color) => canvas.hold pen (.solid color)
      | none => canvas
    canvas.add (.paintPaths (fill?.map (rule ·.1)) stroke?.isSome run)

/-- Takes what `place` puts on the page to the canvas. -/
def placed (canvas : Canvas) (place : Pdf.Matrix) : Matrix :=
  let { scale, layer, .. } := canvas
  { a := place.a * scale, b := place.b * scale, c := place.c * scale, d := place.d * scale
    e := place.e * scale - layer.box.x, f := place.f * scale - layer.box.y }

/-- Moves to the space that `place` puts on the page. -/
def within (canvas : Canvas) (place : Pdf.Matrix) : Canvas := canvas.moveTo (canvas.placed place)

/-- The page's own coordinates, in points. -/
def onPage (canvas : Canvas) : Canvas := canvas.flush.within {}

/-- Puts off an outline, together with others of the same size, slant, and colours. -/
def stamp (canvas : Canvas) (outline : PathId) (place : Pdf.Matrix) (fill? : Option (Pdf.FillRule × Pdf.Color))
    (stroke? : Option (Pdf.Pen × Pdf.Color)) : Canvas :=
  let area := place.determinant
  if area == 0 then canvas
  else
    let look : Look := { matrix := canvas.placed { place with e := 0, f := 0 }, fill?, stroke? }
    let canvas := if canvas.run.isEmpty || canvas.look == look then canvas else canvas.flush
    let x := (place.d * place.e - place.c * place.f) / area
    let y := (place.a * place.f - place.b * place.e) / area
    { canvas with run := canvas.run.push (outline, x, y), look }

def fillPath (canvas : Canvas) (path : Pdf.Path) (rule_ : Pdf.FillRule) (paint : Pdf.Paint) : Canvas :=
  let canvas := canvas.onPage.add (.path (path.map segment))
  let canvas := match paint with
    | .radial (place := place) .. => canvas.within place
    | _ => canvas
  (canvas.paint paint).add (.fill (rule rule_))

def stroke (canvas : Canvas) (path : Pdf.Path) (pen : Pdf.Pen) (paint : Pdf.Paint) : Canvas :=
  let canvas := (canvas.onPage.add (.path (path.map segment))).within pen.nib
  (canvas.hold pen ((pen.nib.inverse?.map (seenFrom · paint)).getD paint)).add .stroke

/-- Cuts off what is painted outside of a path from now on. An upright rectangle goes to the next whole pixels, because what just
fits into it would otherwise have its blurred edges blurred once more. -/
def clip (canvas : Canvas) (path : Pdf.Path) (rule_ : Pdf.FillRule) : Canvas :=
  let { scale, .. } := canvas
  let whole (box : Pdf.Rectangle) : Pdf.Rectangle :=
    let { left, low, right, high } := (box.transform (.scale scale scale)).widen (-1 / 256)
    ({ left := left.floor, low := low.floor, right := right.ceil, high := high.ceil } : Pdf.Rectangle).transform (.scale (1 / scale) (1 / scale))
  let path := (Pdf.Rectangle.ofPath? path).elim path fun box => (whole box).path
  (canvas.onPage.add (.path (path.map segment))).add (.clip (rule rule_))

/-- How large text is set that the file has no font for, before it is scaled to its place. Browsers
round small sizes. -/
def textSize : Nat := 100

/-- A font of the browser's own that looks like the one the file names. -/
def nearestFont (font : Pdf.SystemFont) : String :=
  let family := if font.isMonospaced then "monospace" else if font.isSerif then "serif" else "sans-serif"
  s!"{if font.isItalic then "italic " else ""}{if font.isBold then "bold " else ""}{textSize}px {family}"

def text (canvas : Canvas) (span : Pdf.TextSpan) (font : Pdf.SystemFont) (paint : Pdf.Paint) : Canvas :=
  let place := ({ a := 1 / textSize.toFloat, d := -1 / textSize.toFloat } : Pdf.Matrix) * span.place
  let canvas := canvas.flush.within place
  let paint := (place.inverse?.map (seenFrom · paint)).getD paint
  ((canvas.paint paint).add (.font (nearestFont font))).add (.text span.text 0 0)

/-- Forgets what the canvas is set to, as after `restore`. -/
def unknown (canvas : Canvas) : Canvas := { canvas with matrix := none, fill := none, ink := none, pen := none }

/-- Whether the pixels of an image run into each other. Once they are four times as large on the screen they are squares,
unless the file asks for the other. -/
def isSmooth (canvas : Canvas) (image : Pdf.Image) (place : Pdf.Matrix) : Bool :=
  image.isSmooth || place.scaleFactor * canvas.scale < 4 * (image.width * image.height).toFloat.sqrt

/-- The part of a layer that shows some of the page, in whole pixels, of which there is at least one. -/
def cut (canvas : Canvas) (part : Pdf.Rectangle) : Box :=
  let { scale, layer := { box, .. }, .. } := canvas
  let x := max box.x (part.left * scale).floor
  let y := max box.y (part.low * scale).floor
  { x, y
    width := max 1 (min (part.right * scale).ceil (box.x + box.width) - x)
    height := max 1 (min (part.high * scale).ceil (box.y + box.height) - y) }

/-- Starts a layer. Once it is done it goes onto this one with that opacity and blend mode. -/
def beginLayer (canvas : Canvas) (layer : Layer) (alpha : Float) (blend : String) : Canvas :=
  let isRead := layer.mask == some .luminosity
  let canvas := ((canvas.flush.add .save).add (.setTransform {})).add (.alpha alpha)
  let canvas := (canvas.add (.blend blend)).add
    (.beginLayer layer.box.width.toUInt64.toNat layer.box.height.toUInt64.toNat isRead)
  { canvas.unknown with layer, below := canvas.layer :: canvas.below }

def endLayer (canvas : Canvas) : Canvas :=
  match canvas.below with
  | [] => canvas
  | layer :: below =>
    let { x, y, .. } := canvas.layer.box
    let canvas := canvas.flush.add (.endLayer (x - layer.box.x) (y - layer.box.y))
    { (canvas.add .restore).unknown with layer, below }

/-- Starts the mask of the group on this layer. Where nothing is painted, it is black. -/
def beginMask (canvas : Canvas) (kind : Pdf.MaskKind) : Canvas :=
  let { box, .. } := canvas.layer
  let canvas := canvas.beginLayer { box, mask := some kind } 1 "destination-in"
  match kind with
  | .alpha => canvas
  | .luminosity => (canvas.paint (.solid {})).add (.fillRect { box with x := 0, y := 0 })

def endGroup (canvas : Canvas) : Canvas :=
  match canvas.layer.mask with
  | none => canvas.endLayer
  | some .alpha => canvas.endLayer.endLayer
  | some .luminosity => (canvas.flush.add .brightnessToAlpha).endLayer.endLayer

end Canvas

/-- What stands in the place of an image until it is there. -/
def waitingInk : Pdf.Color := { red := 0.92, green := 0.92, blue := 0.92 }

/-- Makes sure that the browser has the outlines of a page, and its images apart from those that come packed. -/
def load (painter : Painter) (drawing : Pdf.Drawing) : Painter × Array Command :=
  let (painter, commands) := drawing.glyphs.foldl (init := (painter, (#[] : Array Command)))
    fun (painter, commands) { name, outline } =>
      if painter.outlines.contains name then (painter, commands)
      else
        let id := painter.next
        ({ painter with outlines := painter.outlines.insert name id, next := id + 1 },
          commands.push (.savePath id (outline.map segment)))
  drawing.images.foldl (init := (painter, commands)) fun (painter, commands) { name, width, height, data, .. } =>
    let { images, awaited, failed, next := id, .. } := painter
    if images.contains name || failed.contains name || awaited.any fun _ image => image.name == name then (painter, commands)
    else match data with
      | .rgba pixels =>
        ({ painter with images := images.insert name { id, width := width.toFloat, height := height.toFloat }, next := id + 1 },
          commands.push (.createImage id width height pixels))
      | .jpeg file =>
        ({ painter with awaited := awaited.insert id { name }, next := id + 1 }, commands.push (.decodeImage id "image/jpeg" file))
      | .packed _ => (painter, commands)

/-- The part of the page where a group can be seen, given the commands after its start. What it paints is taken to fill the
clip that holds then. -/
def reach (page : Pdf.Rectangle) (commands : Subarray Pdf.Command) : Pdf.Rectangle := Id.run do
  let nowhere : Pdf.Rectangle := { left := page.right, low := page.high, right := page.left, high := page.low }
  let mut (content, seen) := (page, nowhere)
  let mut clips := [page]
  let mut depth := 0
  for command in commands do
    let clip := clips.headD page
    match command with
    | .save => clips := clip :: clips
    | .restore => clips := clips.tail
    | .clip path _ => clips := clip.intersect path.bounds :: clips.tail
    | .blend _ => pure ()
    | .beginGroup .. => depth := depth + 1
    | .beginMask _ => if depth == 0 then (content, seen) := (seen, nowhere)
    | .endGroup =>
      if depth == 0 then break
      depth := depth - 1
    | _ => seen := seen.join clip
  return content.intersect seen

/-- Carries out commands of a drawing. None of them paints outside of `bounds`. -/
private def carryOut (painter : Painter) (drawing : Pdf.Drawing) (bounds : Pdf.Rectangle) (commands : Array Pdf.Command)
    (canvas : Canvas) : Canvas :=
  let outlines := drawing.glyphs.map fun glyph => painter.outlines.getD glyph.name 0
  (commands.size.fold (init := canvas) fun index _ canvas =>
    match commands[index] with
    | .save => canvas.flush.add .save
    | .restore => (canvas.flush.add .restore).unknown
    | .clip path rule => canvas.clip path rule
    | .blend mode => canvas.flush.add (.blend (blendName mode))
    | .fill path rule paint => canvas.fillPath path rule paint
    | .stroke path pen paint => canvas.stroke path pen paint
    | .glyph glyph place (.solid color) => canvas.stamp (outlines.getD glyph 0) place (some (.nonzero, color)) none
    | .stamp glyph place fill? stroke? => canvas.stamp (outlines.getD glyph 0) place fill? stroke?
    | .glyph glyph place paint =>
      let outline : Pdf.Path := (drawing.glyphs[glyph]?.map (·.outline)).getD #[]
      canvas.fillPath (outline.transform place) .nonzero paint
    | .text span font paint => canvas.text span font paint
    | .image index place alpha => match drawing.images[index]? with
      | none => canvas
      | some image =>
        let whole : Box := { x := 0, y := 0, width := 1, height := 1 }
        match painter.images[image.name]? with
        | some { id, width, height, .. } =>
          let canvas := (canvas.flush.within place).add (.alpha alpha)
          (canvas.add (.image id { whole with width, height } whole (canvas.isSmooth image place))).add (.alpha 1)
        | none =>
          if painter.failed.contains image.name then canvas
          else ((canvas.flush.within place).paint (.solid waitingInk)).add (.fillRect whole)
    | .beginGroup alpha mode =>
      canvas.beginLayer { box := canvas.cut (reach bounds commands[index + 1:]) } alpha (blendName mode)
    | .beginMask kind => canvas.beginMask kind
    | .endGroup => canvas.endGroup).flush

/-- A canvas of this size in screen pixels, before anything is painted on it. -/
private def blank (drawing : Pdf.Drawing) (width height : Nat) (steps : Array Draw) : Canvas where
  scale := width.toFloat / max 1 drawing.width
  layer := { box := { x := 0, y := 0, width := width.toFloat, height := height.toFloat } }
  steps

/-- The steps that paint a page on a canvas of this size in screen pixels. It stays clear where nothing is painted, because
colours do not blend with the paper. -/
def steps (painter : Painter) (drawing : Pdf.Drawing) (width height : Nat) : Array Draw :=
  let bounds : Pdf.Rectangle := { left := 0, low := 0, right := drawing.width, high := drawing.height }
  (painter.carryOut drawing bounds drawing.commands (blank drawing width height #[.resize width height])).steps

/-- The steps that paint a part of a page again, if it can be cut out. -/
def part? (painter : Painter) (scene : Scene) (part : Pdf.Rectangle) (width height : Nat) : Option (Array Draw) := do
  if part.width < 0 then return #[]
  let canvas := blank scene.drawing width height #[]
  -- The edges of shapes are blurred, so they reach into the next pixel.
  let pixel := 1 / canvas.scale
  let box := canvas.cut ((← scene.around? part (2 * pixel)).widen pixel)
  let edges : Pdf.Rectangle := { left := box.x, low := box.y, right := box.x + box.width, high := box.y + box.height }
  let bounds := edges.transform (.scale pixel pixel)
  let steps := #[.save, .setTransform {}, .path (edges.path.map segment), .clip .nonzero, .clearRect box]
  return (painter.carryOut scene.drawing bounds (scene.within (bounds.widen pixel)) { canvas with steps }).steps.push .restore

/-- How small an image may become and still have a pixel for each one of a canvas with so many for a point. -/
def grainAt (image : Pdf.Image) (place : Pdf.Matrix) (scale : Float) : Pdf.Grain :=
  let fit (length : Nat) (x y : Float) : Nat :=
    max 1 (length.toFloat / max 1 ((x * x + y * y).sqrt * scale).ceil).toUInt64.toNat
  { across := fit image.width place.a place.b, down := fit image.height place.c place.d }

/-- The images of a page that come packed, and how small each may become where it is largest. -/
def packedOn (drawing : Pdf.Drawing) (scale : Float) : Array (Pdf.Image × Pdf.Grain) :=
  if drawing.images.all fun image => !image.data matches .packed _ then #[]
  else drawing.commands.foldl (init := #[]) fun found command => match command with
    | .image index place _ => match drawing.images[index]? with
      | some image =>
        if !image.data matches .packed _ then found
        else
          let grain := grainAt image place scale
          match found.findIdx? (·.1.name == image.name) with
          | some earlier => found.modify earlier fun (image, other) => (image, min grain other)
          | none => found.push (image, grain)
      | none => found
    | _ => found

/-- Has a canvas show a page. Where it shows the same already, it stays as it is. -/
def show_ (painter : Painter) (canvas : NodeId) (picture : Picture) (drawing : Pdf.Drawing) : Painter × Array Command :=
  let { viewer, page, width, height, .. } := picture
  let scene := Scene.ofDrawing drawing
  let last? := painter.painted[(viewer, page)]?.filter (·.canvas == canvas)
  let change? := do
    let last ← last?
    guard (last.width == width && last.height == height)
    painter.part? scene (← last.scene.difference? scene) width height
  let steps := change?.getD (painter.steps drawing width height)
  let packed := packedOn drawing (width.toFloat / max 1 drawing.width)
  ({ painter with painted := painter.painted.insert (viewer, page) { canvas, width, height, scene, packed } },
    (if last?.isSome then #[] else #[.listen canvas .contextRestored]) ++ if steps.isEmpty then #[] else #[.draw canvas steps])

/-- Paints the places again where pages show an image. -/
private def repaint (painter : Painter) (name : UInt64) : Array Command :=
  painter.painted.valuesArray.filterMap fun { canvas, width, height, scene, .. } =>
    let { commands, images, .. } := scene.drawing
    let part := if !images.any (·.name == name) then Pdf.Path.bounds #[]
      else commands.size.fold (init := Pdf.Path.bounds #[]) fun index _ part => match commands[index] with
        | .image image .. => if images[image]?.any (·.name == name) then (scene.box? index).elim part part.join else part
        | _ => part
    let steps := (painter.part? scene part width height).getD (painter.steps scene.drawing width height)
    if steps.isEmpty then none else some (.draw canvas steps)

/-- Ends the wait for an image, and says which one that was. Nothing may need it any more by then. -/
private def finish (painter : Painter) (id : ImageId) : Painter × Option Awaited :=
  let { awaited, unpacking, .. } := painter
  ({ painter with awaited := awaited.erase id, unpacking := unpacking.filter (· != id) }, awaited[id]?)

/-- Notes that the browser has made an image, of which the picture takes up so many pixels. Pages that show it get it at once. -/
def arrive (painter : Painter) (id : ImageId) (width height : Float) : Painter × Array Command :=
  match painter.finish id with
  | (painter, some { name, grain }) =>
    let last? := painter.images[name]?
    let painter := { painter with images := painter.images.insert name { id, width, height, grain } }
    (painter, painter.repaint name ++ last?.toArray.map (.forgetImage ·.id))
  | (painter, none) => (painter, #[.forgetImage id])

/-- Notes that the browser cannot make an image. Its place stays empty. -/
def fail (painter : Painter) (id : ImageId) : Painter × Array Command :=
  match painter.finish id with
  | (painter, some { name, .. }) =>
    let painter := { painter with failed := painter.failed.insert name }
    (painter, painter.repaint name)
  | (painter, none) => (painter, #[])

/-- Has the next image unpacked, unless the browser is still busy with one. Each has to be as fine as the page needs it on which it is
largest. The first ones are not there at all, and of those the ones on the pages in the middle of the views, which are listed by viewer. -/
def unpackNext (painter : Painter) (middles : Thunk (List (String × Nat))) : Painter × Array Command :=
  let { images, awaited, unpacking, failed, next := id, painted, .. } := painter
  if unpacking.isSome then (painter, #[])
  else
    let finest (name : UInt64) (grain : Pdf.Grain) : Pdf.Grain := painted.fold (init := grain) fun grain _ { packed, .. } =>
      (packed.find? (·.1.name == name)).elim grain (min grain ·.2)
    -- Of two pages that are just as far, people more often go on to the later one.
    let way (viewer : String) (page : Nat) : Nat :=
      let middle := (middles.get.lookup viewer).getD 0
      if page < middle then 2 * (middle - page) + 1 else 2 * (page - middle)
    let lacking : List (Nat × Pdf.Image × Pdf.Grain) := painted.toList.flatMap fun ((viewer, page), { packed, .. }) =>
      packed.toList.filterMap fun (image, grain) =>
        let grain := finest image.name grain
        if failed.contains image.name || images[image.name]?.any (·.grain == grain) then none
        else some (way viewer page, image, grain)
    match lacking.minOn? fun (way, image, _) => if images.contains image.name then way + 1000000 else way with
    | some (_, { name, data := .packed image, .. }, grain) =>
      ({ painter with awaited := awaited.insert id { name, grain }, unpacking := some id, next := id + 1 },
        #[.unpackImage id (Wire.encode ({ image, grain } : Unpacking))])
    | _ => (painter, #[])

/-- Notes that these canvases are not on the page any more. -/
def forget (painter : Painter) (gone : Array NodeId) : Painter :=
  { painter with painted := painter.painted.filter fun _ page => !gone.contains page.canvas }

/-- Paints a page again whose canvas the browser had lost. -/
def restore (painter : Painter) (canvas : NodeId) : Painter × Array Command :=
  (painter, painter.painted.valuesArray.filterMap fun page =>
    if page.canvas == canvas then some (.draw canvas (painter.steps page.scene.drawing page.width page.height)) else none)

/-- How many pixels of images are kept for pages that have been scrolled out of view. With four bytes for each that is 64 MB. -/
def roomForImages : Float := 2 ^ 24

/-- Lets go of what is on none of these pages, listed by viewer. Of the images on pages that have no canvas now, those stay that there is
room for, first the ones on pages near the view. Outlines are small, so they only go once there are many. -/
def trim (painter : Painter) (viewers : List (String × Std.HashMap Nat Pdf.Drawing)) : Painter × Array Command :=
  let way (viewer : String) (page : Nat) : Nat := painter.painted.fold (init := 1000000) fun way (other, number) _ =>
    if other == viewer then min way ((page - number) + (number - page)) else way
  let pages := (viewers.toArray.flatMap fun (viewer, drawings) =>
    drawings.toArray.map fun (page, drawing) => (way viewer page, drawing)).qsort (·.1 < ·.1)
  let (kept, _) := pages.foldl (init := (({} : Std.HashSet UInt64), roomForImages)) fun kept (way, drawing) =>
    drawing.images.foldl (init := kept) fun (kept, room) { name, .. } =>
      let size := if way == 0 then 0 else painter.images[name]?.elim 0 fun { width, height, .. } => width * height
      if kept.contains name || size > room then (kept, room) else (kept.insert name, room - size)
  let (painter, commands) := painter.images.fold (init := (painter, (#[] : Array Command))) fun (painter, commands) name { id, .. } =>
    if kept.contains name then (painter, commands)
    else ({ painter with images := painter.images.erase name }, commands.push (.forgetImage id))
  let painter := { painter with
    awaited := painter.awaited.filter fun _ { name, .. } => kept.contains name, failed := painter.failed.filter kept.contains }
  if painter.outlines.size ≤ painter.room then (painter, commands)
  else
    let glyphs : Std.HashSet UInt64 := pages.foldl (init := {}) fun shown (_, drawing) =>
      shown.insertMany (drawing.glyphs.map (·.name))
    let (kept, gone) := painter.outlines.fold (init := (({} : Std.HashMap UInt64 PathId), commands)) fun (kept, gone) name outline =>
      if glyphs.contains name then (kept.insert name outline, gone) else (kept, gone.push (.forgetPath outline))
    ({ painter with outlines := kept, room := 2 * kept.size + 4000 }, gone)

end Painter

end Web
