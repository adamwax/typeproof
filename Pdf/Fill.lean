import Pdf.Canvas
import Pdf.Mesh

/-! Painting regions, whether with a colour, a gradient, or a pattern of tiles. -/

namespace Pdf

/-- The smallest rectangle that holds a path and its control points. -/
def Path.bounds (path : Path) : Rectangle :=
  let infinity : Float := 1 / 0
  go 0 infinity infinity (-infinity) (-infinity)
where
  /-- A plot can have a hundred thousand points, so this makes no rectangle for each of them. -/
  go (index : Nat) (left low right high : Float) : Rectangle :=
    if h : index < path.size then
      match path[index] with
      | .move x y | .line x y => go (index + 1) (min left x) (min low y) (max right x) (max high y)
      | .curve x₁ y₁ x₂ y₂ x y =>
        go (index + 1) (min (min left x₁) (min x₂ x)) (min (min low y₁) (min y₂ y)) (max (max right x₁) (max x₂ x)) (max (max high y₁) (max y₂ y))
      | .close => go (index + 1) left low right high
    else { left, low, right, high }

def Matrix.shift (dx dy : Float) (m : Matrix) : Matrix := { m with e := m.e + dx, f := m.f + dy }

def Path.shift (dx dy : Float) (path : Path) : Path := path.transform (.translate dx dy)

def Paint.shift (dx dy : Float) : Paint → Paint
  | .solid color => .solid color
  | .linear x₀ y₀ x₁ y₁ stops => .linear (x₀ + dx) (y₀ + dy) (x₁ + dx) (y₁ + dy) stops
  | .radial x₀ y₀ r₀ x₁ y₁ r₁ stops place => .radial x₀ y₀ r₀ x₁ y₁ r₁ stops (place.shift dx dy)

/-- The same command, a little way off. -/
def Command.shift (dx dy : Float) : Command → Command
  | .clip path rule => .clip (path.shift dx dy) rule
  | .fill path rule paint => .fill (path.shift dx dy) rule (paint.shift dx dy)
  | .stroke path pen paint => .stroke (path.shift dx dy) pen (paint.shift dx dy)
  | .glyph index place paint => .glyph index (place.shift dx dy) (paint.shift dx dy)
  | .stamp index place fill? stroke? => .stamp index (place.shift dx dy) fill? stroke?
  | .text run font paint => .text { run with place := run.place.shift dx dy } font (paint.shift dx dy)
  | .image index place alpha => .image index (place.shift dx dy) alpha
  | command => command

namespace Canvas

def colorSpaces (context : Context) : Dict := context.file.getDict context.resources "ColorSpace"

def patternMatrix (context : Context) (pattern : Object) : Matrix :=
  (Matrix.ofFloats? (context.file.getFloats pattern.toDict "Matrix")).getD {} * context.base

/-- A pattern repeated more often than this is not worth the time it would take. -/
def mostTiles : Nat := 20000

/-- Paints the tiles that show inside a region. -/
def fillTiles (run : Run) (context : Context) (path : Path) (rule : FillRule) (pattern : Object) (color : Color)
    (alpha : Float) (canvas : Canvas) : Canvas := Id.run do
  let { file, .. } := context
  let dict := pattern.toDict
  let place := patternMatrix context pattern
  let some box := Rectangle.ofFloats? (file.getFloats dict "BBox") | return canvas
  let some inverse := place.inverse? | return canvas
  let step (key : String) (default : Float) : Float :=
    let step := ((file.get dict key).toFloat?.getD 0).abs
    if step == 0 then max default 1e-3 else step
  let across := step "XStep" box.width
  let up := step "YStep" box.height
  let region := (path.bounds.intersect context.bounds).transform inverse
  let first (low high step : Float) : Int := ((low - high) / step).floor.toInt64.toInt + 1
  let left := first region.left box.right across
  let low := first region.low box.high up
  let columns := (((region.right - box.left) / across).ceil.toInt64.toInt - left).toNat
  let rows := (((region.high - box.low) / up).ceil.toInt64.toInt - low).toNat
  if columns * rows > mostTiles then return canvas.leaveOut
  let (cell, canvas) := canvas.collect fun canvas => canvas.nest place fun canvas =>
    let graphics := { canvas.graphics with fill := .plain color, stroke := .plain color, fillAlpha := 1, strokeAlpha := 1 }
    let canvas := { canvas with graphics, ignoresColor := (file.get dict "PaintType").toNat? == some 2 }
    let canvas := canvas.clip (box.path.transform place) .nonzero
    let resources := file.getDict dict "Resources"
    let content := file.streamData pattern
    run { context.withResources resources with base := place } content (canvas.spend (20 + content.size / 64))
  let cost := columns * rows * cell.size
  if cost > canvas.budget then return canvas.leaveOut
  let mut canvas := canvas.spend cost |>.emit .save |>.emit (.clip path rule)
  if alpha != 1 then canvas := canvas.emit (.beginGroup alpha .normal)
  for row in [0:rows] do
    for column in [0:columns] do
      let x := Float.ofInt (left + column) * across
      let y := Float.ofInt (low + row) * up
      canvas := cell.foldl (init := canvas) fun canvas command =>
        canvas.emit (command.shift (place.a * x + place.c * y) (place.b * x + place.d * y))
  if alpha != 1 then canvas := canvas.emit .endGroup
  return canvas.emit .restore

/-- Paints a region with a shading. What a shading does not cover keeps its colour. -/
def fillShading (context : Context) (path : Path) (rule : FillRule) (shading : Object) (place : Matrix)
    (alpha : Float) (canvas : Canvas) : Canvas :=
  let { file, .. } := context
  let box := (Rectangle.ofFloats? (file.getFloats shading.toDict "BBox")).map (·.path.transform place)
  let inside (paint : Canvas → Canvas) : Canvas :=
    let canvas := canvas.emit .save |>.emit (.clip path rule)
    let canvas := box.elim canvas fun box => canvas.emit (.clip box .nonzero)
    (paint canvas).emit .restore
  match Shading.read? file (colorSpaces context) shading place with
  | some { paint, extent } =>
    let paint := paint.withAlpha alpha
    match extent with
    | some (extent, extentRule) => inside (·.emit (.fill extent extentRule paint))
    | none => if box.isNone then canvas.emit (.fill path rule paint) else inside (·.emit (.fill path rule paint))
  | none =>
    match Shading.picture? file (colorSpaces context) shading place (path.bounds.intersect context.bounds) with
    | some (image, place) =>
      let index := canvas.images.size
      inside fun canvas => { canvas.spend (image.width * image.height / 16) with images := canvas.images.push image }
        |>.emit (.image index place alpha)
    | none => canvas

/-- Fills a region with ink. -/
def fillPath (run : Run) (context : Context) (path : Path) (rule : FillRule) (ink : Ink) (alpha : Float)
    (canvas : Canvas) : Canvas :=
  match ink with
  | .plain color => canvas.emit (.fill path rule (.solid (color.withAlpha alpha)))
  | .pattern pattern color =>
    if (context.file.get pattern.toDict "PatternType").toNat? == some 1 then
      canvas.fillTiles run context path rule pattern color alpha
    else
      let shading := context.file.get pattern.toDict "Shading"
      let background := context.file.getFloats shading.toDict "Background"
      let space := ColorSpace.read context.file (colorSpaces context) (shading.toDict.get "ColorSpace") 8
      let canvas := match space, background.isEmpty with
        | some space, false => canvas.emit (.fill path rule (.solid ((space.toColor background).withAlpha alpha)))
        | _, _ => canvas
      canvas.fillShading context path rule shading (patternMatrix context pattern) alpha

/-- The nearest thing to an ink that can be drawn with a pen. -/
def penPaint (context : Context) (ink : Ink) (alpha : Float) : Paint :=
  match ink with
  | .plain color => .solid (color.withAlpha alpha)
  | .pattern pattern color =>
    let shading := (context.file.get pattern.toDict "Shading")
    match Shading.read? context.file (colorSpaces context) shading (patternMatrix context pattern) with
    | some shading => shading.paint.withAlpha alpha
    | none => .solid (color.withAlpha alpha)

def strokePath (context : Context) (path : Path) (canvas : Canvas) : Canvas :=
  let { pen, matrix, stroke, strokeAlpha, .. } := canvas.graphics
  canvas.emit (.stroke path { pen with nib := { matrix with e := 0, f := 0 } } (penPaint context stroke strokeAlpha))

def moveTo (x y : Float) (canvas : Canvas) : Canvas :=
  let matrix := canvas.graphics.matrix
  let left := matrix.applyX x y
  let top := matrix.applyY x y
  { canvas with path := canvas.path.push (.move left top), x := left, y := top, startX := left, startY := top }

def lineTo (x y : Float) (canvas : Canvas) : Canvas :=
  let matrix := canvas.graphics.matrix
  let left := matrix.applyX x y
  let top := matrix.applyY x y
  { canvas with path := canvas.path.push (.line left top), x := left, y := top }

def closePath (canvas : Canvas) : Canvas :=
  if canvas.path.isEmpty then canvas
  else { canvas with path := canvas.path.push .close, x := canvas.startX, y := canvas.startY }

/-- Adds a curve whose first control point is the current point unless one is given. -/
def curveTo (first : Option (Float × Float)) (x₂ y₂ x y : Float) (canvas : Canvas) : Canvas :=
  let matrix := canvas.graphics.matrix
  let (x₁, y₁) := match first with
    | some (x₁, y₁) => (matrix.applyX x₁ y₁, matrix.applyY x₁ y₁)
    | none => (canvas.x, canvas.y)
  let left := matrix.applyX x y
  let top := matrix.applyY x y
  let segment := Segment.curve x₁ y₁ (matrix.applyX x₂ y₂) (matrix.applyY x₂ y₂) left top
  { canvas with path := canvas.path.push segment, x := left, y := top }

def addRectangle (x y width height : Float) (canvas : Canvas) : Canvas :=
  canvas.moveTo x y |>.lineTo (x + width) y |>.lineTo (x + width) (y + height) |>.lineTo x (y + height) |>.closePath

/-- Paints the path built so far, then clips to it if `W` asked for that. -/
def paintPath (run : Run) (context : Context) (fill : Option FillRule) (hasStroke : Bool) (canvas : Canvas) : Canvas :=
  let { path, clipRule, .. } := canvas
  let canvas := { canvas with path := #[], clipRule := none }
  if path.isEmpty then canvas
  else
    let canvas := match fill with
      | some rule => canvas.fillPath run context path rule canvas.graphics.fill canvas.graphics.fillAlpha
      | none => canvas
    let canvas := if hasStroke then canvas.strokePath context path else canvas
    match clipRule with
    | some rule => canvas.clip path rule
    | none => canvas

end Canvas

end Pdf
