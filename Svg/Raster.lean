import Svg.Blend
import Svg.Fonts

/-!
# Drawing in pixels

Turns a part of a drawing into pixels, for the filters that need them. A pixel gets as much of the colour of an area as the area
covers of it, so edges are smooth.
-/

namespace Svg

open Pdf (Matrix Path FillRule Pen Color GradientStop BlendMode Rectangle)

/-! ## Areas -/

/-- A rectangle of pixels, without the last column and the last row. -/
structure Window where
  left : Nat := 0
  top : Nat := 0
  right : Nat
  bottom : Nat
deriving Inhabited

namespace Window

def width (window : Window) : Nat := window.right - window.left
def height (window : Window) : Nat := window.bottom - window.top

/-- The pixels of a window that an area touches. -/
def within (window : Window) (area : Rectangle) : Window :=
  let place (value : Float) : Nat := value.toUInt64.toNat
  let left := max window.left (place area.left)
  let top := max window.top (place area.low)
  { left, top
    right := max left (min window.right (place area.right.ceil)), bottom := max top (min window.bottom (place area.high.ceil)) }

end Window

/-- How much something covers of each pixel in a window, from 0 to 1. -/
structure Cover where
  window : Window
  data : FloatArray
deriving Inhabited

namespace Cover

@[inline] private def add (cells : FloatArray) (index : USize) (value : Float) : FloatArray :=
  putNumber cells index (numberAt cells index + value)

/-- Adds the part of a line that is in one row. Once the cells of a row are summed up from the left, each has how much of it is to
the right of all lines. `share` is how much of the row's height the line goes through, and `start` is where the row starts. -/
@[inline] private def addPiece (cells : FloatArray) (start : USize) (left right share : Float) : FloatArray :=
  let first := left.floor
  let index := start + first.toUSize
  if right ≤ first + 1 then
    let mean := (left + right) / 2 - first
    add (add cells index (share * (1 - mean))) (index + 1) (share * mean)
  else across left right share cells index (first + 1) 0 0 (right.ceil - first).toUInt64.toNat
where
  /-- `before` is how much of the row was to the right of the line up to here, and `covered` how much of the last cell. -/
  across (left right share : Float) (cells : FloatArray) (index : USize) (x before covered : Float) : Nat → FloatArray
    | 0 => add cells index (share * (1 - covered))
    | count + 1 =>
      let part := min x right - left
      let reached := part * part / (2 * (right - left)) + max 0 (x - right)
      let now := reached - before
      across left right share (add cells index (share * (now - covered))) (index + 1) (x + 1) reached now count

/-- Adds a line that goes down, or one that goes up if `sign` is negative. -/
private def addLine (width height : Float) (stride : USize) (sign x₀ y₀ x₁ y₁ : Float) (cells : FloatArray) : FloatArray :=
  let top := max 0 y₀
  let bottom := min height y₁
  if !(top < bottom) then cells else
  let slope := (x₁ - x₀) / (y₁ - y₀)
  let first := top.floor
  times (bottom.ceil - first).toUInt64.toNat cells fun cells index =>
    let row := first + index.toFloat
    let high := max top row
    let low := min bottom (row + 1)
    let left := max 0 (min width (x₀ + (high - y₀) * slope))
    let right := max 0 (min width (x₀ + (low - y₀) * slope))
    addPiece cells (row.toUSize * stride) (min left right) (max left right) (sign * (low - high))

/-- How much a path covers of the pixels in a window. -/
def ofPath (path : Path) (rule : FillRule) (window : Window) : Cover := Id.run do
  let path := Ps.flattened path (·.near 0.05)
  let some area := Area.ofPath path | return { window := { window with right := window.left }, data := .empty }
  let window := window.within area
  let (left, top) := (window.left.toFloat, window.top.toFloat)
  let (width, height) := (window.width.toFloat, window.height.toFloat)
  /- Lines on the right edge have a cell, too, and one after it. -/
  let stride := window.width + 2
  let mut cells := zeros (stride * window.height)
  let mut start := (0.0, 0.0)
  let mut last := (0.0, 0.0)
  for segment in path.push .close do
    let next := match segment with
      | .move x y | .line x y | .curve _ _ _ _ x y => (x - left, y - top)
      | .close => start
    /- An area is always closed. -/
    let stop := if segment matches .move .. then start else next
    if last.2 < stop.2 then cells := addLine width height stride.toUSize 1 last.1 last.2 stop.1 stop.2 cells
    else if stop.2 < last.2 then cells := addLine width height stride.toUSize (-1) stop.1 stop.2 last.1 last.2 cells
    if segment matches .move .. then start := next
    last := next
  let isEven := rule == .evenOdd
  let data := times window.height (.emptyWithCapacity (window.width * window.height)) fun data row =>
    sum cells isEven data (row * stride.toUSize) 0 window.width
  return { window, data }
where
  sum (cells : FloatArray) (isEven : Bool) (data : FloatArray) (index : USize) (turns : Float) : Nat → FloatArray
    | 0 => data
    | count + 1 =>
      let turns := turns + numberAt cells index
      let share := turns.abs
      let share := if isEven then let part := share - 2 * (share / 2).floor; if part > 1 then 2 - part else part else min 1 share
      sum cells isEven (data.push share) (index + 1) turns count

def whole (window : Window) : Cover := { window, data := times (window.width * window.height) .empty fun data _ => data.push 1 }

/-- Where a pixel is in a window. -/
@[inline] private def place (window : Window) (column row : USize) : USize :=
  (row - window.top.toUSize) * window.width.toUSize + (column - window.left.toUSize)

/-- What is in both of two areas, of which the first is in the window of the second. -/
def both (inner : Cover) (outer? : Option Cover) : Cover :=
  outer?.elim inner fun outer =>
    let { window, data } := inner
    let start := place outer.window window.left.toUSize window.top.toUSize
    let data := times window.height data fun data row => times window.width data fun data column =>
      let index := row * window.width.toUSize + column
      putNumber data index (numberAt data index * numberAt outer.data (start + row * outer.window.width.toUSize + column))
    { window, data }

end Cover

/-! ## Pictures -/

/-- A part of a picture. Each pixel has its red, green and blue, multiplied by how opaque it is, and that. -/
structure Surface where
  window : Window
  data : FloatArray
deriving Inhabited

namespace Surface

def clear (window : Window) : Surface := { window, data := zeros (4 * window.width * window.height) }

@[inline] def read (surface : Surface) (column row : USize) (use : (red green blue alpha : Float) → FloatArray) : FloatArray :=
  let place := 4 * Cover.place surface.window column row
  use (numberAt surface.data place) (numberAt surface.data (place + 1)) (numberAt surface.data (place + 2))
    (numberAt surface.data (place + 3))

/-- Paints an area. `paint` hands on the colour of a pixel, multiplied by how opaque it is, and that. -/
@[inline] def paint (surface : Surface) (cover : Cover)
    (paint : (column row : USize) → ((red green blue alpha : Float) → FloatArray) → FloatArray) : Surface :=
  let { window, data } := surface
  let inside := cover.window
  let data := times inside.height data fun data row => times inside.width data fun data column =>
    let share := numberAt cover.data (row * inside.width.toUSize + column)
    if share < 0.001 then data
    else
      let column := inside.left.toUSize + column
      let row := inside.top.toUSize + row
      paint column row fun red green blue alpha =>
        let place := 4 * Cover.place window column row
        let rest := 1 - alpha * share
        let data := putNumber data place (red * share + numberAt data place * rest)
        let data := putNumber data (place + 1) (green * share + numberAt data (place + 1) * rest)
        let data := putNumber data (place + 2) (blue * share + numberAt data (place + 2) * rest)
        putNumber data (place + 3) (alpha * share + numberAt data (place + 3) * rest)
  { window, data }

/-- Lays a part of a picture over this one, in whose window it is. -/
def lay (surface part : Surface) (cover : Cover) (opacity : Float) (mode : BlendMode) : Surface :=
  if mode == .normal then
    surface.paint cover fun column row use => part.read column row fun red green blue alpha =>
      use (red * opacity) (green * opacity) (blue * opacity) (alpha * opacity)
  else
    let { window, data } := surface
    let inside := cover.window
    let data := times inside.height data fun data row => times inside.width data fun data column =>
      let share := opacity * numberAt cover.data (row * inside.width.toUSize + column)
      let (column, row) := (inside.left.toUSize + column, inside.top.toUSize + row)
      let place := 4 * Cover.place window column row
      part.read column row fun red green blue alpha =>
        blend mode (red * share) (green * share) (blue * share) (alpha * share) (numberAt data place) (numberAt data (place + 1))
          (numberAt data (place + 2)) (numberAt data (place + 3)) fun red green blue alpha =>
            putNumber (putNumber (putNumber (putNumber data place red) (place + 1) green) (place + 2) blue) (place + 3) alpha
    { window, data }

end Surface

/-! ## Drawings -/

/-- How many steps the colours of a gradient have. -/
private def steps : Nat := 1024

/-- The colours of a gradient, four numbers for each step, as a surface has them. -/
private def tableOf (stops : Array GradientStop) : FloatArray :=
  (Array.range steps).foldl (init := .emptyWithCapacity (4 * steps)) fun table index =>
    let place := index.toFloat / (steps - 1).toFloat
    let next := (stops.findIdx? (place < ·.offset)).getD stops.size
    let before := stops.getD (next - 1) default
    let after := stops.getD (min next (stops.size - 1)) default
    let part := if after.offset > before.offset then max 0 (min 1 ((place - before.offset) / (after.offset - before.offset))) else 0
    let mix (pick : Color → Float) : Float := pick before.color + (pick after.color - pick before.color) * part
    let alpha := mix (·.alpha)
    (((table.push (mix (·.red) * alpha)).push (mix (·.green) * alpha)).push (mix (·.blue) * alpha)).push alpha

/-- Hands on the colour that a gradient has at a place. -/
@[inline] private def readTable (table : FloatArray) (place : Float) (use : (red green blue alpha : Float) → FloatArray) :
    FloatArray :=
  let index := 4 * (max 0 (min 1 place) * (steps - 1).toFloat + 0.5).toUSize
  use (numberAt table index) (numberAt table (index + 1)) (numberAt table (index + 2)) (numberAt table (index + 3))

/-- What it takes to draw in pixels. -/
structure Painter where
  fonts : Array UsedFont
  images : Array Bitmap
  /-- Maps the page onto pixels, of which each is one wide. -/
  place : Matrix

namespace Painter

/-- Paints an image, whose unit square `place` maps onto the pixels, with `y` upwards. -/
private def paintImage (image : Bitmap) (place : Matrix) (opacity : Float) (clip? : Option Cover) (surface : Surface) :
    Surface := Id.run do
  let some back := place.inverse? | return surface
  let window := clip?.elim surface.window (·.window)
  let square : Rectangle := { left := 0, low := 0, right := 1, high := 1 }
  let cover := (Cover.ofPath (square.path.transform place) .nonzero window).both clip?
  let { width, height, .. } := image.pixels.get
  /- Several of its pixels can become one. -/
  let across := (back.a * back.a + back.c * back.c).sqrt * width.toFloat
  let down := (back.b * back.b + back.d * back.d).sqrt * height.toFloat
  let step (size : Float) : Nat := max 1 (min 64 size.toUInt64.toNat)
  let pixels := image.pixels.get.shrunk (step across) (step down)
  let (wide, high) := (pixels.width.toFloat, pixels.height.toFloat)
  let toImage : Matrix := back * { a := wide, d := -high, f := high }
  let last (size : Nat) (value : Float) : USize := (max 0 (min (size - 1).toFloat value)).toUSize
  return surface.paint cover fun column row use =>
    let (x, y) := (column.toFloat + 0.5, row.toFloat + 0.5)
    let x' := toImage.applyX x y
    let y' := toImage.applyY x y
    if !image.isSmooth then
      pixels.read (last pixels.height y' * pixels.width.toUSize + last pixels.width x') fun red green blue alpha =>
        use (red * opacity) (green * opacity) (blue * opacity) (alpha * opacity)
    else
      let (left, top) := ((x' - 0.5).floor, (y' - 0.5).floor)
      let (right, low) := (x' - 0.5 - left, y' - 0.5 - top)
      let at_ (column row : Float) : USize := last pixels.height row * pixels.width.toUSize + last pixels.width column
      pixels.read (at_ left top) fun r₀ g₀ b₀ a₀ => pixels.read (at_ (left + 1) top) fun r₁ g₁ b₁ a₁ =>
        pixels.read (at_ left (top + 1)) fun r₂ g₂ b₂ a₂ => pixels.read (at_ (left + 1) (top + 1)) fun r₃ g₃ b₃ a₃ =>
          let mix (p₀ p₁ p₂ p₃ : Float) : Float :=
            ((p₀ * (1 - right) + p₁ * right) * (1 - low) + (p₂ * (1 - right) + p₃ * right) * low) * opacity
          use (mix r₀ r₁ r₂ r₃) (mix g₀ g₁ g₂ g₃) (mix b₀ b₁ b₂ b₃) (mix a₀ a₁ a₂ a₃)

/-- Paints an area in the colours of a gradient. -/
private def paintGradient (gradient : Gradient) (place : Matrix) (cover : Cover) (surface : Surface) : Surface :=
  match (gradient.place * place).inverse?, gradient.ends with
  | some back, #[x₀, y₀, x₁, y₁] =>
    let table := tableOf gradient.stops
    let square := (x₁ - x₀) * (x₁ - x₀) + (y₁ - y₀) * (y₁ - y₀)
    let (right, up) := ((x₁ - x₀) / square, (y₁ - y₀) / square)
    surface.paint cover fun column row use =>
      let (x, y) := (column.toFloat + 0.5, row.toFloat + 0.5)
      readTable table ((back.applyX x y - x₀) * right + (back.applyY x y - y₀) * up) use
  | some back, #[x₀, y₀, r₀, x₁, y₁, r₁] =>
    let table := tableOf gradient.stops
    let (right, up, growth) := (x₁ - x₀, y₁ - y₀, r₁ - r₀)
    let a := right * right + up * up - growth * growth
    surface.paint cover fun column row use =>
      let (x, y) := (column.toFloat + 0.5, row.toFloat + 0.5)
      let dx := back.applyX x y - x₀
      let dy := back.applyY x y - y₀
      /- Of the circles that go through the point, the last one counts that has a radius. -/
      let b := dx * right + dy * up + r₀ * growth
      let c := dx * dx + dy * dy - r₀ * r₀
      let root := (b * b - a * c).sqrt
      let one := if a == 0 then c / (2 * b) else (b + root) / a
      let other := if a == 0 then one else (b - root) / a
      let place := if r₀ + max one other * growth ≥ 0 then max one other else min one other
      if r₀ + place * growth ≥ 0 then readTable table place use else use 0 0 0 0
  | _, _ => surface

/-- The pixels that some items may cover, as far as they can be seen. -/
private def windowOf (place : Matrix) (items : Array Item) (clip? : Option Cover) (surface : Surface) : Window :=
  let window := clip?.elim surface.window (·.window)
  ((Area.bound items).map (·.transform place)).elim { window with right := window.left } window.within

mutual

/-- Draws items over what is there already. The window of what cuts them is inside the one of the surface. -/
partial def draw (painter : Painter) (items : Array Item) (clip? : Option Cover) (surface : Surface) : Surface :=
  items.foldl (init := surface) fun surface item =>
    let window := clip?.elim surface.window (·.window)
    match item with
    | .shape path rule fill? line? =>
      let surface := fill?.elim surface fun paint => painter.fill (path.transform painter.place) rule paint clip? surface
      let line? := line?.bind fun (pen, paint) => (Area.covered path pen (0.05 / painter.place.scaleFactor)).map (·, paint)
      line?.elim surface fun (area, paint) => painter.fill (area.transform painter.place) .nonzero paint clip? surface
    | .word font word place _ paint? =>
      match painter.fonts[font]?, paint? with
      | some font, some paint => painter.fill ((outline font word).transform (place * painter.place)) .nonzero paint clip? surface
      | _, _ => surface
    | .picture number place opacity =>
      painter.images[number]?.elim surface fun image => paintImage image (place * painter.place) opacity clip? surface
    | .text _ items => painter.draw items clip? surface
    | .clipped path rule items =>
      painter.draw items (some ((Cover.ofPath (path.transform painter.place) rule window).both clip?)) surface
    | .masked kind mask items =>
      let clear := Surface.clear (windowOf painter.place (mask ++ items) clip? surface)
      let mask := painter.draw mask none clear
      let share (index : USize) : Float :=
        let place := 4 * index
        if kind == .alpha then numberAt mask.data (place + 3)
        else 0.2126 * numberAt mask.data place + 0.7152 * numberAt mask.data (place + 1) + 0.0722 * numberAt mask.data (place + 2)
      let data := times (mask.data.size / 4) (.emptyWithCapacity (mask.data.size / 4)) fun data index => data.push (share index)
      let cover := ({ window := mask.window, data } : Cover).both clip?
      surface.lay (painter.draw items none clear) cover 1 .normal
    | .blended opacity mode items =>
      let clear := Surface.clear (windowOf painter.place items clip? surface)
      surface.lay (painter.draw items none clear) ((Cover.whole clear.window).both clip?) opacity mode

/-- Paints an area that is given in pixels. -/
private partial def fill (painter : Painter) (area : Path) (rule : FillRule) (paint : Paint) (clip? : Option Cover)
    (surface : Surface) : Surface :=
  let cover := (Cover.ofPath area rule (clip?.elim surface.window (·.window))).both clip?
  match paint with
  | .solid { red, green, blue, alpha } =>
    surface.paint cover fun _ _ use => use (red * alpha) (green * alpha) (blue * alpha) alpha
  | .gradient gradient => paintGradient gradient painter.place cover surface
  | .tiles cell place opacity items =>
    surface.lay (painter.tiled cell place items (Surface.clear cover.window)) cover opacity .normal

/-- Draws a picture that is repeated in both directions. -/
private partial def tiled (painter : Painter) (cell : Rectangle) (place : Matrix) (items : Array Item) (surface : Surface) :
    Surface :=
  let { left, top, right, bottom } := surface.window
  let window : Rectangle := { left := left.toFloat, low := top.toFloat, right := right.toFloat, high := bottom.toFloat }
  match (place * painter.place).inverse? with
  | none => surface
  | some back =>
    let seen := window.transform back
    let first (low start size : Float) : Float := ((low - start) / size).floor
    let count (first high start size : Float) : Nat := (((high - start) / size).ceil - first).toUInt64.toNat
    let (firstColumn, firstRow) := (first seen.left cell.left cell.width, first seen.low cell.low cell.height)
    let (columns, rows) := (count firstColumn seen.right cell.left cell.width, count firstRow seen.high cell.low cell.height)
    if columns * rows > 10000 then surface
    else
      let isInside := (Area.bound items).all (Area.holds (some cell))
      let all := (List.range rows).flatMap fun row => (List.range columns).map (row, ·)
      all.foldl (init := surface) fun surface (row, column) =>
        let shift : Matrix := .translate ((firstColumn + column.toFloat) * cell.width) ((firstRow + row.toFloat) * cell.height)
        let painter := { painter with place := shift * place * painter.place }
        let clip? := if isInside then none else some (Cover.ofPath (cell.path.transform painter.place) .nonzero surface.window)
        painter.draw items clip? surface

end

end Painter

end Svg
