import Ps.Color
import Ps.Operators.Path

/-! Operators that choose device colours, clip, and paint paths. -/

namespace Ps

open Pdf (Matrix Path FillRule Rectangle)

/-! ## Colours -/

/-- Sends a colour through the procedures of `settransfer`. -/
def transferred (run : Run) (paint : Paint) : M Paint := do
  let { transfer, .. } ← graphics
  if transfer.isEmpty then return paint
  let through (index : Nat) (value : Float) : M Float := do
    match transfer.getD index .null with
    | .array span _ =>
      if span.length == 0 then return value
      return clamp 0 1 ((← apply run (.array span true) #[value] 1).getD 0 0)
    | _ => return value
  match paint with
  | .gray level => return .gray (← through 3 level)
  | .rgb red green blue => return .rgb (← through 0 red) (← through 1 green) (← through 2 blue)
  | .cmyk cyan magenta yellow black =>
    let ink (index : Nat) (value : Float) : M Float := return 1 - (← through index (1 - value))
    return .cmyk (← ink 0 cyan) (← ink 1 magenta) (← ink 2 yellow) (← ink 3 black)
  | paint => return paint

/-- Makes a colour of the device current. Its space follows from the paint. -/
def setPaint (run : Run) (paint : Paint) : M Unit := do
  let paint ← transferred run paint
  updateGraphics fun g => { g with space := .null, color := #[], paint }

def popUnits (count : Nat) : M (Array Float) := return (← popFloats count).map (clamp 0 1)

/-- Red, green, and blue for a hue, a saturation, and a brightness. -/
def ofHsb (hue saturation brightness : Float) : Float × Float × Float :=
  let sector := hue * 6
  let part := sector - sector.floor
  let low := brightness * (1 - saturation)
  let falling := brightness * (1 - saturation * part)
  let rising := brightness * (1 - saturation * (1 - part))
  match sector.floor.toUInt64.toNat % 6 with
  | 0 => (brightness, rising, low)
  | 1 => (falling, brightness, low)
  | 2 => (low, brightness, rising)
  | 3 => (low, falling, brightness)
  | 4 => (rising, low, brightness)
  | _ => (brightness, low, falling)

def toHsb (red green blue : Float) : Float × Float × Float :=
  let high := max red (max green blue)
  let low := min red (min green blue)
  let spread := high - low
  if spread == 0 then (0, 0, high)
  else
    let hue :=
      if red == high then (green - blue) / spread
      else if green == high then 2 + (blue - red) / spread
      else 4 + (red - green) / spread
    ((if hue < 0 then hue + 6 else hue) / 6, spread / high, high)

def Paint.toRgb : Paint → Float × Float × Float
  | .gray level => (level, level, level)
  | .rgb red green blue => (red, green, blue)
  | .cmyk cyan magenta yellow black => (1 - min 1 (cyan + black), 1 - min 1 (magenta + black), 1 - min 1 (yellow + black))
  | .pattern .. => (0, 0, 0)

def Paint.toGray : Paint → Float
  | .gray level => level
  | paint =>
    let (red, green, blue) := paint.toRgb
    0.3 * red + 0.59 * green + 0.11 * blue

def Paint.toInks : Paint → Array Float
  | .cmyk cyan magenta yellow black => #[cyan, magenta, yellow, black]
  | .gray level => #[0, 0, 0, 1 - level]
  | paint =>
    let (red, green, blue) := paint.toRgb
    let black := 1 - max red (max green blue)
    #[1 - red - black, 1 - green - black, 1 - blue - black, black]

def deviceColors : Array Operator := #[
  calling "setgray" fun run => do
    let color ← popUnits 1
    setPaint run (.gray (color.getD 0 0)),
  calling "setrgbcolor" fun run => do
    let color ← popUnits 3
    setPaint run (.rgb (color.getD 0 0) (color.getD 1 0) (color.getD 2 0)),
  calling "setcmykcolor" fun run => do
    let color ← popUnits 4
    setPaint run (.cmyk (color.getD 0 0) (color.getD 1 0) (color.getD 2 0) (color.getD 3 0)),
  calling "sethsbcolor" fun run => do
    let color ← popUnits 3
    let (red, green, blue) := ofHsb (color.getD 0 0) (color.getD 1 0) (color.getD 2 0)
    setPaint run (.rgb red green blue),
  plain "currentgray" do pushReal (← graphics).paint.toGray,
  plain "currentrgbcolor" do
    let (red, green, blue) := (← graphics).paint.toRgb
    for value in [red, green, blue] do pushReal value,
  plain "currenthsbcolor" do
    let (red, green, blue) := (← graphics).paint.toRgb
    let (hue, saturation, brightness) := toHsb red green blue
    for value in [hue, saturation, brightness] do pushReal value,
  plain "currentcmykcolor" do for value in (← graphics).paint.toInks do pushReal value,
  calling "settransfer" fun run => do
    let procedure ← popProcedure
    setTransfer run (.replicate 4 procedure),
  calling "setcolortransfer" fun run => do
    let gray ← popProcedure
    let blue ← popProcedure
    let green ← popProcedure
    setTransfer run #[← popProcedure, green, blue, gray],
  plain "currenttransfer" do push ((← graphics).transfer.getD 3 (.array {} true)),
  plain "currentcolortransfer" do for index in [0:4] do push ((← graphics).transfer.getD index (.array {} true))]
where
  /-- Procedures that change nothing are as good as none. -/
  setTransfer (_run : Run) (procedures : Array Value) : M Unit := do
    let isIdle (value : Value) : Bool := match value with
      | .array span _ => span.length == 0
      | _ => true
    updateGraphics fun g => { g with transfer := if procedures.all isIdle then #[] else procedures }

/-! ## Clipping -/

/-- Lets nothing through that is outside of a path. Upright rectangles are cut with each other here, so that the page gets as
few clipping paths as it needs. -/
def clipTo (path : Path) (rule : FillRule) : M Unit := do
  let { page, .. } ← get
  let { clip, .. } := page.graphics
  let outer := match clip with
    | step :: _ => step.bounds
    | [] => page.area
  let id ← newSerial
  match Canvas.upright? path with
  | some inner =>
    let isIdle := inner.left ≤ outer.left && inner.low ≤ outer.low && outer.right ≤ inner.right && outer.high ≤ inner.high
    if !isIdle then
      let bounds := inner.intersect outer
      let rest := match clip with
        | step :: rest => if (Canvas.upright? step.path).isSome then rest else clip
        | [] => []
      let path := if bounds.left < bounds.right && bounds.low < bounds.high then bounds.path else #[]
      updateGraphics fun g => { g with clip := { id, path, rule := .nonzero, bounds } :: rest }
  | none =>
    let bounds := (boundsOf? path).elim { left := 0, low := 0, right := -1, high := -1 } outer.intersect
    updateGraphics fun g => { g with clip := { id, path, rule, bounds } :: g.clip }

/-- The path that everything visible lies in, as nearly as one path can tell. In a glyph, it is the box around it. -/
def clipPath : M Path := do
  let { page, .. } ← get
  match page.graphics.clip with
  | [] => return (page.cell.map (·.area)).getD page.area.path
  | [step] => return step.path
  | step :: outer :: _ =>
    let isWithin := (boundsOf? step.path).any fun inner =>
      outer.bounds.left ≤ inner.left && outer.bounds.low ≤ inner.low && inner.right ≤ outer.bounds.right && inner.high ≤ outer.bounds.high
    return if isWithin then step.path else step.bounds.path

/-! ## Painting -/

/-- How large a content stream may get. -/
def mostContent : Nat := 2 ^ 28

/-- Makes the content stream mix things as the graphics state says. A shape leaves that to whoever uses it, like its colour. -/
@[noinline] def settleMixing : M Unit := modify fun s => s.withPage fun page =>
  let { graphics := { mixing, clip, .. }, resources, .. } := page
  let page := { page with canvas := page.canvas.setClip clip }
  if page.canvas.isShape || page.canvas.settings.mixing == some mixing then page
  else
    let number := (resources.mixings.idxOf? mixing).getD resources.mixings.size
    let mixings := if number < resources.mixings.size then resources.mixings else resources.mixings.push mixing
    { page with resources := { resources with mixings }, canvas := page.canvas.setMixing mixing number }

/-- Paints something, as long as the page has room. -/
@[inline] def paint (change : Graphics → Canvas → Canvas) : M Unit := do
  if (← get).page.canvas.out.size > mostContent then throw (.refuse "the picture gets too large")
  settleMixing
  modify fun s => s.withPage fun page => { page with canvas := change page.graphics page.canvas }

def fillPath (path : Path) (rule : FillRule) : M Unit := do
  spend (path.size / 4)
  paint fun g canvas => canvas.fill path rule g.paint g.clip

def strokePath (path : Path) (matrix : Matrix) : M Unit := do
  spend (path.size / 4)
  paint fun g canvas => canvas.stroke path g.stroke matrix g.paint g.clip

/-- The rectangles that are given by four numbers or by an array of them. -/
def popRectangles : M (Array (Float × Float × Float × Float)) := do
  match ← peek with
  | .array .. | .string .. =>
    let numbers ← numbersOf (← pop)
    if numbers.size % 4 != 0 then fail "rangecheck"
    let value (index : Nat) : Float := numbers.getD index 0
    return (Array.range (numbers.size / 4)).map fun index =>
      (value (4 * index), value (4 * index + 1), value (4 * index + 2), value (4 * index + 3))
  | _ => return #[← popRectangle]

def rectanglesPath : M Path := do
  let rectangles ← popRectangles
  let { matrix, .. } ← graphics
  return rectangles.flatMap fun (x, y, width, height) => rectanglePath matrix x y width height

/-- The end of the page. If a picture has nothing on it yet, there is more to come. -/
def showPage : M Unit := do
  let { canvas, isInDocument, .. } := (← get).page
  if canvas.ink.isSome && !isInDocument then throw .quit
  initGraphics

def painting : Array Operator := #[
  plain "fill" (fillCurrent .nonzero),
  plain "eofill" (fillCurrent .evenOdd),
  plain "stroke" do
    let { path, matrix, .. } ← graphics
    strokePath path matrix
    updateGraphics (·.newPath),
  plain "rectfill" do fillPath (← rectanglesPath) .nonzero,
  plain "rectstroke" do
    let { matrix, .. } ← graphics
    let isMatrix ← match ← peek with
      | .array span _ => if span.length != 6 || (← get).depth < 2 then pure false else pure ((← peek 1).isNumber || (← isArray 1))
      | _ => pure false
    let nib ← if isMatrix then matrixOf (← popArray) else pure {}
    strokePath (← rectanglesPath) (nib * matrix),
  plain "clip" do clipTo (← graphics).path .nonzero,
  plain "eoclip" do clipTo (← graphics).path .evenOdd,
  plain "rectclip" do
    clipTo (← rectanglesPath) .nonzero
    updateGraphics (·.newPath),
  plain "initclip" (updateGraphics ({ · with clip := [] })),
  plain "clippath" do setPath (← clipPath),
  plain "clipsave" (return),
  plain "cliprestore" (return),
  /- Files for printers can begin and end with a Ctrl-D, which ends a job there. -/
  plain "\x04" (return),
  plain "erasepage" (return),
  plain "copypage" (return),
  plain "showpage" showPage]
where
  fillCurrent (rule : FillRule) : M Unit := do
    fillPath (← graphics).path rule
    updateGraphics (·.newPath)
  isArray (place : Nat) : M Bool := do
    let .array .. ← peek place | return false
    return true

end Ps
