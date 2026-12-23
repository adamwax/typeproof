import Pdf.Serialize
import Ps.Graphics

/-! Writing what a program paints as the operators of a PDF content stream. The stream only sets what differs from what it has
set already, and saves the graphics state only where a clipping path begins. -/

namespace Ps

open Pdf (Matrix Segment Path FillRule Rectangle Serialize.text)

/-- What a content stream has set. Anything that it began with but doesn't know is missing. -/
structure Settings where
  fill : Option Paint := some (.gray 0)
  line : Option Paint := some (.gray 0)
  stroke : Option Stroke := some {}
  mixing : Option Mixing := some {}
deriving Inhabited

/-- The line of text that is being written. -/
structure TextLine where
  font : Nat
  /-- Maps units of the font's size onto the page, but for where the line starts. -/
  shape : Matrix
  size : Float
  left : Float
  low : Float
  /-- How far the pen is from there, in thousandths of the font's size. -/
  pen : Float
  isOutlined : Bool
deriving Inhabited

structure Canvas where
  out : ByteArray := .empty
  settings : Settings := {}
  /-- The clipping paths in force, the outermost first, with what was set before each. -/
  levels : Array (ClipStep × Settings) := #[]
  /-- How many decimal places coordinates have, and how many units of the stream a point of a font's size has. -/
  places : Nat := 3
  unit : Float := 1
  /-- Whether the stream only draws a shape, which gets its colour from whoever uses it. -/
  isShape : Bool := false
  /-- Whether a text object is open. -/
  isText : Bool := false
  line : Option TextLine := none
  /-- A rectangle around everything painted. -/
  ink : Option Rectangle := none
deriving Inhabited

namespace Canvas

def largestNumber : Float := 1e9

def powers : FloatArray := Pdf.Decimal.powersOfTen

/-- Writes the digits of a number, at least `least` of them. -/
def digits (value : UInt64) (least : Nat) (out : ByteArray) : ByteArray :=
  go 20 value least out
where
  go : (fuel : Nat) → UInt64 → Nat → ByteArray → ByteArray
    | 0, _, _, out => out
    | fuel + 1, value, least, out =>
      let out := if value ≥ 10 || least > 1 then go fuel (value / 10) (least - 1) out else out
      out.push (48 + (value % 10).toUInt8)

def trimmed (part : UInt64) (places : Nat) : (fuel : Nat) → UInt64 × Nat
  | 0 => (part, places)
  | fuel + 1 => if part % 10 == 0 && places > 1 then trimmed (part / 10) (places - 1) fuel else (part, places)

/-- Writes a number with no more than so many decimal places. -/
def number (value : Float) (places : Nat) (out : ByteArray) : ByteArray :=
  let value := if value.abs < largestNumber then value else if value > 0 then largestNumber else if value < 0 then -largestNumber else 0
  let unit := powers.get! places
  let scaled := (value.abs * unit).round.toUInt64
  if scaled == 0 then out.push 48
  else
    let out := if value < 0 then out.push 45 else out
    let unit := unit.toUInt64
    let part := scaled % unit
    let out := digits (scaled / unit) 1 out
    if part == 0 then out
    else
      let (part, places) := trimmed part places places
      digits part places (out.push 46)

/-- How a number looks when it is written, for telling whether two numbers look the same. -/
@[inline] def rounded (value : Float) (places : Nat) : Float :=
  let unit := powers.get! places
  (value * unit).round / unit

@[inline] def write (words : String) (canvas : Canvas) : Canvas :=
  { canvas with out := Serialize.text words canvas.out }

/-- Writes a number and a space. -/
@[inline] def num (value : Float) (canvas : Canvas) (places : Nat := canvas.places) : Canvas :=
  { canvas with out := (number value places canvas.out).push 32 }

def matrix (m : Matrix) (canvas : Canvas) (places : Nat := canvas.places) : Canvas :=
  let precise := 6
  canvas.num m.a precise |>.num m.b precise |>.num m.c precise |>.num m.d precise |>.num m.e places |>.num m.f places

/-- The rectangle that a path draws, if that is all it does. -/
def rectangle? (path : Path) : Option (Float × Float × Float × Float) :=
  let path := match path.back? with
    | some .close => path.pop
    | _ => path
  match path with
  | #[.move x₀ y₀, .line x₁ y₁, .line x₂ y₂, .line x₃ y₃] => check x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃
  | #[.move x₀ y₀, .line x₁ y₁, .line x₂ y₂, .line x₃ y₃, .line x₄ y₄] =>
    if near x₀ x₄ && near y₀ y₄ then check x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ else none
  | _ => none
where
  near (x y : Float) : Bool := (x - y).abs < 1e-6
  check (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : Float) : Option (Float × Float × Float × Float) :=
    if (near y₀ y₁ && near x₁ x₂ && near y₂ y₃ && near x₃ x₀) || (near x₀ x₁ && near y₁ y₂ && near x₂ x₃ && near y₃ y₀) then
      some (x₀, y₀, x₂, y₂)
    else none

/-- The same as an upright rectangle. -/
def upright? (path : Path) : Option Rectangle :=
  (rectangle? path).map fun (x₀, y₀, x₂, y₂) => { left := min x₀ x₂, low := min y₀ y₂, right := max x₀ x₂, high := max y₀ y₂ }

/-- Writes a path without anything that paints it. `isClosed` says whether a rectangle has to have been closed to be
written as one, which only matters to a pen. -/
def path (path : Path) (canvas : Canvas) (needsClose : Bool := false) : Canvas :=
  let { places, out, .. } := canvas
  let isClosed := !needsClose || path.back? == some .close
  match if isClosed then rectangle? path else none with
  | some (x₀, y₀, x₂, y₂) =>
    let x := rounded x₀ places
    let y := rounded y₀ places
    let out := (number y places ((number x places out).push 32)).push 32
    let out := (number (rounded x₂ places - x) places out).push 32
    { canvas with out := Serialize.text " re\n" (number (rounded y₂ places - y) places out) }
  | none =>
    let pair (x y : Float) (out : ByteArray) : ByteArray := (number y places ((number x places out).push 32)).push 32
    { canvas with out := path.foldl (init := out) fun out segment =>
        match segment with
        | .move x y => ((pair x y out).push 109).push 10
        | .line x y => ((pair x y out).push 108).push 10
        | .curve x₁ y₁ x₂ y₂ x y => ((pair x y (pair x₂ y₂ (pair x₁ y₁ out))).push 99).push 10
        | .close => (out.push 104).push 10 }

/-- Closes the string that is being written. -/
def endString (canvas : Canvas) : Canvas :=
  if canvas.line.isSome then { canvas with line := none }.write ")]TJ\n" else canvas

/-- Closes the string and the text object, as everything but text needs. -/
def endText (canvas : Canvas) : Canvas :=
  if canvas.isText then { canvas.endString with isText := false }.write "ET\n" else canvas

/-- Adds a path to the clipping path of the stream. -/
def addClip (step : ClipStep) (canvas : Canvas) : Canvas :=
  let canvas := if step.path.isEmpty then canvas.write "0 0 0 0 re\n" else canvas.path step.path
  canvas.write (if step.rule == .evenOdd then "W* n\n" else "W n\n")

/-- Brings the clipping path of the stream in line with that of the graphics state. -/
def setClip (clip : Clip) (canvas : Canvas) : Canvas :=
  let isSame := match clip, canvas.levels.back? with
    | [], none => true
    | step :: _, some (level, _) => step.id == level.id
    | _, _ => false
  if isSame then canvas
  else Id.run do
    let steps := clip.toArray.reverse
    let mut canvas := canvas.endText
    let mut shared := 0
    while h : shared < steps.size ∧ shared < canvas.levels.size do
      let (level, settings) := canvas.levels[shared]
      let step := steps[shared]
      if level.id == step.id then shared := shared + 1
      else if level.rule == step.rule && level.path == step.path then
        canvas := { canvas with levels := canvas.levels.set! shared (step, settings) }
        shared := shared + 1
      else break
    while h : shared < canvas.levels.size do
      let (_, settings) := canvas.levels[canvas.levels.size - 1]
      canvas := { canvas with settings, levels := canvas.levels.pop }.write "Q\n"
    for step in steps.extract shared steps.size do
      let settings := canvas.settings
      canvas := { canvas with levels := canvas.levels.push (step, settings) }.write "q\n" |>.addClip step
    return canvas

/-- Ends the stream with everything closed that it has opened. -/
def finish (canvas : Canvas) : Canvas := canvas.setClip [] |>.endText

def colorNumbers (values : Array Float) (canvas : Canvas) : Canvas :=
  values.foldl (init := canvas) fun canvas value => canvas.num value 4

/-- Sets a colour, `isLine` telling the one for lines from the one for areas. -/
def setPaint (paint : Paint) (isLine : Bool) (canvas : Canvas) : Canvas :=
  let current := if isLine then canvas.settings.line else canvas.settings.fill
  if canvas.isShape || current == some paint then canvas
  else
    let canvas := canvas.endString
    let canvas := { canvas with settings :=
      if isLine then { canvas.settings with line := some paint } else { canvas.settings with fill := some paint } }
    match paint with
    | .gray level => canvas.colorNumbers #[level] |>.write (if isLine then "G\n" else "g\n")
    | .rgb red green blue => canvas.colorNumbers #[red, green, blue] |>.write (if isLine then "RG\n" else "rg\n")
    | .cmyk cyan magenta yellow black =>
      canvas.colorNumbers #[cyan, magenta, yellow, black] |>.write (if isLine then "K\n" else "k\n")
    | .pattern number color =>
      let space := match color.size with | 0 => "Pattern" | 1 => "PG" | 3 => "PR" | _ => "PC"
      canvas.write (if isLine then s!"/{space} CS " else s!"/{space} cs ") |>.colorNumbers color
        |>.write (if isLine then s!"/P{number} SCN\n" else s!"/P{number} scn\n")

/-- Sets how things mix with what they are painted on, which the page's resources have under a number. -/
def setMixing (mixing : Mixing) (number : Nat) (canvas : Canvas) : Canvas :=
  let canvas := canvas.endString
  { canvas with settings := { canvas.settings with mixing := some mixing } }.write s!"/X{number} gs\n"

/-- Enlarges the rectangle around everything painted by one that the clipping path cuts first. -/
def addInk (bounds : Rectangle) (clip : Clip) (canvas : Canvas) : Canvas :=
  let bounds := match clip with
    | step :: _ => bounds.intersect step.bounds
    | [] => bounds
  if bounds.left > bounds.right || bounds.low > bounds.high then canvas
  else { canvas with ink := some (canvas.ink.elim bounds bounds.join) }

def fill (path : Path) (rule : FillRule) (paint : Paint) (clip : Clip) (canvas : Canvas) : Canvas :=
  match boundsOf? path with
  | none => canvas
  | some bounds =>
    let canvas := canvas.addInk bounds clip |>.setClip clip |>.endText |>.setPaint paint false |>.path path
    canvas.write (if rule == .evenOdd then "f*\n" else "f\n")

/-- Writes how lines look, as far as that is not set yet. -/
def setStroke (stroke : Stroke) (canvas : Canvas) (places : Nat := canvas.places) : Canvas :=
  let current := canvas.settings.stroke
  if current == some stroke then canvas
  else
    let isSame {α : Type} [BEq α] (part : Stroke → α) : Bool := current.any fun current => part current == part stroke
    let canvas := { canvas with settings := { canvas.settings with stroke := some stroke } }
    let canvas := if isSame (·.width) then canvas else canvas.num stroke.width places |>.write "w\n"
    let canvas := if isSame (·.cap) then canvas else canvas.write s!"{stroke.cap} J\n"
    let canvas := if isSame (·.join) then canvas else canvas.write s!"{stroke.join} j\n"
    let canvas := if isSame (·.miterLimit) then canvas else canvas.num stroke.miterLimit 4 |>.write "M\n"
    if isSame (·.dash) && isSame (·.dashPhase) then canvas
    else
      let canvas := stroke.dash.foldl (init := canvas.write "[") fun canvas length => canvas.num length places
      canvas.write "] " |>.num stroke.dashPhase places |>.write "d\n"

def scaleStroke (stroke : Stroke) (scale : Float) : Stroke :=
  { stroke with width := stroke.width * scale, dash := stroke.dash.map (· * scale), dashPhase := stroke.dashPhase * scale }

/-- Draws along a path with a pen that `matrix` maps onto the page. -/
def stroke (path : Path) (pen : Stroke) (matrix : Matrix) (paint : Paint) (clip : Clip) (canvas : Canvas) : Canvas :=
  match boundsOf? path with
  | none => canvas
  | some bounds =>
    let scale := matrix.scaleFactor
    let corner := if pen.join == 0 && path.size > 2 then max 1.5 pen.miterLimit else 1.5
    let reach := corner * pen.width.abs / 2 * max (max matrix.a.abs matrix.b.abs) (max matrix.c.abs matrix.d.abs)
    let bounds := { left := bounds.left - reach, low := bounds.low - reach, right := bounds.right + reach, high := bounds.high + reach }
    let canvas := canvas.addInk bounds clip |>.setClip clip |>.endText |>.setPaint paint true
    let plain (canvas : Canvas) : Canvas :=
      canvas.setStroke (scaleStroke pen scale) |>.path path (needsClose := true) |>.write "S\n"
    if matrix.isSimilarity then plain canvas
    else match matrix.inverse? with
      | none => plain canvas
      | some inverse =>
        let { settings, places, .. } := canvas
        /- Inside, a unit is as long as the matrix makes it, so numbers need more places where it makes them long. -/
        let finer := if scale > 1 then min 6 (places + scale.log10.ceil.toUInt64.toNat) else places
        let canvas := canvas.write "q " |>.matrix matrix |>.write "cm\n"
        let canvas := { canvas with places := finer }.setStroke pen |>.path (path.transform inverse) (needsClose := true)
        { canvas with settings, places }.write "S Q\n"

/-! ## Pictures -/

/-- Paints a picture. `place` maps the unit square onto the page, and `content` is what draws it there. -/
def picture (content : ByteArray) (place : Matrix) (paint : Option Paint) (clip : Clip) (canvas : Canvas) : Canvas :=
  let bounds := ({ left := 0, low := 0, right := 1, high := 1 } : Rectangle).transform place
  let canvas := canvas.addInk bounds clip |>.setClip clip |>.endText
  let canvas := paint.elim canvas fun paint => canvas.setPaint paint false
  let canvas := canvas.write "q " |>.matrix place |>.write "cm\n"
  { canvas with out := canvas.out ++ content }.write "Q\n"

/-! ## Text -/

/-- Writes a byte of a string. -/
@[inline] def pushCode (code : Nat) (canvas : Canvas) : Canvas :=
  { canvas with out := Pdf.Serialize.stringByte code.toUInt8 canvas.out }

/-- The furthest that a string goes on after a gap, in thousandths of the font's size. -/
def farthestShift : Float := 20000

/-- Writes one glyph of a font. `shape` maps units of the font's size onto the page, the glyph's origin to `(x, y)`, and
`width` says how far the viewer will move the pen, in thousandths of the font's size. No glyph goes beyond the `reach` of the font. -/
def glyph (font code : Nat) (shape : Matrix) (x y width : Float) (reach : Rectangle) (paint : Paint) (clip : Clip) (canvas : Canvas) : Canvas :=
  let canvas := canvas.addInk (reach.transform { shape with e := x, f := y }) clip |>.setClip clip |>.setPaint paint false
  let isSameLine (line : TextLine) : Option Float :=
    if line.font != font || !(line.shape.a == shape.a && line.shape.b == shape.b && line.shape.c == shape.c && line.shape.d == shape.d) then none
    else match shape.inverse? with
      | none => none
      | some inverse =>
        let right := x - line.left
        let up := y - line.low
        let along := (inverse.a * right + inverse.c * up) * 1000
        let away := (inverse.b * right + inverse.d * up) * 1000
        let shift := line.pen - along
        if away.abs < 0.5 && shift.abs < farthestShift then some shift else none
  let isNearEnough (shift : Float) : Bool := shift.abs < 0.5
  match canvas.line, canvas.line.bind isSameLine with
  | some line, some shift =>
    if isNearEnough shift then { canvas.pushCode code with line := some { line with pen := line.pen + width } }
    else
      let shift := rounded shift 1
      let canvas := { canvas with out := (number shift 1 (canvas.out.push 41)).push 40 }
      { canvas.pushCode code with line := some { line with pen := line.pen - shift + width } }
  | _, _ =>
    let canvas := canvas.endString
    let canvas := if canvas.isText then canvas else { canvas with isText := true }.write "BT\n"
    let height := (shape.c * shape.c + shape.d * shape.d).sqrt
    let size := if height > 0 then rounded (height / canvas.unit) 3 else 1
    let size := if size > 0 then size else 1
    let canvas := canvas.write s!"/F{font} " |>.num size 3 |>.write "Tf\n"
    let m := { shape with a := shape.a / size, b := shape.b / size, c := shape.c / size, d := shape.d / size, e := x, f := y }
    let canvas := canvas.matrix m |>.write "Tm\n[("
    { canvas.pushCode code with line := some { font, shape, size, left := x, low := y, pen := width, isOutlined := false } }

end Canvas

end Ps
