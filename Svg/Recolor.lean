import Pdf.Draw
import Svg.Pixels

/-!
# Changes of colours

What filters do with each pixel by itself. If that is all they do, lines and areas can get other colours instead.
-/

namespace Svg

open Pdf (Color)

@[inline] def within (value : Float) : Float := max 0 (min 1 value)

/-! ## Curves -/

/-- What becomes of a number from 0 to 1. -/
inductive Curve where
  /-- It is multiplied by a number, and another one is added. -/
  | line (slope start : Float)
  /-- What becomes of some numbers from 0 to 1, each as far from the next one. The curve is straight between them. -/
  | through (points : FloatArray)
deriving BEq, Inhabited

namespace Curve

/-- A curve that is as close to a function as one can see. -/
def of (function : Float → Float) : Curve :=
  let steps := 4096
  .through (times (steps + 1) (.emptyWithCapacity (steps + 1)) fun points index =>
    points.push (within (function (index.toFloat / steps.toFloat))))

@[inline] def at_ (curve : Curve) (value : Float) : Float :=
  match curve with
  | .line slope start => within (slope * value + start)
  | .through points =>
    let place := within value * (points.usize - 1).toFloat
    let index := place.toUSize
    let start := numberAt points index
    start + (place - index.toFloat) * (numberAt points (index + 1) - start)

end Curve

/-! ## Changes -/

/-- A change of colours. -/
inductive Change where
  /-- Each channel gets a part of all channels, and a number. `parts` has five numbers for each. -/
  | mix (parts : FloatArray)
  /-- Each channel changes by itself. -/
  | each (red green blue alpha : Curve)
deriving BEq, Inhabited

namespace Change

private def same : Curve := .line 1 0

/-- Filters go by how much light there is, unless they say otherwise. The numbers of a colour go by how bright it looks. -/
def toLight : Change :=
  let curve := Curve.of fun part => if part ≤ 0.04045 then part / 12.92 else ((part + 0.055) / 1.055).pow 2.4
  .each curve curve curve same

def ofLight : Change :=
  let curve := Curve.of fun part => if part ≤ 0.0031308 then part * 12.92 else 1.055 * part.pow (1 / 2.4) - 0.055
  .each curve curve curve same

/-- Leaves everything as it is. -/
def nothing : Change := .mix ⟨#[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]⟩

def isNothing (change : Change) : Bool := change == nothing || change == .each same same same same

@[inline] def on {α : Type} (change : Change) (red green blue alpha : Float) (use : (red green blue alpha : Float) → α) : α :=
  match change with
  | .mix parts =>
    let channel (start : USize) : Float := within <| numberAt parts start * red + numberAt parts (start + 1) * green +
      numberAt parts (start + 2) * blue + numberAt parts (start + 3) * alpha + numberAt parts (start + 4)
    use (channel 0) (channel 5) (channel 10) (channel 15)
  | .each red' green' blue' alpha' => use (red'.at_ red) (green'.at_ green) (blue'.at_ blue) (alpha'.at_ alpha)

/-- What becomes of a colour. How opaque it is stays the same. -/
def tint (change : Change) (color : Color) : Color :=
  change.on color.red color.green color.blue color.alpha fun red green blue _ => { red, green, blue, alpha := color.alpha }

/-- What becomes of how opaque something is, if neither that nor its colour depends on the other. -/
def fade? : Change → Option Curve
  | .mix parts =>
    if [3, 8, 13, 15, 16, 17].all (numberAt parts · == 0) then some (.line (numberAt parts 18) (numberAt parts 19)) else none
  | .each _ _ _ alpha => alpha

/-- A change that leaves everything as opaque as it is. -/
def withoutFade : Change → Change
  | .mix parts => .mix ⟨parts.data.extract 0 15 ++ #[0, 0, 0, 1, 0]⟩
  | .each red green blue _ => .each red green blue same

end Change

/-- Changes each pixel by itself. -/
def Pixels.changed (pixels : Pixels) (change : Change) : Pixels :=
  match pixels.isFlat, change.fade? with
  | true, some fade =>
    let { red, green, blue, .. } := change.tint { red := pixels.red, green := pixels.green, blue := pixels.blue }
    { pixels.withAlpha fun index => fade.at_ (pixels.alphaAt index) with red, green, blue }
  | _, _ => .make pixels.width pixels.height pixels.softness fun index put => pixels.readWhole index fun red green blue alpha =>
    change.on red green blue alpha fun red green blue alpha => put (red * alpha) (green * alpha) (blue * alpha) alpha

/-- What has to lie over a picture in a PDF so that both look as if their light had mixed. A PDF mixes the numbers of colours, so
what is half clear gets other ones. Where those would be out of range, it gets more opaque and looks right on white paper. Only the
numbers of the first picture go by light. -/
def Pixels.lightOver (top bottom : Pixels) : Pixels :=
  .make top.width top.height (min top.softness bottom.softness) fun index put =>
    top.read index fun red green blue alpha => bottom.readWhole index fun red' green' blue' alpha' =>
      if alpha == 0 then put 0 0 0 0 else
      let rest := (1 - alpha) * alpha'
      let all := alpha + rest
      Change.toLight.on red' green' blue' 1 fun r g b _ =>
        Change.ofLight.on ((red + r * rest) / all) ((green + g * rest) / all) ((blue + b * rest) / all) 1 fun red green blue _ =>
          let onPaper (color alpha : Float) : Float := color * alpha + 1 - alpha
          let (red, green, blue) := (onPaper red all, onPaper green all, onPaper blue all)
          let (red', green', blue') := (onPaper red' alpha', onPaper green' alpha', onPaper blue' alpha')
          let least (wanted below : Float) : Float :=
            if wanted > below then (wanted - below) / (1 - below) else if wanted < below then 1 - wanted / below else 0
          let share := max alpha (max (least red red') (max (least green green') (least blue blue')))
          let rest := 1 - share
          put (red - rest * red') (green - rest * green') (blue - rest * blue') share

end Svg
