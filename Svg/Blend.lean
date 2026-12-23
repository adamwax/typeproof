import Pdf.Draw

/-!
# Blend modes

What becomes of two colours that lie over each other. The first is always the one below.
-/

namespace Svg

open Pdf (Color BlendMode)

/-- What comes of one channel of two colours, in the modes that take each channel by itself. -/
private def channel (mode : BlendMode) (below above : Float) : Float :=
  let screen (below above : Float) : Float := below + above - below * above
  let hard (below above : Float) : Float := if above ≤ 0.5 then below * 2 * above else screen below (2 * above - 1)
  match mode with
  | .multiply => below * above
  | .screen => screen below above
  | .overlay => hard above below
  | .darken => min below above
  | .lighten => max below above
  | .colorDodge => if below ≤ 0 then 0 else if above ≥ 1 then 1 else min 1 (below / (1 - above))
  | .colorBurn => if below ≥ 1 then 1 else if above ≤ 0 then 0 else 1 - min 1 ((1 - below) / above)
  | .hardLight => hard below above
  | .softLight =>
    if above ≤ 0.5 then below - (1 - 2 * above) * below * (1 - below)
    else
      let light := if below ≤ 0.25 then ((16 * below - 12) * below + 4) * below else below.sqrt
      below + (2 * above - 1) * (light - below)
  | .difference => (below - above).abs
  | .exclusion => below + above - 2 * below * above
  | _ => above

private def luminosity (color : Color) : Float := 0.3 * color.red + 0.59 * color.green + 0.11 * color.blue

private def least (color : Color) : Float := min color.red (min color.green color.blue)
private def most (color : Color) : Float := max color.red (max color.green color.blue)

private def onEach (color : Color) (change : Float → Float) : Color :=
  { color with red := change color.red, green := change color.green, blue := change color.blue }

/-- Gives a colour another luminosity. Where that would leave the range of a channel, it gets less colourful. -/
private def withLuminosity (color : Color) (wanted : Float) : Color :=
  let color := onEach color (· + wanted - luminosity color)
  let (level, low, high) := (luminosity color, least color, most color)
  let color := if low < 0 then onEach color fun part => level + (part - level) * level / (level - low) else color
  if high > 1 then onEach color fun part => level + (part - level) * (1 - level) / (high - level) else color

/-- Gives a colour another saturation. -/
private def withSaturation (color : Color) (wanted : Float) : Color :=
  let (low, high) := (least color, most color)
  if high > low then onEach color fun part => (part - low) * wanted / (high - low) else onEach color fun _ => 0

/-- What comes of two colours. -/
private def mixed (mode : BlendMode) (below above : Color) : Color :=
  let saturation (color : Color) : Float := most color - least color
  match mode with
  | .hue => withLuminosity (withSaturation above (saturation below)) (luminosity below)
  | .saturation => withLuminosity (withSaturation below (saturation above)) (luminosity below)
  | .color => withLuminosity above (luminosity below)
  | .luminosity => withLuminosity below (luminosity above)
  | _ => { red := channel mode below.red above.red, green := channel mode below.green above.green
           blue := channel mode below.blue above.blue }

/-- Lays a pixel over another one. Colours are multiplied by how opaque they are. -/
@[inline] def blend {α : Type} (mode : BlendMode) (r g b a r' g' b' a' : Float) (use : (red green blue alpha : Float) → α) : α :=
  let rest := 1 - a
  if mode == .normal then use (r + r' * rest) (g + g' * rest) (b + b' * rest) (a + a' * rest)
  else
    let whole (red green blue alpha : Float) : Color :=
      if alpha > 0 then { red := red / alpha, green := green / alpha, blue := blue / alpha } else {}
    let { red, green, blue, .. } := mixed mode (whole r' g' b' a') (whole r g b a)
    let both := a * a'
    use (r * (1 - a') + r' * rest + both * red) (g * (1 - a') + g' * rest + both * green) (b * (1 - a') + b' * rest + both * blue)
      (a + a' * rest)

end Svg
