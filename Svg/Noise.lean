import Pdf.Draw
import Svg.Recolor

/-!
# Noise

The clouds, marble and grain that filters make out of nothing. The standard says exactly how, down to the random numbers, so a
drawing looks the same everywhere.
-/

namespace Svg.Noise

open Pdf (Color)

/-- The next random number. -/
private def next (seed : Int) : Int :=
  let value := 16807 * (seed % 127773) - 2836 * (seed / 127773)
  if value ≤ 0 then value + 2147483647 else value

/-- The numbers that the noise goes by. -/
private structure Lattice where
  /-- All bytes in a random order. -/
  order : ByteArray
  /-- A direction in each channel for each of the bytes: eight numbers. -/
  directions : FloatArray

private def Lattice.of (seed : Int) : Lattice := Id.run do
  let mut seed := if seed ≤ 0 then -(seed.tmod 2147483646) + 1 else min seed 2147483646
  let mut directions := zeros (8 * 256)
  for channel in [0:4] do
    for byte in [0:256] do
      seed := next seed
      let x := Float.ofInt (seed % 512 - 256) / 256
      seed := next seed
      let y := Float.ofInt (seed % 512 - 256) / 256
      let length := (x * x + y * y).sqrt
      let place := (8 * byte + 2 * channel).toUSize
      directions := putNumber (putNumber directions place (x / length)) (place + 1) (y / length)
  let mut order := Array.range 256
  for index in (List.range' 1 255).reverse do
    seed := next seed
    order := order.swapIfInBounds index (seed % 256).toNat
  return { order := ⟨order.map (·.toUInt8)⟩, directions }

/-- After how many steps the noise comes again, and where it does so for the first time. -/
private structure Tile where
  wide : Float := 0
  high : Float := 0
  right : Float := 1 / 0
  bottom : Float := 1 / 0

/-- No coordinate is negative with this added to it, or the noise isn't what the standard says. -/
private def far : Float := 4096

@[inline] private def mix (part one other : Float) : Float := one + part * (other - one)

@[inline] private def smooth (part : Float) : Float := part * part * (3 - 2 * part)

/-- How far a direction goes along with another one. `place` is where its two numbers are. -/
@[inline] private def Lattice.along (lattice : Lattice) (place : USize) (right down : Float) : Float :=
  right * numberAt lattice.directions place + down * numberAt lattice.directions (place + 1)

/-- The noise between four corners, of which each is where the numbers of its direction are. -/
private def Lattice.between (lattice : Lattice) (isCloudy : Bool) (one two three four : USize) (right down : Float) : Float :=
  let above := mix (smooth right) (lattice.along one right down) (lattice.along two (right - 1) down)
  let below := mix (smooth right) (lattice.along three right (down - 1)) (lattice.along four (right - 1) (down - 1))
  let value := mix (smooth down) above below
  if isCloudy then value else value.abs

@[inline] private def Lattice.number (lattice : Lattice) (index : USize) : USize := (byteIn lattice.order (index &&& 255)).toUSize

/-- The number of a step, which is an earlier one if the noise comes again. -/
@[inline] private def stepAt (place last size : Float) : USize := (if place ≥ last then place - size else place).toISize.toUSize

/-- Adds noise to a sum, `octaves` times, each time twice as fine and half as strong. -/
private def Lattice.add (lattice : Lattice) (isCloudy : Bool) : (octaves : Nat) → (x y share : Float) → Tile → Color → Color
  | 0, _, _, _, _, sum => sum
  | octaves + 1, x, y, share, tile, sum =>
    let (left, top) := ((x + far).floor, (y + far).floor)
    let (right, down) := (x + far - left, y + far - top)
    let first := lattice.number (stepAt left tile.right tile.wide)
    let second := lattice.number (stepAt (left + 1) tile.right tile.wide)
    let upper := stepAt top tile.bottom tile.high
    let lower := stepAt (top + 1) tile.bottom tile.high
    let (one, two) := (8 * lattice.number (first + upper), 8 * lattice.number (second + upper))
    let (three, four) := (8 * lattice.number (first + lower), 8 * lattice.number (second + lower))
    let sum : Color := {
      red := sum.red + share * lattice.between isCloudy one two three four right down
      green := sum.green + share * lattice.between isCloudy (one + 2) (two + 2) (three + 2) (four + 2) right down
      blue := sum.blue + share * lattice.between isCloudy (one + 4) (two + 4) (three + 4) (four + 4) right down
      alpha := sum.alpha + share * lattice.between isCloudy (one + 6) (two + 6) (three + 6) (four + 6) right down }
    let tile := { wide := 2 * tile.wide, high := 2 * tile.high, right := 2 * tile.right - far, bottom := 2 * tile.bottom - far }
    lattice.add isCloudy octaves (2 * x) (2 * y) (share / 2) tile sum

/-- What a drawing says about its noise. -/
structure Settings where
  across : Float
  down : Float
  octaves : Nat
  seed : Int
  /-- Whether it is like clouds, and not like marble. -/
  isCloudy : Bool
  /-- The left, the top, the width and the height of the tiles that have to fit together. -/
  tile? : Option (Float × Float × Float × Float)

/-- Makes noise. `place` says where the middle of a pixel is in the drawing. The standard leaves open which point of a pixel counts,
so this goes by Chromium, for which it is 0.5 further to the right and down. -/
def pixels (settings : Settings) (width height : Nat) (place : (column row : USize) → Float × Float) : Pixels :=
  let lattice := Lattice.of settings.seed
  /- So that tiles fit together, there has to be a whole number of steps in each. -/
  let fitted (frequency size : Float) : Float :=
    if frequency == 0 || size ≤ 0 then frequency else
    let (low, high) := ((size * frequency).floor / size, (size * frequency).ceil / size)
    if low > 0 && frequency / low < high / frequency then low else high
  let (across, down, tile) : Float × Float × Tile := match settings.tile? with
    | some (left, top, width, height) =>
      let (across, down) := (fitted settings.across width, fitted settings.down height)
      let (wide, high) := ((width * across + 0.5).floor, (height * down + 0.5).floor)
      (across, down, { wide, high, right := (left * across + far + wide).floor, bottom := (top * down + far + high).floor })
    | none => (settings.across, settings.down, {})
  let start : Color := if settings.isCloudy then { red := 1, green := 1, blue := 1, alpha := 1 } else { alpha := 0 }
  let share := if settings.isCloudy then 0.5 else 1
  .make width height 0 fun index put =>
    let (x, y) := place (index % width.toUSize) (index / width.toUSize)
    let (x, y) := ((x + 0.5) * across, (y + 0.5) * down)
    let { red, green, blue, alpha } := lattice.add settings.isCloudy (min settings.octaves 9) x y 1 tile start
    let alpha := within (alpha * share)
    put (within (red * share) * alpha) (within (green * share) * alpha) (within (blue * share) * alpha) alpha

end Svg.Noise
