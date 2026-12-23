import Pdf.Geometry
import Svg.Blend
import Svg.Recolor

/-!
# Effects

What the steps of a filter do with pixels. Lengths are in pixels here.
-/

namespace Svg.Pixels

open Pdf (Color BlendMode Rectangle)

/-! ## Blur -/

@[inline] private def add (sums : FloatArray) (index : USize) (value : Float) : FloatArray :=
  putNumber sums index (numberAt sums index + value)

/-- The rows of a picture, or all of its columns at once: how many lines there are, how many places each has, and how many numbers
are at a place. -/
private structure Lines where
  count : Nat
  length : Nat
  size : Nat

private def rows (pixels : Pixels) : Lines := { count := pixels.height, length := pixels.width, size := pixels.channels }
private def columns (pixels : Pixels) : Lines := { count := 1, length := pixels.height, size := pixels.width * pixels.channels }

/-- Puts a mean in the place of each number: that of what is there from `before` places before it to `after` places after it. -/
private def averaged (lines : Lines) (before after : Nat) (data : FloatArray) : FloatArray :=
  times lines.count (.emptyWithCapacity data.size) fun out line =>
    let start := line * (lines.length * lines.size).toUSize
    let sums := times (min after lines.length) (zeros lines.size) fun sums place =>
      times lines.size sums fun sums index => add sums index (numberAt data (start + place * lines.size.toUSize + index))
    go lines before after (1 / (before + after + 1).toFloat) data start out sums 0 lines.length
where
  go (lines : Lines) (before after : Nat) (share : Float) (data : FloatArray) (start : USize) (out sums : FloatArray)
      (place : Nat) : Nat → FloatArray
    | 0 => out
    | left + 1 =>
      let sums := if place + after < lines.length then
          let start := start + ((place + after) * lines.size).toUSize
          times lines.size sums fun sums index => add sums index (numberAt data (start + index))
        else sums
      let out := times lines.size out fun out index => out.push (numberAt sums index * share)
      let sums := if before ≤ place then
          let start := start + ((place - before) * lines.size).toUSize
          times lines.size sums fun sums index => add sums index (-numberAt data (start + index))
        else sums
      go lines before after share data start out sums (place + 1) left

/-- Mixes each number with its neighbours. `weights` says how much of each it gets, with its own in the middle. -/
private def weighted (lines : Lines) (weights : FloatArray) (data : FloatArray) : FloatArray :=
  let reach := weights.size / 2
  times lines.count (.emptyWithCapacity data.size) fun out line =>
    let start := line * (lines.length * lines.size).toUSize
    times lines.length out fun out place =>
      let first := reach - min reach place.toNat
      let last := min weights.size (lines.length + reach - place.toNat)
      times lines.size out fun out index =>
        out.push <| times (last - first) 0.0 fun sum offset =>
          let offset := first.toUSize + offset
          sum + numberAt weights offset * numberAt data (start + (place + offset - reach.toUSize) * lines.size.toUSize + index)

/-- Blurs lines like a bell curve. If that is wide, three means in a row come close enough to it. -/
private def blurLines (lines : Lines) (deviation : Float) (data : FloatArray) : FloatArray :=
  if deviation < 0.05 then data
  else if deviation < 2 then
    let reach := (3 * deviation).ceil.toUInt64.toNat
    let bell (offset : Float) : Float := (-(offset * offset) / (2 * deviation * deviation)).exp
    let weights := (List.range (2 * reach + 1)).map fun index => bell (index.toFloat - reach.toFloat)
    let sum := weights.foldl (· + ·) 0
    weighted lines ⟨(weights.map (· / sum)).toArray⟩ data
  else
    let size := (deviation * 1.8799712059732503 + 0.5).toUInt64.toNat
    let half := size / 2
    if size % 2 == 1 then averaged lines half half (averaged lines half half (averaged lines half half data))
    else averaged lines half half (averaged lines (half - 1) half (averaged lines half (half - 1) data))

/-- Blurs a picture. The deviations are those of a bell curve, across and down. -/
def blurred (pixels : Pixels) (across down : Float) : Pixels :=
  { pixels with
    data := blurLines pixels.columns down (blurLines pixels.rows across pixels.data)
    softness := (pixels.softness * pixels.softness + min across down * min across down).sqrt }

/-! ## Places -/

/-- The number of the column or row that a place is in. Before the first one, it wraps around and is far beyond the last one. -/
@[inline] private def numberOf (place : Float) : USize := place.floor.toISize.toUSize

/-- Reads a number, or 0 beyond the edges. -/
@[inline] private def numberIn (pixels : Pixels) (column row : USize) (channel : USize) : Float :=
  if column < pixels.width.toUSize && row < pixels.height.toUSize then
    numberAt pixels.data ((row * pixels.width.toUSize + column) * pixels.channels.toUSize + channel)
  else 0

/-- Goes through the numbers of all pixels. -/
@[inline] private def eachNumber (pixels : Pixels) (number : (column row channel : USize) → Float) : FloatArray :=
  times pixels.height (.emptyWithCapacity pixels.data.size) fun data row => times pixels.width data fun data column =>
    times pixels.channels data fun data channel => data.push (number column row channel)

/-- Moves a picture. If it isn't by whole pixels, each one gets a part of several. -/
def shifted (pixels : Pixels) (right down : Float) : Pixels :=
  let near (value : Float) : Float := if (value - value.round).abs < 0.01 then value.round else value
  let (right, down) := (near right, near down)
  if right == 0 && down == 0 then pixels else
  let (columns, rows) := (numberOf right, numberOf down)
  let (x, y) := (right - right.floor, down - down.floor)
  { pixels with data := pixels.eachNumber fun column row channel =>
      let (column, row) := (column - columns, row - rows)
      let whole := pixels.numberIn column row channel * (1 - x) * (1 - y)
      if x == 0 && y == 0 then whole
      else whole + pixels.numberIn (column - 1) row channel * x * (1 - y) + pixels.numberIn column (row - 1) channel * (1 - x) * y +
        pixels.numberIn (column - 1) (row - 1) channel * x * y }

/-- Leaves only what is in an area. -/
def limited (pixels : Pixels) (area : Rectangle) : Pixels :=
  let near := 0.001
  let (right, low) := (pixels.width.toFloat - near, pixels.height.toFloat - near)
  if area.left < near && area.low < near && area.right > right && area.high > low then pixels
  else
    let share (place low high : Float) : Float := max 0 (min 1 (min (place + 1) high - max place low))
    { pixels with
      softness := 0
      data := pixels.eachNumber fun column row channel =>
        share column.toFloat area.left area.right * share row.toFloat area.low area.high * pixels.numberIn column row channel }

/-- Repeats what is in an area over the whole picture. -/
def tiled (pixels : Pixels) (area : Rectangle) : Pixels :=
  let place (value low size : Float) : USize := numberOf (value + 0.5 - size * ((value + 0.5 - low) / size).floor)
  if !(area.width ≥ 1 && area.height ≥ 1) then pixels
  else { pixels with
    softness := 0
    data := pixels.eachNumber fun column row channel =>
      pixels.numberIn (place column.toFloat area.left area.width) (place row.toFloat area.low area.height) channel }

/-- Reads a number of a line, or 0 beyond its ends. What is before the first place wraps around and is far beyond the last one. -/
@[inline] private def Lines.read (lines : Lines) (data : FloatArray) (line place index : USize) : Float :=
  if place < lines.length.toUSize then numberAt data ((line * lines.length.toUSize + place) * lines.size.toUSize + index) else 0

/-- Makes the numbers of all lines anew. -/
@[inline] private def Lines.make (lines : Lines) (number : (line place index : USize) → Float) : FloatArray :=
  times lines.count (.emptyWithCapacity (lines.count * lines.length * lines.size)) fun out line =>
    times lines.length out fun out place => times lines.size out fun out index => out.push (number line place index)

/-- The least or the greatest number from `reach` places before each to as many after it. Each step compares twice as many. -/
@[specialize] private def extremes (pick : Float → Float → Float) (lines : Lines) (reach : Nat) (data : FloatArray) : FloatArray :=
  let wide := { lines with length := lines.length + reach }
  go wide (2 * reach + 1) 1 (wide.make fun line place index => lines.read data line (place - reach.toUSize) index)
where
  /-- Each number stands for `size` of them, up to as many as there have to be. -/
  @[specialize] go (wide : Lines) (whole size : Nat) (data : FloatArray) : FloatArray :=
    if _h : 0 < size ∧ 2 * size ≤ whole then
      go wide whole (2 * size) (wide.make fun line place index =>
        pick (wide.read data line place index) (wide.read data line (place + size.toUSize) index))
    else lines.make fun line place index =>
      pick (wide.read data line place index) (wide.read data line (place + (whole - size).toUSize) index)
  termination_by whole - size

/-- Makes what is there thinner or thicker. -/
def grown (pixels : Pixels) (isThicker : Bool) (across down : Nat) : Pixels :=
  let (across, down) := (min across pixels.width, min down pixels.height)
  let pick (one other : Float) : Float := if isThicker then max one other else min one other
  let data := if across == 0 then pixels.data else extremes pick pixels.rows across pixels.data
  { pixels with data := if down == 0 then data else extremes pick pixels.columns down data, softness := 0 }

/-! ## Two pictures -/

/-- How two pictures become one. -/
inductive Composite where
  /-- The first one, as far as the second one is opaque, or as far as it isn't. -/
  | inside
  | outside
  /-- What of the first one is in the second one, over that. -/
  | atop
  /-- What is in only one of them. -/
  | either
  /-- The sum of both. -/
  | sum
  /-- The product of both, each of them, and 1, all of them multiplied by these numbers. -/
  | arithmetic (both first second one : Float)
deriving Inhabited

def composed (how : Composite) (first second : Pixels) : Pixels :=
  let { width, height, .. } := first
  let softness := min first.softness second.softness
  let alone (share : Float → Float) : Pixels :=
    let share (index : USize) : Float := share (second.alphaAt index)
    if first.isFlat then { first.withAlpha fun index => first.alphaAt index * share index with softness }
    else .make width height softness fun index put => first.read index fun red green blue alpha =>
      let share := share index
      put (red * share) (green * share) (blue * share) (alpha * share)
  let mixed (ofFirst ofSecond : (alpha alpha' : Float) → Float) : Pixels :=
    .make width height softness fun index put => first.read index fun r g b a => second.read index fun r' g' b' a' =>
      let (one, other) := (ofFirst a a', ofSecond a a')
      let part (first second : Float) : Float := min 1 (first * one + second * other)
      put (part r r') (part g g') (part b b') (part a a')
  match how with
  | .inside => alone id
  | .outside => alone (1 - ·)
  | .atop => mixed (fun _ alpha => alpha) (fun alpha _ => 1 - alpha)
  | .either => mixed (fun _ alpha => 1 - alpha) (fun alpha _ => 1 - alpha)
  | .sum => mixed (fun _ _ => 1) (fun _ _ => 1)
  | .arithmetic both one other more =>
    let join (p q : Float) : Float := within (both * p * q + one * p + other * q + more)
    let isBlack (pixels : Pixels) : Bool := pixels.isFlat && pixels.red == 0 && pixels.green == 0 && pixels.blue == 0
    if isBlack first && isBlack second && more == 0 then
      { first.withAlpha fun index => join (first.alphaAt index) (second.alphaAt index) with softness }
    else .make width height softness fun index put => first.read index fun r g b a => second.read index fun r' g' b' a' =>
      let alpha := join a a'
      put (min alpha (join r r')) (min alpha (join g g')) (min alpha (join b b')) alpha

/-- Lays a picture over another one in a blend mode. -/
def blended (mode : BlendMode) (top bottom : Pixels) : Pixels :=
  .make top.width top.height (min top.softness bottom.softness) fun index put =>
    top.read index fun r g b a => bottom.read index fun r' g' b' a' => blend mode r g b a r' g' b' a' put

/-- The number of a channel: red, green, blue, or how opaque a pixel is. -/
@[inline] private def pick (channel : Nat) (red green blue alpha : Float) : Float :=
  match channel with
  | 0 => red
  | 1 => green
  | 2 => blue
  | _ => alpha

/-- Takes each pixel from another place. Two channels of the other picture say how far that is away, across and down. -/
def displaced (pixels map : Pixels) (across down : Float) (first second : Nat) : Pixels :=
  .make pixels.width pixels.height 0 fun index put => map.readWhole index fun red green blue alpha =>
    let column := index % pixels.width.toUSize
    let row := index / pixels.width.toUSize
    let x := (column.toFloat + 0.5 + across * (pick first red green blue alpha - 0.5)).floor
    let y := (row.toFloat + 0.5 + down * (pick second red green blue alpha - 0.5)).floor
    if x ≥ 0 && y ≥ 0 && x < pixels.width.toFloat && y < pixels.height.toFloat then
      pixels.read (y.toUSize * pixels.width.toUSize + x.toUSize) put
    else put 0 0 0 0

/-! ## Neighbours -/

/-- What a matrix does with the neighbours of each pixel. -/
structure Kernel where
  columns : Nat
  rows : Nat
  /-- What is multiplied with each neighbour, the last one first. -/
  weights : Array Float
  /-- Which of them is for the pixel itself. -/
  column : Nat
  row : Nat
  /-- How far away each neighbour is from the next one. -/
  stepAcross : Nat
  stepDown : Nat
  more : Float
  /-- Whether the last pixel goes on beyond the edges, or the first ones come again there. Otherwise, all is clear. -/
  goesOn : Bool
  repeats : Bool
  keepsAlpha : Bool

def convolved (pixels : Pixels) (kernel : Kernel) : Pixels :=
  let { width, height, .. } := pixels
  let { columns, rows, more, keepsAlpha, .. } := kernel
  let weights : FloatArray := ⟨kernel.weights.reverse⟩
  let whole : Pixels := .make width height 0 fun index put =>
    if keepsAlpha then pixels.readWhole index put else pixels.read index put
  /- For each place, where its neighbours are. What is clear is beyond the end of the picture. -/
  let places (size count own step : Nat) : FloatArray :=
    times size (.emptyWithCapacity (size * count)) fun places place => times count places fun places neighbour =>
      let value : Int := place.toNat + ((neighbour.toNat : Int) - own) * step
      let value :=
        if 0 ≤ value && value < size then value.toNat
        else if kernel.goesOn then if value < 0 then 0 else size - 1
        else if kernel.repeats then (value % size).toNat
        else pixels.count
      places.push value.toFloat
  let across := places width columns kernel.column kernel.stepAcross
  let down := places height rows kernel.row kernel.stepDown
  .make width height 0 fun index put =>
    let (x, y) := (index % width.toUSize * columns.toUSize, index / width.toUSize * rows.toUSize)
    let sum (channel : USize) : Float := times rows 0.0 fun sum row =>
      let start := (numberAt down (y + row)).toUSize * width.toUSize
      times columns sum fun sum column =>
        let place := start + (numberAt across (x + column)).toUSize
        sum + numberAt weights (row * columns.toUSize + column) * numberAt whole.data (4 * place + channel)
    if keepsAlpha then
      let alpha := pixels.alphaAt index
      let part (channel : USize) : Float := within (sum channel + more) * alpha
      put (part 0) (part 1) (part 2) alpha
    else
      let alpha := within (sum 3 + more)
      let part (channel : USize) : Float := max 0 (min alpha (sum channel + more * alpha))
      put (part 0) (part 1) (part 2) alpha

/-! ## Light -/

/-- Where light comes from. -/
inductive Light where
  /-- From far away, in this direction. -/
  | far (x y z : Float)
  | near (x y z : Float)
  /-- From a lamp that points somewhere, with how much weaker it is beside that, and the cosine of the angle where it ends. -/
  | lamp (x y z toX toY toZ focus edge : Float)
deriving Inhabited

/-- Sheds light on a picture, which is as high as it is opaque. Something that shines has a `gloss`, and the result only has what
shines of it. -/
def lit (pixels : Pixels) (light : Light) (color : Color) (height strength : Float) (gloss? : Option Float) : Pixels :=
  let { width, height := size, .. } := pixels
  .make width size 0 fun index put =>
    let (column, row) := (index % width.toUSize, index / width.toUSize)
    let before (value : USize) : USize := if value == 0 then 0 else value - 1
    let after (value : USize) (size : Nat) : USize := if value + 1 < size.toUSize then value + 1 else value
    let (left, right) := (before column, after column width)
    let (up, down) := (before row, after row size)
    let level (column row : USize) : Float := pixels.alphaAt (row * width.toUSize + column)
    /- The slope is measured over two pixels, except at the edges. -/
    let slope (one other : Float) (first last : USize) : Float := (one - other) / 4 * 2 / (max 1 (last - first).toFloat)
    let ofColumn (column : USize) : Float := level column up + 2 * level column row + level column down
    let ofRow (row : USize) : Float := level left row + 2 * level column row + level right row
    let nx := -height * slope (ofColumn right) (ofColumn left) left right
    let ny := -height * slope (ofRow down) (ofRow up) up down
    let normal := (nx * nx + ny * ny + 1).sqrt
    let (x, y, z) := (column.toFloat + 0.5, row.toFloat + 0.5, height * level column row)
    let towards (x' y' z' : Float) : Float × Float × Float :=
      let length := ((x' - x) * (x' - x) + (y' - y) * (y' - y) + (z' - z) * (z' - z)).sqrt
      if length > 0 then ((x' - x) / length, (y' - y) / length, (z' - z) / length) else (0, 0, 1)
    let ((lx, ly, lz), share) := match light with
      | .far x y z => ((x, y, z), 1)
      | .near x y z => (towards x y z, 1)
      | .lamp x' y' z' toX toY toZ focus edge =>
        let (lx, ly, lz) := towards x' y' z'
        let length := ((toX - x') * (toX - x') + (toY - y') * (toY - y') + (toZ - z') * (toZ - z')).sqrt
        let cosine := -(lx * (toX - x') + ly * (toY - y') + lz * (toZ - z')) / max length 1e-9
        ((lx, ly, lz), if cosine ≤ 0 || cosine < edge then 0 else cosine.pow focus)
    match gloss? with
    | none =>
      let share := share * strength * max 0 ((nx * lx + ny * ly + lz) / normal)
      put (within (color.red * share)) (within (color.green * share)) (within (color.blue * share)) 1
    | some gloss =>
      let half := (lx * lx + ly * ly + (lz + 1) * (lz + 1)).sqrt
      let cosine := (nx * lx + ny * ly + lz + 1) / (normal * max half 1e-9)
      let share := if cosine ≤ 0 then 0 else share * strength * cosine.pow gloss
      let (red, green, blue) := (within (color.red * share), within (color.green * share), within (color.blue * share))
      put red green blue (max red (max green blue))

end Svg.Pixels
