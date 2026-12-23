import Ps.Operators.State

/-! Operators that make paths, clip with them, and paint them. -/

namespace Ps

open Pdf (Matrix Segment Path FillRule Rectangle)

def needPoint : M (Float × Float) := do
  let some point := (← graphics).point | fail "nocurrentpoint"
  return point

/-! ## Making paths -/

/-- Takes a point from the stack, and maps it onto the page. -/
@[inline] def withPoint (isRelative : Bool) (use : Float → Float → Graphics → Graphics) : M Unit :=
  withPair fun x y => do
    let g ← graphics
    if isRelative then
      let some (left, low) := g.point | fail "nocurrentpoint"
      let { a, b, c, d, .. } := g.matrix
      updateGraphics (use (left + a * x + c * y) (low + b * x + d * y))
    else updateGraphics (use (g.matrix.applyX x y) (g.matrix.applyY x y))

/-- Keeps paths from growing without end. -/
@[inline] def checkLength : M Unit := fun s =>
  if s.page.savedSteps + s.page.graphics.path.size > Machine.mostPathSteps then .error (.error "limitcheck") s else .ok () s

def addCurve (isRelative : Bool) : M Unit := do
  let (left, low) ← needPoint
  let values ← popFloats 6
  let { matrix, .. } ← graphics
  let matrix := if isRelative then { matrix with e := left, f := low } else matrix
  let value (index : Nat) : Float := values.getD index 0
  let x (index : Nat) : Float := matrix.applyX (value (2 * index)) (value (2 * index + 1))
  let y (index : Nat) : Float := matrix.applyY (value (2 * index)) (value (2 * index + 1))
  checkLength
  updateGraphics (·.curveTo (x 0) (y 0) (x 1) (y 1) (x 2) (y 2))

/-- Goes in a line to a point, or starts there if there is no current point. -/
def lineOrMove (x y : Float) (g : Graphics) : Graphics := if g.hasPoint then g.lineTo x y else g.moveTo x y

/-- Adds a part of a circle in the current coordinates, from one angle to another. -/
def addArc (centerX centerY radius first last : Float) : M Unit := do
  let { matrix, .. } ← graphics
  let pieces := max 1 ((last - first).abs / 90 - 1e-9).ceil.toUInt64.toNat
  let step := (last - first) / pieces.toFloat
  /- How far control points stand from the ends of a piece, along the tangents. -/
  let reach := 4 / 3 * (step * degree / 4).tan * radius
  let point (angle : Float) : Float × Float := (centerX + radius * sine (angle + 90), centerY + radius * sine angle)
  let (startX, startY) := point first
  updateGraphics (lineOrMove (matrix.applyX startX startY) (matrix.applyY startX startY))
  for piece in [0:pieces] do
    let from_ := first + step * piece.toFloat
    let to := if piece + 1 == pieces then last else from_ + step
    let (x₀, y₀) := point from_
    let (x₃, y₃) := point to
    let x₁ := x₀ - reach * sine from_
    let y₁ := y₀ + reach * sine (from_ + 90)
    let x₂ := x₃ + reach * sine to
    let y₂ := y₃ - reach * sine (to + 90)
    updateGraphics (·.curveTo (matrix.applyX x₁ y₁) (matrix.applyY x₁ y₁) (matrix.applyX x₂ y₂) (matrix.applyY x₂ y₂)
      (matrix.applyX x₃ y₃) (matrix.applyY x₃ y₃))
  checkLength

def arc (isClockwise : Bool) : M Unit := do
  let #[x, y, radius, first, last] ← popFloats 5 | fail "stackunderflow"
  if [x, y, radius, first, last].any (!·.isFinite) || first.abs > 1e9 || last.abs > 1e9 then fail "rangecheck"
  /- An arc goes around once at most, and twice only if it is told to. -/
  let turned := if isClockwise then first - last else last - first
  let turned := if turned < 0 then turned - 360 * (turned / 360).floor else if turned > 720 then turned - 360 * ((turned / 360).floor - 1) else turned
  addArc x y radius first (if isClockwise then first - turned else first + turned)

/-- Rounds a corner with a part of a circle that touches the lines from the current point to one point and from there to
another. Returns where it touches them. -/
def arcTo : M (Array Float) := do
  let #[x₁, y₁, x₂, y₂, radius] ← popFloats 5 | fail "stackunderflow"
  let (left, low) ← needPoint
  let { matrix, .. } ← graphics
  let some inverse := matrix.inverse? | fail "undefinedresult"
  let fromX := inverse.applyX left low - x₁
  let fromY := inverse.applyY left low - y₁
  let toX := x₂ - x₁
  let toY := y₂ - y₁
  let fromLength := (fromX * fromX + fromY * fromY).sqrt
  let toLength := (toX * toX + toY * toY).sqrt
  let cross := fromX * toY - fromY * toX
  if fromLength == 0 || toLength == 0 || cross.abs < 1e-9 * fromLength * toLength then
    if fromLength == 0 && toLength == 0 then fail "undefinedresult"
    updateGraphics (lineOrMove (matrix.applyX x₁ y₁) (matrix.applyY x₁ y₁))
    return #[x₁, y₁, x₁, y₁]
  let cosine := (fromX * toX + fromY * toY) / (fromLength * toLength)
  /- How far from the corner the circle touches: the radius over the tangent of half the angle. -/
  let distance := radius.abs * ((1 + cosine) / (1 - cosine)).sqrt
  let startX := x₁ + fromX / fromLength * distance
  let startY := y₁ + fromY / fromLength * distance
  let stopX := x₁ + toX / toLength * distance
  let stopY := y₁ + toY / toLength * distance
  let isLeft := cross < 0
  let across := if isLeft then radius.abs else -radius.abs
  let centerX := startX + fromY / fromLength * across
  let centerY := startY - fromX / fromLength * across
  let first ← arcTangent (startY - centerY) (startX - centerX)
  let last ← arcTangent (stopY - centerY) (stopX - centerX)
  let last := if isLeft then (if last < first then last + 360 else last) else (if last > first then last - 360 else last)
  addArc centerX centerY radius.abs first last
  return #[startX, startY, stopX, stopY]

/-- The rectangle around the path in the current coordinates. A move at its end does not count. -/
def pathBounds : M Rectangle := do
  let { path, matrix, .. } ← graphics
  let path := match path.back? with
    | some (.move ..) => if path.size > 1 then path.pop else path
    | _ => path
  let some bounds := boundsOf? path | fail "nocurrentpoint"
  let some inverse := matrix.inverse? | fail "undefinedresult"
  spend (path.size / 16)
  return bounds.transform inverse

/-- Hands every step of the path to one of four procedures. -/
def pathForAll (run : Run) : M Unit := do
  let onClose ← popProcedure
  let onCurve ← popProcedure
  let onLine ← popProcedure
  let onMove ← popProcedure
  let { path, matrix, .. } ← graphics
  let some inverse := matrix.inverse? | fail "undefinedresult"
  let pushPoint (x y : Float) : M Unit := do
    pushReal (inverse.applyX x y)
    pushReal (inverse.applyY x y)
  untilExit do for segment in path do
    match segment with
    | .move x y =>
      pushPoint x y
      run onMove
    | .line x y =>
      pushPoint x y
      run onLine
    | .curve x₁ y₁ x₂ y₂ x y =>
      pushPoint x₁ y₁
      pushPoint x₂ y₂
      pushPoint x y
      run onCurve
    | .close => run onClose

/-- Turns every subpath around, and puts the last one first, as Ghostscript does. -/
def reversed (path : Path) : Path := Id.run do
  let mut parts : Array Path := #[]
  let mut points : Array (Float × Float) := #[]
  let mut segments : Path := #[]
  for segment in path.push (.move 0 0) do
    match segment with
    | .move x y =>
      parts := parts.push (turned points segments false)
      points := #[(x, y)]
      segments := #[]
    | .line x y | .curve _ _ _ _ x y =>
      points := points.push (x, y)
      segments := segments.push segment
    | .close =>
      parts := parts.push (turned points segments true)
      points := points.extract 0 1
      segments := #[]
  return parts.reverse.flatten
where
  turned (points : Array (Float × Float)) (segments : Path) (isClosed : Bool) : Path := Id.run do
    let some (x, y) := points.back? | return #[]
    if segments.isEmpty && !isClosed then return #[]
    let mut out := #[.move x y]
    for back in [0:segments.size] do
      let index := segments.size - 1 - back
      let (x, y) := points.getD index (0, 0)
      out := out.push (match segments.getD index .close with
        | .curve x₁ y₁ x₂ y₂ .. => .curve x₂ y₂ x₁ y₁ x y
        | _ => .line x y)
    return if isClosed then out.push .close else out

/-- A curve, with the point where it starts. -/
structure Curve where
  (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : Float)

namespace Curve

/-- The point that comes after a part of the curve, from 0 to 1. -/
def pointAt (curve : Curve) (t : Float) : Float × Float :=
  let { x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃ } := curve
  let u := 1 - t
  let mix (p₀ p₁ p₂ p₃ : Float) : Float := u * u * u * p₀ + 3 * u * u * t * p₁ + 3 * u * t * t * p₂ + t * t * t * p₃
  (mix x₀ x₁ x₂ x₃, mix y₀ y₁ y₂ y₃)

/-- How fast each coordinate changes there. -/
def slopeAt (curve : Curve) (t : Float) : Float × Float :=
  let { x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃ } := curve
  let u := 1 - t
  let mix (p₀ p₁ p₂ p₃ : Float) : Float := 3 * (u * u * (p₁ - p₀) + 2 * u * t * (p₂ - p₁) + t * t * (p₃ - p₂))
  (mix x₀ x₁ x₂ x₃, mix y₀ y₁ y₂ y₃)

/-- How much the curve bends. Lines that take the place of `n` equal parts of it stay within `bend / n ^ 2` of them. -/
def bend (curve : Curve) : Float :=
  let { x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃ } := curve
  let most (p₀ p₁ p₂ p₃ : Float) : Float := max (p₀ - 2 * p₁ + p₂).abs (p₁ - 2 * p₂ + p₃).abs
  0.75 * (most x₀ x₁ x₂ x₃ + most y₀ y₁ y₂ y₃)

/-- The ends of lines that stay within a distance of the curve. -/
def near (tolerance : Float) (curve : Curve) : Array (Float × Float) :=
  let count := min 100 (max 1 (curve.bend / tolerance).sqrt.ceil.toUInt64.toNat)
  (Array.range count).map fun index => curve.pointAt ((index + 1).toFloat / count.toFloat)

/-- The ends of the lines that `flattenpath` puts in the place of the curve. Some packages set text along these lines or shade each of them by
itself, so they are the same as Ghostscript's: a power of two, twice as many if the curve ends near its start, and one more at both ends, along
the tangent there. -/
def lines (flatness : Float) (curve : Curve) : Array (Float × Float) :=
  let { x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃ } := curve
  let flatness := if max (x₃ - x₀).abs (y₃ - y₀).abs ≤ 16 then flatness / 2 else flatness
  let count := 2 ^ ((List.range 12).takeWhile fun power => (4 ^ power : Nat).toFloat < curve.bend / flatness).length
  let point (index : Nat) : Float × Float := curve.pointAt (index.toFloat / count.toFloat)
  let alongTangent (fromX fromY toX toY : Float) (next : Float × Float) : Float × Float :=
    let (right, up) := (toX - fromX, toY - fromY)
    let square := right * right + up * up
    let part := if square == 0 then 0 else ((next.1 - fromX) * right + (next.2 - fromY) * up) / square / 4
    (fromX + part * right, fromY + part * up)
  #[alongTangent x₀ y₀ x₁ y₁ (point 1)] ++ (Array.range' 1 (count - 1)).map point ++
    #[alongTangent x₃ y₃ x₂ y₂ (point (count - 1)), (x₃, y₃)]

end Curve

/-- Puts lines in the place of curves. `lines` says where they end. -/
def flattened (path : Path) (lines : Curve → Array (Float × Float)) : Path := Id.run do
  let mut out : Path := #[]
  let mut x₀ := 0.0
  let mut y₀ := 0.0
  let mut start := (0.0, 0.0)
  for segment in path do
    match segment with
    | .move x y =>
      out := out.push segment
      x₀ := x
      y₀ := y
      start := (x, y)
    | .line x y =>
      out := out.push segment
      x₀ := x
      y₀ := y
    | .close =>
      out := out.push segment
      (x₀, y₀) := start
    | .curve x₁ y₁ x₂ y₂ x₃ y₃ =>
      out := (lines { x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃ }).foldl (fun out (x, y) => out.push (.line x y)) out
      x₀ := x₃
      y₀ := y₃
  return out

/-- Sets the path, with a current point where it ends. -/
def setPath (path : Path) : M Unit := do
  let (_, point) := path.foldl (init := ((0.0, 0.0), none)) fun (start, point) segment =>
    match segment with
    | .move x y => ((x, y), some (x, y))
    | .line x y | .curve _ _ _ _ x y => (start, some (x, y))
    | .close => (start, if point.isSome then some start else none)
  let start := path.foldl (init := (0.0, 0.0)) fun start segment =>
    match segment with
    | .move x y => (x, y)
    | _ => start
  updateGraphics fun g => { g with path, point, start }

/-- The numbers in a string that packs them, after the first byte that says so. -/
def unpackNumbers (data : ByteArray) : Array Float :=
  let format := (Pdf.Syntax.byteAt data 1).toNat
  let isLittle := format ≥ 128
  let format := format % 128
  let size := if 32 ≤ format && format < 48 then 2 else 4
  let word (start size : Nat) : Nat := size.fold (init := 0) fun index _ value =>
    value * 256 + (Pdf.Syntax.byteAt data (start + if isLittle then size - 1 - index else index)).toNat
  (Array.range (min (word 2 2) ((data.size - 4) / size))).map fun index =>
    let value := word (4 + index * size) size
    if format ≥ 48 then (Float32.ofBits value.toUInt32).toFloat
    else
      let value : Int := if value ≥ 2 ^ (8 * size - 1) then (value : Int) - 2 ^ (8 * size) else value
      .ofInt value / (2 ^ (format % 32) : Nat).toFloat

/-- The numbers in an array, or in a string that packs them. -/
def numbersOf (value : Value) : M (Array Float) := do
  match value with
  | .array span _ =>
    let some numbers := (← items span).mapM Value.toFloat? | fail "typecheck"
    return numbers
  | .string span _ =>
    let data ← bytesOf span
    if Pdf.Syntax.byteAt data 0 != 149 then fail "typecheck"
    return unpackNumbers data
  | _ => fail "typecheck"

def popRectangle : M (Float × Float × Float × Float) := do
  let #[x, y, width, height] ← popFloats 4 | fail "stackunderflow"
  return (x, y, width, height)

/-- The path of a rectangle in the current coordinates. -/
def rectanglePath (matrix : Matrix) (x y width height : Float) : Path :=
  let point (x y : Float) : Float × Float := (matrix.applyX x y, matrix.applyY x y)
  let (x₀, y₀) := point x y
  let (x₁, y₁) := point (x + width) y
  let (x₂, y₂) := point (x + width) (y + height)
  let (x₃, y₃) := point x (y + height)
  #[.move x₀ y₀, .line x₁ y₁, .line x₂ y₂, .line x₃ y₃, .close]

def making : Array Operator := #[
  plain "newpath" (updateGraphics (·.newPath)),
  plain "currentpoint" do
    let (x, y) ← needPoint
    let some inverse := (← graphics).matrix.inverse? | fail "undefinedresult"
    pushReal (inverse.applyX x y)
    pushReal (inverse.applyY x y),
  plain "moveto" do
    checkLength
    withPoint false Graphics.moveTo,
  plain "rmoveto" do
    checkLength
    withPoint true Graphics.moveTo,
  plain "lineto" do
    checkLength
    discard needPoint
    withPoint false Graphics.lineTo,
  plain "rlineto" do
    checkLength
    withPoint true Graphics.lineTo,
  plain "curveto" (addCurve false),
  plain "rcurveto" (addCurve true),
  plain "arc" (arc false),
  plain "arcn" (arc true),
  plain "arct" (discard arcTo),
  plain "arcto" do for value in ← arcTo do pushReal value,
  plain "closepath" (updateGraphics (·.closePath)),
  plain "pathbbox" do
    let { left, low, right, high } ← pathBounds
    for edge in [left, low, right, high] do pushReal edge,
  calling "pathforall" pathForAll,
  plain "setbbox" (drop 4),
  plain "flattenpath" do
    let { path, flatness, .. } ← graphics
    spend path.size
    let path := flattened path (·.lines flatness)
    updateGraphics ({ · with path })
    checkLength,
  plain "reversepath" do
    let { path, .. } ← graphics
    spend path.size
    setPath (reversed path)]

end Ps
