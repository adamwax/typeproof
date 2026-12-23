import Pdf.Draw

namespace Pdf

namespace Matrix

/-- Applies `first`, then `second`. -/
def mul (first second : Matrix) : Matrix where
  a := first.a * second.a + first.b * second.c
  b := first.a * second.b + first.b * second.d
  c := first.c * second.a + first.d * second.c
  d := first.c * second.b + first.d * second.d
  e := first.e * second.a + first.f * second.c + second.e
  f := first.e * second.b + first.f * second.d + second.f

instance : Mul Matrix := ⟨mul⟩

def scale (x y : Float) : Matrix := { a := x, d := y }

def translate (x y : Float) : Matrix := { e := x, f := y }

@[inline] def applyX (m : Matrix) (x y : Float) : Float := m.a * x + m.c * y + m.e
@[inline] def applyY (m : Matrix) (x y : Float) : Float := m.b * x + m.d * y + m.f

def determinant (m : Matrix) : Float := m.a * m.d - m.b * m.c

/-- The map that undoes `m`, if `m` does not flatten the plane. -/
def inverse? (m : Matrix) : Option Matrix :=
  let determinant := m.determinant
  if determinant == 0 || !determinant.isFinite then none
  else some {
    a := m.d / determinant
    b := -m.b / determinant
    c := -m.c / determinant
    d := m.a / determinant
    e := (m.c * m.f - m.d * m.e) / determinant
    f := (m.b * m.e - m.a * m.f) / determinant }

/-- How much `m` enlarges lengths, averaged over directions. -/
def scaleFactor (m : Matrix) : Float := m.determinant.abs.sqrt

/-- Whether `m` keeps angles, so that circles stay circles. -/
def isSimilarity (m : Matrix) : Bool :=
  let tolerance := 1e-4 * (m.a.abs + m.b.abs + m.c.abs + m.d.abs)
  ((m.a - m.d).abs ≤ tolerance && (m.b + m.c).abs ≤ tolerance)
    || ((m.a + m.d).abs ≤ tolerance && (m.b - m.c).abs ≤ tolerance)

/-- Reads the six numbers of a PDF matrix. -/
def ofFloats? (values : Array Float) : Option Matrix :=
  if h : 6 ≤ values.size then
    some { a := values[0], b := values[1], c := values[2], d := values[3], e := values[4], f := values[5] }
  else none

end Matrix

/-- How far a line can reach beyond its path, with its corners and its ends. -/
def Pen.reach (pen : Pen) : Float :=
  let { nib := { a, b, c, d, .. }, cap, join, miterLimit, .. } := pen
  let squares := a * a + b * b + c * c + d * d
  let longest := ((squares + (max 0 (squares * squares - 4 * pen.nib.determinant * pen.nib.determinant)).sqrt) / 2).sqrt
  let ends := if cap == .square then 1.5 else 1
  pen.width / 2 * longest * if join == .miter then max ends miterLimit else ends

def Segment.transform (m : Matrix) : Segment → Segment
  | .move x y => .move (m.applyX x y) (m.applyY x y)
  | .line x y => .line (m.applyX x y) (m.applyY x y)
  | .curve x₁ y₁ x₂ y₂ x y =>
    .curve (m.applyX x₁ y₁) (m.applyY x₁ y₁) (m.applyX x₂ y₂) (m.applyY x₂ y₂) (m.applyX x y) (m.applyY x y)
  | .close => .close

def Path.transform (path : Path) (m : Matrix) : Path :=
  path.map (Segment.transform m)

/-- How far along the tangent a Bézier curve's control points stand to draw a quarter of a circle. -/
def quarterArc : Float := 0.5522847498

def Path.circle (x y r : Float) : Path :=
  let k := r * quarterArc
  #[.move (x + r) y, .curve (x + r) (y + k) (x + k) (y + r) x (y + r), .curve (x - k) (y + r) (x - r) (y + k) (x - r) y,
    .curve (x - r) (y - k) (x - k) (y - r) x (y - r), .curve (x + k) (y - r) (x + r) (y - k) (x + r) y, .close]

structure Rectangle where
  left : Float
  low : Float
  right : Float
  high : Float
deriving Repr, BEq, Hashable, Inhabited

namespace Rectangle

/-- Reads two opposite corners in either order. -/
def ofFloats? (values : Array Float) : Option Rectangle :=
  if h : 4 ≤ values.size then
    some {
      left := min values[0] values[2], low := min values[1] values[3]
      right := max values[0] values[2], high := max values[1] values[3] }
  else none

def width (r : Rectangle) : Float := r.right - r.left
def height (r : Rectangle) : Float := r.high - r.low
def middle (r : Rectangle) : Float × Float := ((r.left + r.right) / 2, (r.low + r.high) / 2)

def intersect (r s : Rectangle) : Rectangle where
  left := max r.left s.left
  low := max r.low s.low
  right := min r.right s.right
  high := min r.high s.high

/-- Whether they have a point in common. -/
def meets (r s : Rectangle) : Bool := r.left ≤ s.right && s.left ≤ r.right && r.low ≤ s.high && s.low ≤ r.high

/-- The smallest rectangle around both. -/
def join (r s : Rectangle) : Rectangle where
  left := min r.left s.left
  low := min r.low s.low
  right := max r.right s.right
  high := max r.high s.high

/-- Moves each side out by this much. -/
def widen (r : Rectangle) (margin : Float) : Rectangle where
  left := r.left - margin
  low := r.low - margin
  right := r.right + margin
  high := r.high + margin

def path (r : Rectangle) : Path :=
  #[.move r.left r.low, .line r.right r.low, .line r.right r.high, .line r.left r.high, .close]

/-- The one that a path runs around, if it stands upright. -/
def ofPath? : Path → Option Rectangle
  | #[.move x₀ y₀, .line x₁ y₁, .line x₂ y₂, .line x₃ y₃, .close] => do
    guard (x₀ == x₁ && y₁ == y₂ && x₂ == x₃ && y₃ == y₀ || y₀ == y₁ && x₁ == x₂ && y₂ == y₃ && x₃ == x₀)
    return { left := min x₀ x₂, low := min y₀ y₂, right := max x₀ x₂, high := max y₀ y₂ }
  | _ => none

/-- The smallest upright rectangle around the image of `r`. -/
def transform (r : Rectangle) (m : Matrix) : Rectangle where
  left := min (m.a * r.left) (m.a * r.right) + min (m.c * r.low) (m.c * r.high) + m.e
  low := min (m.b * r.left) (m.b * r.right) + min (m.d * r.low) (m.d * r.high) + m.f
  right := max (m.a * r.left) (m.a * r.right) + max (m.c * r.low) (m.c * r.high) + m.e
  high := max (m.b * r.left) (m.b * r.right) + max (m.d * r.low) (m.d * r.high) + m.f

end Rectangle

end Pdf
