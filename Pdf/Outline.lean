import Pdf.Geometry

namespace Pdf

/-- Draws an outline with a pen that moves by steps, as font programs do. -/
structure OutlinePen where
  path : Path := #[]
  x : Float := 0
  y : Float := 0
  isOpen : Bool := false
deriving Inhabited

namespace OutlinePen

def close (pen : OutlinePen) : OutlinePen :=
  if pen.isOpen then { pen with path := pen.path.push .close, isOpen := false } else pen

def move (pen : OutlinePen) (dx dy : Float) : OutlinePen :=
  let pen := pen.close
  { pen with x := pen.x + dx, y := pen.y + dy }

/-- Starts a contour at the current point if none is open. -/
def start (pen : OutlinePen) : OutlinePen :=
  if pen.isOpen then pen else { pen with path := pen.path.push (.move pen.x pen.y), isOpen := true }

def line (pen : OutlinePen) (dx dy : Float) : OutlinePen :=
  let pen := pen.start
  let x := pen.x + dx
  let y := pen.y + dy
  { pen with path := pen.path.push (.line x y), x, y }

def curve (pen : OutlinePen) (dx₁ dy₁ dx₂ dy₂ dx₃ dy₃ : Float) : OutlinePen :=
  let pen := pen.start
  let x₁ := pen.x + dx₁
  let y₁ := pen.y + dy₁
  let x₂ := x₁ + dx₂
  let y₂ := y₁ + dy₂
  let x := x₂ + dx₃
  let y := y₂ + dy₃
  { pen with path := pen.path.push (.curve x₁ y₁ x₂ y₂ x y), x, y }

end OutlinePen

end Pdf
