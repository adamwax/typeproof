import Pdf.Geometry
import Ps.Value

/-! PostScript's graphics state. Paths and matrices lead to the page, whose unit is the point and whose origin is the lower
left corner of the picture. -/

namespace Ps

open Pdf (Matrix Segment Path FillRule Rectangle)

/-- What a painting operator paints with, in the terms of PDF. -/
inductive Paint where
  | gray (level : Float)
  | rgb (red green blue : Float)
  | cmyk (cyan magenta yellow black : Float)
  /-- A pattern by its place among the resources, with the colour for one that only has a shape. -/
  | pattern (number : Nat) (color : Array Float)
deriving Repr, BEq, Inhabited

/-- One of the paths that nothing is painted outside of. -/
structure ClipStep where
  /-- Differs between any two steps that a program has made. -/
  id : Nat
  path : Path
  rule : FillRule
  /-- A rectangle around what this step and all before it let through. -/
  bounds : Rectangle
deriving Inhabited

/-- The clipping path, as the paths that it is the intersection of. The last one comes first. -/
abbrev Clip := List ClipStep

structure Stroke where
  width : Float := 1
  cap : Nat := 0
  join : Nat := 0
  miterLimit : Float := 10
  dash : Array Float := #[]
  dashPhase : Float := 0
deriving Repr, BEq, Inhabited

/-- How things mix with what they are painted on. -/
structure Mixing where
  /-- How much areas and lines hide of it, from 0 to 1. -/
  fill : Float := 1
  line : Float := 1
  /-- Whether that tells how much there is of a thing rather than how dense it is, which only matters in a group. -/
  isShape : Bool := false
  /-- PDF's name for the way in which the colours mix. -/
  mode : String := "Normal"
deriving Repr, BEq, Inhabited

structure Graphics where
  matrix : Matrix := {}
  path : Path := #[]
  /-- The current point, if there is one, and the one where its subpath starts. -/
  point : Option (Float × Float) := none
  start : Float × Float := (0, 0)
  /-- The colour space and the colour, as the program gave them. -/
  space : Value := .null
  color : Array Value := #[]
  paint : Paint := .gray 0
  mixing : Mixing := {}
  stroke : Stroke := {}
  flatness : Float := 1
  strokeAdjust : Bool := false
  clip : Clip := []
  /-- The dictionary of the current font. -/
  font : Option Nat := none
  /-- The procedures of `settransfer` and `setcolortransfer`, for red, green, blue, and gray. -/
  transfer : Array Value := #[]
  /-- Things that only a printer goes by, kept for programs that ask for them again. -/
  halftone : Array (String × Value) := #[]
deriving Inhabited

namespace Graphics

/-- Whether the path has something to go on from. -/
def hasPoint (graphics : Graphics) : Bool := graphics.point.isSome

@[inline] def moveTo (x y : Float) (graphics : Graphics) : Graphics :=
  { graphics with path := pushMove graphics.path x y, point := some (x, y), start := (x, y) }
where
  /-- A second move in a row takes the place of the first. -/
  @[inline] pushMove (path : Path) (x y : Float) : Path :=
    match path.back? with
    | some (.move ..) => path.set! (path.size - 1) (.move x y)
    | _ => path.push (.move x y)

/-- Adds more subpaths. A move that nothing follows has no part in the path then. -/
def append (more : Path) (graphics : Graphics) : Graphics :=
  let { path, .. } := graphics
  let graphics := { graphics with path := #[] }
  let path := if !more.isEmpty && path.back? matches some (.move ..) then path.pop else path
  { graphics with path := path ++ more }

/-- After `closepath`, a line starts a new subpath where the closed one started. -/
@[inline] def reopen (graphics : Graphics) : Graphics :=
  match graphics.path.back? with
  | some .close => { graphics with path := graphics.path.push (.move graphics.start.1 graphics.start.2) }
  | _ => graphics

@[inline] def lineTo (x y : Float) (graphics : Graphics) : Graphics :=
  let graphics := graphics.reopen
  { graphics with path := graphics.path.push (.line x y), point := some (x, y) }

@[inline] def curveTo (x₁ y₁ x₂ y₂ x y : Float) (graphics : Graphics) : Graphics :=
  let graphics := graphics.reopen
  { graphics with path := graphics.path.push (.curve x₁ y₁ x₂ y₂ x y), point := some (x, y) }

def closePath (graphics : Graphics) : Graphics :=
  match graphics.path.back? with
  | none | some .close => graphics
  | _ => { graphics with path := graphics.path.push .close, point := some graphics.start }

def newPath (graphics : Graphics) : Graphics :=
  { graphics with path := #[], point := none }

end Graphics

/-- The smallest rectangle around the points of a path, its control points among them. -/
def boundsOf? (path : Path) : Option Rectangle :=
  path.foldl (init := none) fun bounds segment =>
    match segment with
    | .move x y | .line x y => some (add bounds x y)
    | .curve x₁ y₁ x₂ y₂ x y => some (add (some (add (some (add bounds x₁ y₁)) x₂ y₂)) x y)
    | .close => bounds
where
  add (bounds : Option Rectangle) (x y : Float) : Rectangle :=
    match bounds with
    | none => { left := x, low := y, right := x, high := y }
    | some r => { left := min r.left x, low := min r.low y, right := max r.right x, high := max r.high y }

end Ps
