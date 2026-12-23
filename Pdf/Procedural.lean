import Pdf.Interpret

/-! Glyphs that Type 3 fonts draw with operators. Most fill one shape, or paint one bitmap, in the colour of the text.
Those become outlines once, instead of being drawn anew wherever they stand. -/

namespace Pdf

/-- Where the opaque pixels of each row start and stop. -/
def opaqueRuns (pixels : ByteArray) (width row : Nat) : Array (Nat × Nat) :=
  let isOpaque (column : Nat) : Bool := Syntax.byteAt pixels (4 * (row * width + column) + 3) == 255
  let (runs, start) := width.fold (init := ((#[] : Array (Nat × Nat)), (none : Option Nat))) fun column _ (runs, start) =>
    match start, isOpaque column with
    | none, true => (runs, some column)
    | some first, false => (runs.push (first, column), none)
    | start, _ => (runs, start)
  start.elim runs fun first => runs.push (first, width)

/-- An image with more runs than this in a row is a picture, not a letter. -/
def mostRuns : Nat := 100

/-- Rectangles over the opaque pixels of an image, in the unit square that its place maps onto the page. A run that
is the same in the next row becomes part of a taller rectangle. -/
def opaqueShape? (width height : Nat) (pixels : ByteArray) : Option Path := Id.run do
  let edge (index count : Nat) : Float := index.toFloat / count.toFloat
  let mut path := #[]
  let mut growing : Array (Nat × Nat × Nat) := #[]
  for row in [0:height + 1] do
    let runs := if row < height then opaqueRuns pixels width row else #[]
    if runs.size > mostRuns then return none
    for (start, stop, top) in growing do
      if !runs.contains (start, stop) then
        path := path ++ ({ left := edge start width, low := edge top height, right := edge stop width,
                           high := edge row height } : Rectangle).path
    let before := growing
    growing := runs.map fun (start, stop) =>
      (before.find? fun (first, last, _) => first == start && last == stop).getD (start, stop, row)
  return path

/-- What a glyph's program draws as an outline, if it can be had as one. -/
def Face.outlineOf? (face : Face) (file : File) (program : ByteArray) : Option Path :=
  let context : Context :=
    { file, face := fun _ => default, bounds := { left := 0, low := 0, right := 0, high := 0 }, resources := face.resources }
  let canvas := Canvas.runStream 2 context program { graphics := { matrix := face.matrix }, budget := 100000 }
  if !canvas.ignoresColor then none
  else match canvas.commands with
    | #[.fill path .nonzero (.solid _)] => some path
    | #[.image index place _] => match canvas.images[index]? with
      | some { width, height, data := .rgba pixels, .. } => (opaqueShape? width height pixels).map (·.transform place)
      | _ => none
    | _ => none

/-- The same font, with outlines for the glyphs that have them. A program that draws nothing stays as it is, since it may
need resources of the page. -/
def Face.withOutlines (face : Face) (file : File) : Face :=
  let read (code : Nat) : Character :=
    let character := face.characters.get code
    match character.shape with
    | .program program => match face.outlineOf? file program with
      | some path => { character with shape := .outline path }
      | none => character
    | _ => character
  { face with characters := .ofFn 256 read }

end Pdf
