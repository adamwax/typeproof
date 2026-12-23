import Font.OpenType.Word
import Pdf.Geometry

/-!
# Scenes

What a drawing shows, once all is known about how it looks. Everything is where a PDF has it: in points, with `y` upwards.
-/

namespace Svg

open Pdf (Matrix Path FillRule Pen Color GradientStop BlendMode MaskKind Rectangle)

/-- Colours that change along a line or from one circle to another. They go on at both ends. -/
structure Gradient where
  /-- The points where it starts and ends, or the circles, each with its radius after the middle. -/
  ends : Array Float
  stops : Array GradientStop
  /-- Maps the space of these numbers onto the page. -/
  place : Matrix
deriving Inhabited

/-- Which part of a text is at its point. -/
inductive Anchor where
  | start
  | middle
  | end_
deriving BEq, Inhabited, Repr

inductive Shift where
  | none
  | above
  | below
deriving BEq, Inhabited, Repr

/-- A part of a line that LaTeX sets in one style. -/
structure Span where
  text : String
  isBold : Bool := false
  isItalic : Bool := false
  isSlanted : Bool := false
  color? : Option Color := none
  shift : Shift := .none
deriving BEq, Inhabited, Repr

/-- Whether the author has written LaTeX into a text, such as `$x_1$` or `\ref{fig_1}`. -/
def Span.isLatex (span : Span) : Bool := span.text.contains '\\' || span.text.contains '$'

/-- A text that LaTeX sets in the font of the document. -/
structure Label where
  lines : Array (Array Span)
  /-- The point where a line starts, or ends, or has its middle. -/
  x : Float
  y : Float
  anchor : Anchor := .start
  /-- How far down the lines this point is: 0 is the first one, 1 the last, and 0.5 the middle between them. LaTeX's lines can be
  further apart than those of the drawing, or less far. -/
  hold : Float := 0
  /-- How far it is turned to the left, in degrees. -/
  angle : Float := 0
  /-- Missing if the drawing leaves it to the document. -/
  color? : Option Color := none
  opacity : Float := 1
  /-- Parts of the lines that a document may have no font for, each with the number of a picture of it. -/
  parts : List (String × Nat) := []
deriving Inhabited, Repr

def Label.isLatex (label : Label) : Bool := label.lines.any (·.any (·.isLatex))

mutual

inductive Paint where
  | solid (color : Color)
  | gradient (gradient : Gradient)
  /-- A picture that is repeated in both directions. `place` maps the space of the picture onto the page. -/
  | tiles (cell : Rectangle) (place : Matrix) (opacity : Float) (items : Array Item)

inductive Item where
  /-- A path with what it is filled with and the pen that goes along it. Even with neither, it is a part of the drawing's area. -/
  | shape (path : Path) (rule : FillRule) (fill? : Option Paint) (line? : Option (Pen × Paint))
  /-- Glyphs of a font. `place` maps a space whose unit is the font's size onto the page, and `ink` is around all that they
  cover there. -/
  | word (font : Nat) (word : Font.OpenType.Word) (place : Matrix) (ink : Rectangle) (paint? : Option Paint)
  /-- An image of the document, whose unit square `place` maps onto the page, with `y` upwards. -/
  | picture (number : Nat) (place : Matrix) (opacity : Float)
  /-- What a text looks like, and the same for LaTeX. -/
  | text (labels : Array Label) (items : Array Item)
  | clipped (path : Path) (rule : FillRule) (items : Array Item)
  /-- What shows through a mask. -/
  | masked (kind : MaskKind) (mask items : Array Item)
  /-- What is put together first, and then laid over what is behind it. -/
  | blended (opacity : Float) (mode : BlendMode) (items : Array Item)

end

instance : Inhabited Item := ⟨.shape #[] .nonzero none none⟩
instance : Inhabited Paint := ⟨.solid {}⟩

/-! ## Opacity -/

def Gradient.faded (gradient : Gradient) (opacity : Float) : Gradient :=
  { gradient with stops := gradient.stops.map fun stop =>
      { stop with color := { stop.color with alpha := stop.color.alpha * opacity } } }

def Paint.faded (opacity : Float) : Paint → Paint
  | .solid color => .solid { color with alpha := color.alpha * opacity }
  | .gradient colors => .gradient (colors.faded opacity)
  | .tiles cell place own items => .tiles cell place (own * opacity) items

/-- Lets what is behind some items show through. Items that don't lie over each other need no group for that. -/
def faded (opacity : Float) (items : Array Item) : Array Item :=
  if opacity ≥ 1 then items
  else match items with
    | #[.shape path rule (some paint) none] => #[.shape path rule (some (paint.faded opacity)) none]
    | #[.shape path rule none (some (pen, paint))] => #[.shape path rule none (some (pen, paint.faded opacity))]
    | #[.picture number place own] => #[.picture number place (own * opacity)]
    | #[.word font word place ink (some paint)] => #[.word font word place ink (some (paint.faded opacity))]
    | #[] => #[]
    | _ => #[.blended opacity .normal items]

/-! ## Moving -/

mutual

/-- Moves a paint along with what it is on. -/
partial def Paint.moved (matrix : Matrix) : Paint → Paint
  | .solid color => .solid color
  | .gradient gradient => .gradient { gradient with place := gradient.place * matrix }
  | .tiles cell place opacity items => .tiles cell (place * matrix) opacity items

/-- Moves what a picture inside of a drawing shows to its place there. LaTeX doesn't set the texts of such pictures. -/
partial def Item.moved (matrix : Matrix) (item : Item) : Array Item :=
  let all (items : Array Item) : Array Item := items.flatMap (·.moved matrix)
  match item with
  | .shape path rule fill? line? =>
    let line? := line?.map fun (pen, paint) => ({ pen with nib := pen.nib * matrix }, paint.moved matrix)
    #[.shape (path.transform matrix) rule (fill?.map (·.moved matrix)) line?]
  | .word font word place ink paint? => #[.word font word (place * matrix) (ink.transform matrix) (paint?.map (·.moved matrix))]
  | .picture number place opacity => #[.picture number (place * matrix) opacity]
  | .text _ items => all items
  | .clipped path rule items => #[.clipped (path.transform matrix) rule (all items)]
  | .masked kind mask items => #[.masked kind (all mask) (all items)]
  | .blended opacity mode items => #[.blended opacity mode (all items)]

end

/-! ## Layers -/

/-- A drawing as LaTeX puts it together: pictures without a text, and between them the texts. -/
inductive Layer where
  | picture (items : Array Item)
  | text (label : Label)

mutual

/-- Whether there is anything to see. -/
partial def Item.shows : Item → Bool
  | .shape _ _ fill? line? => fill?.isSome || line?.isSome
  | .word _ _ _ _ paint? => paint?.isSome
  | .picture .. => true
  | .text _ items | .clipped _ _ items | .masked _ _ items | .blended _ _ items => items.any Item.shows

/-- Parts a drawing where its texts are. What holds for a group holds for each of its parts. -/
partial def layersOf (items : Array Item) : Array Layer :=
  (items.flatMap layersIn).foldl (init := #[]) fun layers layer =>
    match layer, layers.back? with
    | .picture items, some (.picture before) => layers.pop.push (.picture (before ++ items))
    | _, _ => layers.push layer
where
  layersIn (item : Item) : Array Layer :=
    let around (inside : Array Item) (wrap : Array Item → Item) (opacity : Float := 1) : Array Layer :=
      (layersOf inside).map fun
        | .picture items => .picture #[wrap items]
        | .text label => .text { label with opacity := label.opacity * opacity }
    match item with
    | .text labels _ => labels.map .text
    | .clipped path rule items => around items (.clipped path rule ·)
    | .masked kind mask items => around items (.masked kind mask ·)
    | .blended opacity mode items => around items (.blended opacity mode ·) opacity
    | item => if item.shows then #[.picture #[item]] else #[]

end

end Svg
