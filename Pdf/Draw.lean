import Pdf.Object

namespace Pdf

instance : Hashable Float := ⟨fun value => hash value.toBits⟩

/-- The affine map `(x, y) ↦ (a·x + c·y + e, b·x + d·y + f)`, in the order PDF and canvas both use. -/
structure Matrix where
  a : Float := 1
  b : Float := 0
  c : Float := 0
  d : Float := 1
  e : Float := 0
  f : Float := 0
deriving Repr, BEq, Hashable, Inhabited

inductive Segment where
  | move (x y : Float)
  | line (x y : Float)
  /-- A cubic Bézier: two control points, then the end point. -/
  | curve (x₁ y₁ x₂ y₂ x y : Float)
  | close
deriving Repr, BEq, Hashable, Inhabited

abbrev Path := Array Segment

inductive FillRule where
  | nonzero
  | evenOdd
deriving Repr, BEq, Inhabited

/-- sRGB, each component from 0 to 1, not premultiplied. -/
structure Color where
  red : Float := 0
  green : Float := 0
  blue : Float := 0
  alpha : Float := 1
deriving Repr, BEq, Hashable, Inhabited

structure GradientStop where
  offset : Float
  color : Color
deriving Repr, BEq, Inhabited

/-- Gradients extend past both ends; where a PDF says otherwise the reader clips them. -/
inductive Paint where
  | solid (color : Color)
  | linear (x₀ y₀ x₁ y₁ : Float) (stops : Array GradientStop)
  /-- Two circles, given in a space that `place` maps onto the page. -/
  | radial (x₀ y₀ r₀ x₁ y₁ r₁ : Float) (stops : Array GradientStop) (place : Matrix)
deriving Repr, BEq, Inhabited

inductive LineCap where
  | butt
  | round
  | square
deriving Repr, BEq, Hashable, Inhabited

inductive LineJoin where
  | miter
  | round
  | bevel
deriving Repr, BEq, Hashable, Inhabited

structure Pen where
  /-- Zero means the thinnest line the device can draw. -/
  width : Float := 1
  cap : LineCap := .butt
  join : LineJoin := .miter
  miterLimit : Float := 10
  dash : Array Float := #[]
  dashPhase : Float := 0
  /-- Shapes the nib. `width` and `dash` are measured before it applies, the path after. -/
  nib : Matrix := {}
deriving Repr, BEq, Hashable, Inhabited

inductive BlendMode where
  | normal
  | multiply
  | screen
  | overlay
  | darken
  | lighten
  | colorDodge
  | colorBurn
  | hardLight
  | softLight
  | difference
  | exclusion
  | hue
  | saturation
  | color
  | luminosity
deriving Repr, BEq, Hashable, Inhabited

/-- What a PDF calls them. -/
def BlendMode.names : List (String × BlendMode) := [
  ("Normal", .normal), ("Multiply", .multiply), ("Screen", .screen), ("Overlay", .overlay), ("Darken", .darken), ("Lighten", .lighten),
  ("ColorDodge", .colorDodge), ("ColorBurn", .colorBurn), ("HardLight", .hardLight), ("SoftLight", .softLight),
  ("Difference", .difference), ("Exclusion", .exclusion), ("Hue", .hue), ("Saturation", .saturation), ("Color", .color),
  ("Luminosity", .luminosity)]

inductive MaskKind where
  | alpha
  | luminosity
deriving Repr, BEq, Inhabited

/-- What is known of a font that a file names but does not hold. -/
structure SystemFont where
  name : String
  isSerif : Bool := false
  isMonospaced : Bool := false
  isBold : Bool := false
  isItalic : Bool := false
deriving Repr, BEq, Inhabited

/-- A run of text. `place` maps a space whose unit is the font size, with its origin at the start of the
baseline and `y` upwards, onto the page. `width` is measured in that space. -/
structure TextSpan where
  /-- The letters in the order in which they stand on the line. Hebrew and Arabic are read from its end, except for numbers. A sign above
  or below a letter comes after it where one reads them. -/
  text : String
  width : Float
  place : Matrix
  /-- Where each character ends. -/
  ends : Array Float := #[]
  /-- The number of the glyph that each character is from. -/
  numbers : Array Nat := #[]
deriving Repr, BEq, Inhabited

/-- One step of painting a page. Coordinates are in points from the page's top left corner, `y`
downwards, with rotation and cropping already applied. -/
inductive Command where
  /-- Remembers the clip and the blend mode until the matching `restore`. -/
  | save
  | restore
  | clip (path : Path) (rule : FillRule)
  | blend (mode : BlendMode)
  | fill (path : Path) (rule : FillRule) (paint : Paint)
  | stroke (path : Path) (pen : Pen) (paint : Paint)
  /-- Fills `glyphs[glyph]` by the nonzero rule, `place` mapping its outline onto the page. -/
  | glyph (glyph : Nat) (place : Matrix) (paint : Paint)
  /-- Fills `glyphs[glyph]` if there is a rule for that, and then strokes it if there is a pen. `place` maps the outline and the nib onto
  the page. -/
  | stamp (glyph : Nat) (place : Matrix) (fill? : Option (FillRule × Color)) (stroke? : Option (Pen × Color))
  /-- Draws text in the nearest font at hand to one that the file lacks, stretched to the span's width. -/
  | text (span : TextSpan) (font : SystemFont) (paint : Paint)
  /-- Draws `images[image]`. `place` maps the unit square onto the page, `(0, 0)` being the image's top
  left corner and `(1, 1)` its bottom right. -/
  | image (image : Nat) (place : Matrix) (alpha : Float)
  /-- Everything up to the matching `endGroup` is painted apart, then composited at once. -/
  | beginGroup (alpha : Float) (blend : BlendMode)
  /-- Inside a group: everything from here to `endGroup` paints the mask the group shows through. -/
  | beginMask (kind : MaskKind)
  | endGroup
deriving Repr, BEq, Inhabited

/-- An outline to fill many times. -/
structure Glyph where
  outline : Path
  /-- The same for every outline that looks the same, also in other files, so that a viewer can keep what it built from it. -/
  name : UInt64 := hash outline
deriving Repr, BEq, Inhabited

/-- An image as its file has it, with all that it takes to unpack it somewhere else. -/
structure Packed where
  /-- The image itself. A reference in it, or in one of the others, is an index of `others`. -/
  dict : Dict
  data : ByteArray
  /-- Its mask, and what tells the colours of its samples. -/
  others : Array (Dict × ByteArray)
  /-- Colour spaces that have names. -/
  spaces : Dict
  /-- What it paints if it is a stencil. -/
  ink : Color
deriving Hashable, Inhabited

inductive ImageData where
  /-- Eight-bit red, green, blue, and alpha for each pixel, rows from the top. -/
  | rgba (pixels : ByteArray)
  /-- A grey or colour JPEG file that a browser decodes as it stands. -/
  | jpeg (file : ByteArray)
  /-- An image that takes long to unpack. There are none unless a reader is told to leave large ones packed. -/
  | packed (image : Packed)
deriving Hashable, Inhabited

structure Image where
  width : Nat
  height : Nat
  data : ImageData
  /-- Whether the file asks for smooth steps between pixels, however large they are drawn. -/
  isSmooth : Bool := false
  /-- The same for every image that looks the same, also in other files, so that a viewer can keep what it built from it. -/
  name : UInt64
deriving Inhabited

inductive LinkTarget where
  /-- `top` is the distance from the page's top edge to scroll to. -/
  | page (index : Nat) (top : Option Float)
  | uri (uri : String)
deriving Repr, BEq, Inhabited

structure Link where
  x : Float
  y : Float
  width : Float
  height : Float
  target : LinkTarget
deriving Repr, BEq, Inhabited

/-- Where a picture is. `place` maps the unit square onto the page. -/
structure Inset where
  number : Nat
  place : Matrix
deriving Repr, BEq, Inhabited

/-- What a picture adds to a page. Its commands count its glyphs and images from 0 on. -/
structure Figure where
  /-- The same for every picture that adds the same, also in other files, so that nobody has to read it twice. -/
  name : UInt64
  commands : Array Command
  glyphs : Array Glyph
  images : Array Image
  text : Array TextSpan
  /-- Whether it sets a blend mode that reaches beyond it. -/
  blends : Bool
  /-- Whether nothing of it is missing because it would take too much to draw that. -/
  isWhole : Bool
  /-- How many operators and characters it takes to draw it. -/
  cost : Nat
deriving Inhabited

/-- One page, ready to paint. Its glyphs and pictures have numbers from 0 on, in the order in which it shows them. The
glyphs in a picture have the number of the picture. -/
structure Drawing where
  width : Float
  height : Float
  commands : Array Command := #[]
  glyphs : Array Glyph := #[]
  images : Array Image := #[]
  /-- All text on the page, drawn or not, for searching and selecting. -/
  text : Array TextSpan := #[]
  pictures : Array Inset := #[]
  links : Array Link := #[]
  /-- What the page has from pictures that are PDFs themselves. -/
  figures : Array Figure := #[]
  /-- Whether nothing of it is missing because it would take too much to draw that. -/
  isWhole : Bool := true
deriving Inhabited

structure OutlineItem where
  title : String
  target : Option LinkTarget
  isOpen : Bool
  children : Array OutlineItem
deriving Inhabited

end Pdf
