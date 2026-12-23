import Font.Type1.Subset
import Pdf.WriteTrueType
import Ps.Graphics
import Ps.Name

/-! What the page refers to by name: fonts, pictures, patterns, and shadings. -/

namespace Ps

open Pdf (Object)

/-- A stream compressed if that makes it smaller. -/
def deflated (dict : Pdf.Dict) (data : ByteArray) : Object :=
  let compressed := Pdf.compress data
  if compressed.size < data.size then .stream (dict.insert "Filter" (.name "FlateDecode")) compressed else .stream dict data

/-- Where the outlines of a font come from. -/
inductive Outlines where
  /-- One of the fonts that every viewer has, by its name. -/
  | standard (name : String)
  | type1 (font : Font.Type1)
  | trueType (name : String) (font : Pdf.TrueType)
  /-- A font whose glyphs a program draws. They are kept in units so many times as small as the font's own. -/
  | drawn (scale : Float)
deriving Inhabited

/-- How many of a font's own units make up its size. -/
def Outlines.unitsPerSize : Outlines → Float
  | .standard _ | .type1 _ => 1000
  | .trueType .. => 1
  | .drawn scale => 1000 / scale

/-- What a glyph does in text that runs down, in the font's own units. -/
structure DownMetrics where
  /-- How far it moves the pen. -/
  width : Float
  height : Float
  /-- Where the pen is on the glyph, seen from its usual origin. -/
  left : Float
  top : Float

/-- A glyph that the page uses. -/
structure GlyphUse where
  /-- How far it moves the pen, in the font's own units. -/
  width : Float := 0
  height : Float := 0
  down : Option DownMetrics := none
  /-- The number of the object that draws it, in a font whose glyphs a program draws, or that of the glyph in a TrueType
  font. -/
  object : Nat := 0
  /-- The number of its name, in a font whose glyphs a program draws. -/
  name : Nat := 0
  /-- Whether the font has it. -/
  isKnown : Bool := true
  /-- How many glyphs of the font were met before it. -/
  order : Nat := 0
deriving Inhabited

/-- Glyphs are known by the numbers of their names. This stands for a glyph that only has a code or a CID. -/
def numberKey (number : Nat) : Nat := 2 ^ 40 + number

def numberOf? (glyph : Nat) : Option Nat := if glyph < 2 ^ 40 then none else some (glyph - 2 ^ 40)

/-- What a glyph is called in the font that the PDF gets. -/
def glyphText (names : Names) (glyph : Nat) : String :=
  match numberOf? glyph with
  | some number => s!"cid{number}"
  | none => Pdf.Syntax.latin1 (names.bytes glyph)

/-- What the outlines of a font are known by. -/
inductive ProgramKey where
  /-- The block of its `CharStrings`, which copies of the font share. -/
  | outlines (block : Nat)
  /-- The number of a font that has none, and which of its parts they belong to. -/
  | font (number part : Nat)
deriving BEq, Hashable

structure Program where
  outlines : Outlines
  /-- The glyphs met so far. -/
  glyphs : Std.HashMap Nat GlyphUse := {}
deriving Inhabited

/-- A font of the PDF, which has up to 256 glyphs of a program. -/
structure PageFont where
  program : Nat
  codes : Array (Option Nat) := .replicate 256 none
deriving Inhabited

/-- A picture that the program keeps. -/
structure Form where
  /-- The coordinates in which it was begun, and the rectangle that it lies in there. -/
  matrix : Pdf.Matrix
  box : Pdf.Rectangle
  /-- Its place among the pictures of the page. -/
  image : Nat := 0

structure Resources where
  /-- The objects made for the page. Object number n is at place n - 1. The first one has all that streams find by name, which is only
  known in the end. -/
  objects : Array Object := #[.null]
  /-- The object numbers of pictures, patterns, and shadings, whose names count from 0. -/
  images : Array Nat := #[]
  patterns : Array Nat := #[]
  shadings : Array Nat := #[]
  /-- The ways of mixing that the page has used. -/
  mixings : Array Mixing := #[]
  /-- The pictures that the program keeps, by the names it gave them. -/
  forms : Std.HashMap Name Form := {}
  programs : Array Program := #[]
  programOf : Std.HashMap ProgramKey Nat := {}
  fonts : Array PageFont := #[]
  /-- The place among `patterns` of a pattern that has been painted with, by the number that it got when it was made. -/
  patternOf : Std.HashMap Nat Nat := {}
deriving Inhabited

namespace Resources

/-- Finds a place for a glyph among the fonts of the PDF, at the code that the program has for it if that is free. -/
def place (resources : Resources) (program glyph code : Nat) : Nat × Nat × Resources :=
  match go 0 resources.fonts.size with
  | some (font, place) =>
    if ((resources.fonts.getD font default).codes.getD place none).isSome then (font, place, resources)
    else (font, place, { resources with fonts := resources.fonts.modify font fun font =>
      { font with codes := font.codes.setIfInBounds place (some glyph) } })
  | none =>
    let font : PageFont := { program }
    let font := { font with codes := font.codes.setIfInBounds code (some glyph) }
    (resources.fonts.size, code, { resources with fonts := resources.fonts.push font })
where
  go (index : Nat) : Nat → Option (Nat × Nat)
    | 0 => none
    | left + 1 =>
      let font := resources.fonts.getD index default
      if font.program != program then go (index + 1) left
      else match font.codes.getD code none with
        | none => some (index, code)
        | some other => if other == glyph then some (index, code) else go (index + 1) left

end Resources

end Ps
