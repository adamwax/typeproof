import Font.OpenType.Identifiers

/-!
# Words

What becomes of a text in an OpenType font: the engine breaks lines between words, a page holds them, and the PDF shows their
glyphs. All lengths are in scaled points.
-/

namespace Font.OpenType

/-- A glyph in its place in a word. -/
structure PlacedGlyph where
  /-- Its number in the font, which is also its code in a PDF. -/
  id : GlyphId
  /-- How far to the right of the word's start it's drawn. -/
  x : Int
  /-- How far its baseline is below that of the word, as places on a page are measured. -/
  y : Int
  /-- Where in the word's text the characters start that it stands for. They end where those of another glyph start. Several
  glyphs can stand for the same characters together, such as a letter and its accent. -/
  cluster : Nat
deriving BEq, Inhabited, Repr

/-- A text that has been set in a font, such as a word, or two of them with the space between. -/
structure Word where
  /-- The characters in the order in which they are read. -/
  text : Array UInt32
  /-- The glyphs in the order in which they are drawn. That is from left to right, also in Arabic, whose text starts with the
  last glyph then. -/
  glyphs : Array PlacedGlyph
  /-- How far the word moves the pen. The widths of its glyphs may not add up to this, since each of them is rounded. -/
  width : Int
  height : Int
  depth : Int
deriving BEq, Inhabited, Repr

end Font.OpenType
