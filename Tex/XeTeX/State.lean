import Font.OpenType.Open

/-!
# What XeTeX keeps besides TeX's integers
-/

namespace Tex.XeTex

open Font.OpenType (Library OpenedFont Word)

structure State where
  /-- How far a character may go into the margin, in thousandths of its font's quad, by `lpCode` or `rpCode`, the font, and
  the number of the character, or of the glyph if XeTeX sets the font's words as a whole. -/
  marginCodes : Std.HashMap (Int32 × Int32 × Int32) Int32 := {}
  /-- What opens OpenType fonts, once the job has asked for one. -/
  library? : Option Library := none
  /-- The OpenType fonts that the job uses, by the numbers that TeX has for them. -/
  fonts : Array (Option OpenedFont) := #[]
  /-- The numbers of the OpenType fonts that something on the pages is in, in the order in which that got there. -/
  usedFonts : Array Int32 := #[]
  /-- What the author has been told about fonts that aren't here. -/
  notices : Array String := #[]
  /-- The words in TeX's lists, by the numbers that their nodes have, and the numbers that no node has any more. -/
  words : Array Word := #[]
  freeWords : Array Nat := #[]
  /-- What fonts have made of texts, by the number of the font, whether the word is as high and as deep as its glyphs, and the text. The
  same words come again and again in most documents. -/
  shaped : Std.HashMap (Int32 × Bool × Array UInt32) Word := {}
deriving Inhabited

end Tex.XeTex
