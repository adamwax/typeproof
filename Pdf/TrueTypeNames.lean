import Pdf.TrueType

/-!
# Glyphs of a TrueType font by their names

An encoding file lists glyphs by their names. A TrueType font numbers its glyphs instead, and doesn't have to name them.
-/

namespace Pdf.TrueType

/-- The glyph that a name spells out: `uni20AC` is that of the character U+20AC, and `index17` is glyph 17. -/
private def spelledGlyph? (font : TrueType) (characters? : Option Nat) (name : String) : Option Nat :=
  match name.dropPrefix? "uni", name.dropPrefix? "index" with
  | some digits, _ => do font.lookup (← characters?) (← GlyphNames.hexadecimal? digits.toString.toUpper)
  | none, some digits => digits.toNat?
  | none, none => none

/-- The number of the glyph for each name in an encoding file. The font's own names come first. Glyph 0, which stands for
whatever a font lacks, is the answer for a name that nothing is known by. -/
def glyphsNamed (font : TrueType) (names : Array String) : Array Nat :=
  let numbers := font.names.zipIdx.foldl (init := ({} : Std.HashMap String Nat)) fun numbers (name, glyph) =>
    if name.isEmpty || name == ".notdef" then numbers else numbers.insertIfNew name glyph
  let characters? := font.characterMap? 3 1 <|> font.characterMap? 0 3
  let count := (font.table? "maxp").elim font.glyphs.size fun (maxp, _) => word16 font.data (maxp + 4)
  names.map fun name =>
    let glyph := (numbers[name]? <|> font.spelledGlyph? characters? name).getD 0
    if glyph < count then glyph else 0

end Pdf.TrueType
