import Dvips.Drawing
import Pdf.Write

/-!
# Fonts for PostScript

PostScript only needs them for letters that it shows itself. `rf` from `texps.pro` defines a font under a short name, and gives the letters the
widths that TeX has for them. The outlines are no part of the program. The interpreter finds them by TeX's name of the font.
-/

namespace Dvips

open Pdf.Serialize (decimal hexDigit)

/-- The fonts of a document and those of its figures. -/
structure Fonts where
  /-- Those of the document, at their places there. -/
  uses : Array Tex.FontUse := #[]
  sources : Std.HashMap String Pdf.FontSource := {}

namespace Fonts

/-- The outlines, by TeX's names of the fonts, and by those that they have themselves, because a figure can ask for them. -/
def outlines (fonts : Fonts) : Std.HashMap String Font.Type1 :=
  let named := fonts.sources.toArray.filterMap fun (name, source) => match source with
    | .found { program := .type1 font, .. } => some (name, font)
    | _ => none
  let own := named.foldl (init := {}) fun outlines (_, font) => outlines.insertIfNew font.name font
  named.foldl (init := own) fun outlines (name, font) => outlines.insert name font

/-- Defines a font whose characters are pictures. -/
private def ofBitmaps (label : String) (font : Font.BitmapFont) : ByteArray :=
  let { size, metrics, resolution := own, pictures, .. } := font
  let hex (rows : ByteArray) : ByteArray := rows.foldl (init := .empty) fun out byte => (out.push (hexDigit (byte >>> 4))).push (hexDigit (byte &&& 15))
  let characters := metrics.characters.zipIdx.filterMap fun (character?, code) => character?.map fun character =>
    let { left, bottom, width, height, rows } := pictures.picture code
    let (width, height, rows) := if width == 0 || height == 0 then (1, 1, Pdf.zeros 1) else (width, height, rows)
    let numbers := s!"{width} {height} {128 - left} {127 + bottom + height} {pixels (character.width * size / 2 ^ 20)} {code}"
    "[<".toUTF8 ++ hex rows ++ s!">{numbers} D\n".toUTF8
  characters.foldl (init := s!"/{label} {characters.size} 256 {resolution} {own} dfs".toUTF8) (· ++ ·) ++ "E\n".toUTF8

/-- How far a letter leads in pixels, unless its font is not there. -/
def width? (fonts : Fonts) (font : Tex.FontUse) (code : Nat) : Option Int := do
  let (metrics, size) ← match fonts.sources[font.name]? with
    | some (.found { program := .type1 _, metrics, .. }) => some (metrics, font.size)
    | some (.bitmaps { metrics, size, .. }) => some (metrics, size)
    | _ => none
  return pixels (((metrics.characters.getD code none).elim 0 (·.width)) * size / 2 ^ 20)

/-- PostScript that defines a font. One without outlines and pictures becomes Times. -/
def definition (fonts : Fonts) (label : String) (font : Tex.FontUse) : ByteArray :=
  let { name, size, .. } := font
  let height := Pdf.Syntax.latin1 (decimal (.ofRatio (size * 100 * resolution) (7227 * 65536) 4) .empty)
  match fonts.sources[name]? with
  | some (.found { program := .type1 _, encoding, metrics, .. }) =>
    /- They stand from the last code to the first. -/
    let widths := (Array.range 256).foldr (init := "") fun code out => s!"{out}{(fonts.width? font code).getD 0} "
    /- Some fonts have a letter at a second place, for which TeX has no width. -/
    let names := (Array.range 256).foldl (init := .empty) fun out code =>
      let glyph := if (metrics.characters.getD code none).isSome then encoding.getD code "" else ""
      Pdf.Serialize.name (if glyph.isEmpty then ".notdef" else glyph) out
    s!"/{label} {widths}\{/Encoding[".toUTF8 ++ names ++ s!"]def}0 {height}".toUTF8 ++ Pdf.Serialize.name name .empty ++ " rf\n".toUTF8
  | some (.bitmaps font) => ofBitmaps label font
  | _ => s!"/{label}\{/Times-Roman findfont[{height} 0 0 -{height} 0 0]makefont setfont}def\n".toUTF8

end Fonts

end Dvips
