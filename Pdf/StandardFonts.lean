import Pdf.Encoding
import Pdf.Geometry

/-! The fonts that a PDF may name without holding them or saying how wide their characters are. -/

namespace Pdf.StandardFonts

/-- The widths of glyphs in thousandths of the font's size, by the name of the font and that of the glyph. -/
def widths : Thunk (Std.HashMap String (Std.HashMap String Nat)) := .mk fun _ => Id.run do
  let mut fonts := {}
  let mut font := ""
  for line in (include_str "standardwidths.txt").splitOn "\n" do
    if line.startsWith "#" then continue
    let items := words line
    match items[0]?, (items[0]?.bind String.toNat?) with
    | some _, some width =>
      fonts := fonts.alter font fun glyphs =>
        some ((items.extract 1 items.size).foldl (·.insert · width) (glyphs.getD {}))
    | some name, none => font := name
    | none, _ => pure ()
  return fonts

/-- The standard font that comes nearest to one that a file only names. -/
def nearest (font : SystemFont) : String :=
  let suffix (bold italic both : String) : String :=
    if font.isBold && font.isItalic then both else if font.isBold then bold else if font.isItalic then italic else ""
  if font.name.startsWith "Symbol" then "Symbol"
  else if font.name.startsWith "ZapfDingbats" then "ZapfDingbats"
  else if font.isSerif then
    if font.isBold || font.isItalic then "Times-" ++ suffix "Bold" "Italic" "BoldItalic" else "Times-Roman"
  else "Helvetica" ++ suffix "-Bold" "" "-Bold"

/-- How wide a glyph is in the standard font nearest to one, in thousandths of its size. -/
def width (font : SystemFont) (glyph : String) : Nat :=
  if font.isMonospaced then 600 else ((widths.get[nearest font]?.bind (·[glyph]?)).getD 0)

/-- The encoding of a standard font whose glyphs are not letters. -/
def ownEncoding? (font : SystemFont) : Option Encoding :=
  match nearest font with
  | "Symbol" => some .symbol
  | "ZapfDingbats" => some .zapfDingbats
  | _ => none

/-- Outlines of the plainest glyphs of ZapfDingbats, for a font of size 1, going by how far they reach in Adobe's font. Plots
draw their points with these, and often stroke them, which a system's font can't be asked to do. -/
def shape? (font : SystemFont) (glyph : String) : Option Path :=
  let box (right : Float) : Path := ({ left := 0.035, low := 0, right, high := 0.692 } : Rectangle).path
  if nearest font != "ZapfDingbats" then none
  else match glyph with
    | "a71" => some (.circle 0.396 0.3455 0.36)
    | "a73" => some (box 0.726)
    | "a76" => some #[.move 0.035 0, .line 0.858 0, .line 0.4465 0.705, .close]
    | "a77" => some #[.move 0.035 0.692, .line 0.858 0.692, .line 0.4465 (-0.014), .close]
    | "a78" => some #[.move 0.035 0.3455, .line 0.3945 (-0.014), .line 0.754 0.3455, .line 0.3945 0.705, .close]
    | "a82" => some (box 0.104)
    | "a83" => some (box 0.242)
    | "a84" => some (box 0.38)
    | _ => none

end Pdf.StandardFonts
