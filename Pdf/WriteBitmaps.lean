import Pdf.Content
import Pdf.WriteFont

/-!
# Fonts made of pixels in a PDF

They are Type 3 fonts, in which a procedure draws each character. Everything is rounded as in pdfTeX, so that both files look
the same.
-/

open Font.PostScript

namespace Pdf.Write

/-- How large a pixel is, as a multiple of the font's size. pdfTeX divides by the size with three digits after the point. -/
def pixelSize (font : Font.BitmapFont) : Decimal :=
  let size := Content.thousandths font.size
  .ofRatio (72 * 1000) (font.resolution * size.natAbs) 5

/-- How far each code moves the pen, in pixels. pdfTeX divides by the size that it writes, which has four digits after the
point, but cuts off what makes less than a scaled point. -/
def pixelWidths (font : Font.BitmapFont) : Array Decimal :=
  let { size, metrics, .. } := font
  let written := (Decimal.ofRatio (size * 7200) (7227 * 65536) 4).mantissa
  let rounded := size - (size * 10 ^ 6 - written * 6578176).tdiv (10 ^ 6)
  let pixel := pixelSize font
  metrics.characters.map fun character => character.elim 0 fun { width, .. } =>
    .ofRatio (width * size / 2 ^ 20 * 10 ^ 5) (rounded * pixel.mantissa).natAbs 2

/-- How far each code of a font moves the pen, in thousandths of the font's size. -/
def _root_.Pdf.FontSource.widths : FontSource → Array Decimal
  | .bitmaps font =>
    let pixel := pixelSize font
    (pixelWidths font).map fun width => { mantissa := width.mantissa * pixel.mantissa, places := width.places + pixel.places - 3 }
  | source => Write.widths source.metrics

/-- The left, lower, right, and upper edge of what a character covers, in pixels, given how far it moves the pen. As in pdfTeX,
that is one pixel more on the right, and a blank character covers all that the pen moves over. -/
private def edges (advance : Decimal) (picture : Font.Bitmap) : Vector Int 4 :=
  let { left, bottom, width, height, .. } := picture
  if height == 0 then #v[0, 0, (Decimal.ofRatio advance.mantissa (10 ^ advance.places) 0).mantissa + 1, 1]
  else #v[left, bottom, left + width + 1, bottom + height]

/-- Adds a font whose characters are drawn from their pictures. Returns what its dictionary has. -/
def embedBitmaps (font : Font.BitmapFont) (name : String) (codes : Array Nat) : BuildM Dict := do
  let widths := pixelWidths font
  let glyph (code : Nat) := s!"a{code}"
  let mut procedures := #[]
  let mut box? : Option (Vector Int 4) := none
  for code in codes do
    let advance := widths.getD code 0
    let picture := font.pictures.picture code
    let { left, bottom, width, height, rows } := picture
    let edges := edges advance picture
    box? := some <| box?.elim edges fun box =>
      #v[min box[0] edges[0], min box[1] edges[1], max box[2] edges[2], max box[3] edges[3]]
    let mut out := Serialize.decimal advance .empty
    out := Serialize.text s!" 0 {edges[0]} {edges[1]} {edges[2]} {edges[3]} d1\n" out
    if height > 0 then
      out := Serialize.text s!"q\n{width} 0 0 {height} {left} {bottom} cm\nBI\n/W {width}\n/H {height}\n/IM true\n" out
      out := Serialize.text "\nEI\nQ\n" (Serialize.text "/BPC 1\n/D [1 0]\nID " out ++ rows)
    procedures := procedures.push (glyph code, Object.ref (← add (Builder.deflated .empty out)) 0)
  let pixel := Object.real (pixelSize font)
  return ⟨#[("Type", .name "Font"), ("Subtype", .name "Type3"), ("Name", .name name),
    ("FontMatrix", .array #[pixel, 0, 0, pixel, 0, 0]),
    ("FontBBox", .array ((box?.getD (.replicate 4 0)).toArray.map .int)),
    ("Resources", .dict ⟨#[("ProcSet", .array #[.name "PDF", .name "ImageB"])]⟩)] ++ widthEntries codes widths ++
    #[("Encoding", differences (codes.map fun code => (code, glyph code))), ("CharProcs", .dict ⟨procedures⟩)]⟩

end Pdf.Write
