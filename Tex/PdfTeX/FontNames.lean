import Tex.PdfTeX.Expansion
import Tex.PdfTeX.VirtualFonts

/-!
# What the PDF calls fonts

All sizes of a font share a name. The number in it is that of the first of them that is on a page or that macros ask about.
Virtual fonts have no names, since only the fonts that they take characters from are in the PDF.
-/

namespace Tex.Engine

/-- The number in the PDF's name for font `f`, which isn't virtual. -/
def fontNumber (f : Int32) : TexM Nat := do
  let name := decode (← stringBytes (← fontName.get f))
  if let some (_, number) := (← pdfState).extras.fontNumbers.find? (·.1 == name) then return number
  let number := f.toNatClampNeg
  changePdfState fun state => { state with extras.fontNumbers := state.extras.fontNumbers.push (name, number) }
  return number

/-- Gives a name to the font that the characters of font `f` are from, now that one of them goes to the PDF. It is another
one if there is more space between the characters of `f`, or if they are wider or narrower. -/
def nameFont (f : Int32) : Proc Unit := proc do
  let unspaced ← unspacedFont f
  let f := if unspaced == nullFont then f else unspaced
  let original ← originalFont.get f
  let f := if original == nullFont then f else original
  if !(← isVirtualFont f) then discard (fontNumber f)

end Tex.Engine
