import Font.Virtual
import Tex.Engine.FontLoading
import Tex.PdfTeX.Arguments

/-!
# Virtual fonts and their metrics

A virtual font has a file that puts its characters together from those of other fonts. It repeats what its metrics should say, and
what those of the other fonts should. When such a font is needed for the first time, pdfTeX compares all of this. It writes a line
for each difference, and goes by the metrics.
-/

namespace Tex.Engine

/-- A length that a virtual font gives as a multiple of its size, which has to lie between -16 and 16 (§571). -/
private def lengthOf (size : Scaled) (multiple : Int) : Proc Scaled := proc do
  if multiple < -0x1000000 || multiple >= 0x1000000 then pdfError "store_scaled_f" "vf scaling"
  return fromFixWord size (.ofInt multiple)

/-- The font `name` at a size, whatever macros have made of it. If the job has none, it is loaded without a control sequence. -/
private def fontAt (name : String) (size : Scaled) : Proc Int32 := proc do
  for f in upTo 1 (← fontPtr.get) do
    if (← fontSize.get f) == size && decode (← stringBytes (← fontName.get f)) == name then return f
  readFontInfo nullCs (← stringNumber name) emptyString size

/-- Compares what a virtual font says about font `f` with its metrics, and writes lines that end with `place`. A checksum of 0 goes
with all others. Design sizes are compared as TeX keeps them, without their last four bits (§568). -/
private def compareHeader (f : Int32) (checksum designSize : Int) (place : String) : Proc Unit := proc do
  let known := (← fontCheck.get f).toInt
  if checksum != known && checksum != 0 && known != 0 then printNl s!"checksum mismatch in {place}"
  if designSize / 16 != (← fontDsize.get f).toInt then printNl s!"design size mismatch in {place}"

/-- Compares the virtual font `file` with the metrics of font `f`, and with those of the fonts that it takes characters from. -/
private def compareMetrics (f : Int32) (file : String) (font : Font.VirtualFont) : Proc Unit := proc do
  compareHeader f font.checksum font.designSize s!"font {file} ignored"
  let size ← fontSize.get f
  for base in font.fonts do
    let g ← fontAt base.name (← lengthOf size base.scale)
    if g != nullFont then
      compareHeader g base.checksum base.designSize s!"local font {base.name} in virtual font {file} ignored."
  for (code, multiple) in font.widths do
    let width ← lengthOf size multiple
    let c := Int32.ofNat code
    let info ← if c >= (← fontBc.get f) && c <= (← fontEc.get f) then charInfo f c else pure 0
    if !charExists info then pdfError file "invalid character code"
    if width != (← charWidth f info) then printNl s!"character width mismatch in font {file} ignored"

/-- Whether font `f` is a virtual one. -/
def isVirtualFont (f : Int32) : Proc Bool := proc do
  if let some known := (← pdfState).checkedFonts[f]? then return known
  let file := s!"{decode (← stringBytes (← fontName.get f))}.vf"
  let bytes? ← readBytes file
  changePdfState fun state => { state with checkedFonts := state.checkedFonts.insert f bytes?.isSome }
  if let some font := bytes?.bind (Font.VirtualFont.parse · |>.toOption) then compareMetrics f file font
  return bytes?.isSome

end Tex.Engine
