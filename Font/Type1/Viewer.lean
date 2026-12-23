import Font.Type1.Outline
import Pdf.Face

namespace Font.Type1

/-- Reads the `FontFile` of a PDF for the viewer, which wants outlines at a font size of 1. -/
def readOutlines (file : ByteArray) : Option Pdf.NamedOutlines := do
  let font ← (parse file).toOption
  let m := font.matrix.map (·.toFloat)
  let place : Pdf.Matrix := { a := m[0], b := m[1], c := m[2], d := m[3], e := m[4], f := m[5] }
  return {
    encoding := font.encoding
    outline := fun name => do
      let outline ← (← font.outline? name).toOption
      return outline.path.transform place }

end Font.Type1
