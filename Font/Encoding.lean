import Font.PostScript
import Pdf.Encoding

/-! Encoding files, which say what glyph each character code of a font selects. -/

namespace Font

open PostScript (token?)
open Pdf (Encoding)

/-- Reads glyph names up to the bracket that closes them, and says where they end. -/
def readGlyphNames (data : ByteArray) (start : Nat) : Except String (Encoding × Nat) := do
  let mut encoding : Encoding := .replicate 256 ""
  let mut position := start
  let mut code := 0
  repeat
    let some { token, stop, .. } := token? data position | throw "a list of glyph names has no end"
    position := stop
    match token with
    | .literal name =>
      encoding := encoding.setIfInBounds code (if name == ".notdef" then "" else name)
      code := code + 1
    | .word "]" => break
    | _ => throw s!"a list of glyph names has something else in it before byte {stop}"
  return (encoding, position)

/-- Reads an encoding file such as `8r.enc`. Codes past the end of a short list select nothing. -/
def parseEncoding (file : ByteArray) : Except String Encoding := do
  let mut position := 0
  repeat
    let some { token, stop, .. } := token? file position | throw "an encoding file has no glyph names"
    position := stop
    if token == .word "[" then break
  return (← readGlyphNames file position).1

end Font
