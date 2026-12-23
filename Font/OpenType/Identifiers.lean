import Pdf.Syntax

/-! How an OpenType font names what is in it. -/

namespace Font.OpenType

open Pdf.Syntax (byteAt)

/-- Four letters that name a table, a script, a language, or a feature. -/
abbrev Tag := UInt32

/-- Shorter names end in spaces. -/
def tag (name : String) : Tag :=
  let bytes := name.toUTF8
  (List.range 4).foldl (init := 0) fun tag i => tag <<< 8 ||| (if i < bytes.size then byteAt bytes i else 32).toUInt32

def Tag.text (tag : Tag) : String :=
  .ofList ([24, 16, 8, 0].map fun (shift : UInt32) => .ofNat (tag >>> shift).toUInt8.toNat)

/-- A glyph's number in its font. Glyph 0 stands for characters that the font doesn't have. -/
abbrev GlyphId := UInt32

end Font.OpenType
