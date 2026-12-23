import Tex.PdfTeX.Codes

/-!
# The numbers XeTeX's primitives have here

What XeTeX has under another name in pdfTeX has that number, as `\strcmp` has that of `\pdfstrcmp`.
-/

namespace Tex.Engine

/-- §416. Integers that `lastItemCmd` fetches. -/
codes 46
  xeTeXVersionCode xeTeXCountGlyphsCode xeTeXCountVariationsCode xeTeXVariationCode xeTeXFindVariationByNameCode
  xeTeXVariationMinCode xeTeXVariationMaxCode xeTeXVariationDefaultCode xeTeXCountFeaturesCode xeTeXFeatureCodeCode
  xeTeXFindFeatureByNameCode xeTeXIsExclusiveFeatureCode xeTeXCountSelectorsCode xeTeXSelectorCodeCode
  xeTeXFindSelectorByNameCode xeTeXIsDefaultSelectorCode xeTeXOTCountScriptsCode xeTeXOTCountLanguagesCode
  xeTeXOTCountFeaturesCode xeTeXOTScriptCode xeTeXOTLanguageCode xeTeXOTFeatureCode xeTeXMapCharToGlyphCode
  xeTeXGlyphIndexCode xeTeXFontTypeCode xeTeXFirstCharCode xeTeXLastCharCode xeTeXPdfPageCountCode
/-- §416. A dimension that `lastItemCmd` fetches. -/
abbrev xeTeXGlyphBoundsCode : Int32 := xeTeXPdfPageCountCode + 1
/-- §468 -/
codes 34
  xeTeXRevisionCode xeTeXVariationNameCode xeTeXFeatureNameCode xeTeXSelectorNameCode xeTeXGlyphNameCode xeTeXUcharCode
  xeTeXUcharcatCode
/-- §1222. `\Umathcharnumdef` and `\Umathchardef`. -/
codes 8 xeTeXMathCharNumDefCode xeTeXMathCharDefCode
/-- §1341 -/
codes 47
  picFileCode pdfFileCode glyphCode xeTeXInputEncodingCode xeTeXDefaultEncodingCode xeTeXLinebreakLocaleCode

/-! ## Whatsit nodes

XeTeX's come after those of pdfTeX, and all of them take up room like a box. -/

/-- A word in an OpenType font. -/
abbrev wordNode : Int32 := xeTeXLinebreakLocaleCode + 1
/-- What `\XeTeXglyph` appends. -/
abbrev glyphNode : Int32 := glyphCode
/-- What `\XeTeXpicfile` and `\XeTeXpdffile` append. -/
abbrev pictureNode : Int32 := picFileCode
abbrev pdfPageNode : Int32 := pdfFileCode
/-- Where the file of a picture is, as a string. -/
field picturePath := left 4
/-- The text of the `\special` that draws a picture, as a string. -/
field pictureSpecial := right 4
/-- The font of a word or a glyph. -/
field wordFont := b0 4
/-- The number of the word in `XeTex.State.words`. -/
field wordNumber := right 4
/-- The number of the glyph. -/
field glyphNumber := b1 4
/-- The character that a glyph stands for, or 0 if the document has chosen it by its number. -/
field glyphChar := right 4
/-- What looks like a character node for the first and for the last glyph of a word, so that these can go into the margin. -/
@[always_inline, inline] def firstGlyph (p : Pointer) : Pointer := p + 4
@[always_inline, inline] def lastGlyph (p : Pointer) : Pointer := p + 5

example : pdfRandomSeedCode + 1 = xeTeXVersionCode ∧ rightMarginKernCode + 1 = xeTeXRevisionCode
    ∧ parTokenNameCode + 1 = picFileCode := by decide

/-- What the first operand of `\Udelcode` and its relatives adds to its family times 0x200000 and the character. TeX's own
delimiter codes are below. -/
abbrev extendedDelCode : Int32 := 0x40000000

/-- The subtype of an accent noad with `\Umathaccent fixed`, whose accent keeps its size. -/
abbrev fixedAccent : Int32 := 1
/-- The subtype of an accent noad with `\Umathaccent bottom`, whose accent goes below. With `fixed` it is one more. -/
abbrev bottomAccent : Int32 := 2

/-! ## Classes of characters

The upper half of a character's `\sfcode` is its `\XeTeXcharclass`. -/

/-- The class of a character that `\XeTeXinterchartoks` passes over, such as a combining mark. -/
abbrev charClassIgnored : Int32 := 0x1000
/-- The class of everything that is not a character. -/
abbrev charClassBoundary : Int32 := charClassIgnored - 1
/-- The type of the elements that `\XeTeXinterchartoks` sets, in the sparse arrays. The number of one is that of the first
class times `charClassIgnored` plus that of the second. -/
abbrev interCharVal : Int32 := 7

/-! ## Encodings of files -/

/-- What `\XeTeXdefaultencoding` sets for new files, and how the lines of a file are read. -/
codes 0 inputAuto inputUtf8 inputUtf16BE inputUtf16LE inputBytes inputNamed

end Tex.Engine
