import Pdf.Measure
import Tex.Engine.FileNames
import Tex.XeTeX.Fonts

/-!
# Values that XeTeX has names for (§424)
-/

namespace Tex.Engine

open Font.OpenType (GlyphId OpenedFont SizedFont)

/-- Reports that a command does not work with font `f`, because that is not of the kind that it is for. -/
def reportUnsuitableFont (cmd chr f : Int32) (kind : String) : Proc Unit := proc do
  printErr "Cannot use "
  printCmdChr cmd chr
  print " with "
  printStr (← fontName.get f)
  print s!"; not {kind}"
  help #[]
  error

/-- Reads the name of a glyph, and returns its number. -/
private def namedGlyph (font : SizedFont) : Proc Int32 := proc do
  scanFileName
  return (font.face.glyphNamed (← currentFile)).toInt32

set_option compiler.ignoreBorrowAnnotation true in
/-- Reads a glyph by its number, by its name after `/`, or by its character after `u`. -/
@[export leantex_scan_glyph] def scanGlyphImpl (f : Int32) : Proc Unit := proc do
  let some { font, .. } ← openedFont? f | scanInt
  if ← scanKeyword "/" then curVal.set (← namedGlyph font)
  else if ← scanKeyword "u" then
    scanCharNum
    curVal.set (font.glyph (← curVal.get).toUInt32).toInt32
  else scanInt

/-- Reads the name of a PDF file, and returns how many pages it has, or 0 if there is no such file. -/
private def pageCount : Proc Int32 := proc do
  scanFileName
  let some bytes ← readBytes (← currentFile) | return 0
  return match Pdf.File.ofBytes bytes with
    | .ok file => Int32.ofNat file.pages.size
    | .error _ => 0

/-- Fetches a value that is about a glyph of the current font. -/
private def glyphItem (m : Int32) (font : SizedFont) : Proc Int32 := proc do
  if m == xeTeXGlyphIndexCode then return ← namedGlyph font
  scanInt
  let n ← curVal.get
  if m == xeTeXMapCharToGlyphCode then return (font.glyph n.toUInt32).toInt32
  if n < 1 || n > 4 then
    printErr "\\\\XeTeXglyphbounds requires an edge index from 1 to 4;"
    printNl "I don't know anything about edge "
    printInt n
    help #[]
    error
    return 0
  scanInt
  let { left, right, height, depth } := font.box (← curVal.get).toUInt32
  return .ofInt (if n == 1 then left else if n == 2 then height else if n == 3 then right else depth)

/-- Reads the numbers that tell which value of an OpenType font a command wants, and fetches it. Scripts, languages and features
have names of four letters, which are numbers here. -/
private def layoutItem (m : Int32) (opened : OpenedFont) : Proc Int32 := proc do
  let next : TexM Int32 := do
    scanInt
    curVal.get
  let entry (list : Array UInt32) (i : Int32) : Int32 := (list.getD i.toUInt32.toNat 0).toInt32
  let first ← next
  if m == xeTeXOTScriptCode then return entry opened.scripts first
  let face ← faceFor opened first.toUInt32
  if m == xeTeXOTCountLanguagesCode then return Int32.ofNat (face.languages first.toUInt32).size
  let second ← next
  if m == xeTeXOTLanguageCode then return entry (face.languages first.toUInt32) second
  let features := face.features first.toUInt32 second.toUInt32
  if m == xeTeXOTCountFeaturesCode then return Int32.ofNat features.size
  return entry features (← next)

/-- §424. Fetches what an operand of `lastItemCmd` stands for if XeTeX has added it. -/
def xeTeXItem (m : Int32) : Proc Int32 := proc do
  if m == xeTeXVersionCode then return 0
  if m == xeTeXPdfPageCountCode then return ← pageCount
  let complain (f : Int32) (kind : String) : Proc Unit := reportUnsuitableFont lastItemCmd m f kind
  if m == xeTeXMapCharToGlyphCode || m == xeTeXGlyphIndexCode || m == xeTeXGlyphBoundsCode then
    let f ← curFont.get
    if let some { font, .. } ← openedFont? f then return ← glyphItem m font
    complain f "a native platform font"
    return 0
  scanFontIdent
  let f ← curVal.get
  let opened? ← openedFont? f
  if m == xeTeXFirstCharCode || m == xeTeXLastCharCode then
    let isFirst := m == xeTeXFirstCharCode
    let some { font, .. } := opened? | return ← if isFirst then fontBc.get f else fontEc.get f
    let (first, last) := font.face.characterRange
    return if isFirst then first.toInt32 else last.toInt32
  if m == xeTeXFindVariationByNameCode then complain f "an AAT font"
  else if m >= xeTeXFeatureCodeCode && m <= xeTeXIsDefaultSelectorCode then complain f "an AAT or Graphite font"
  else if m >= xeTeXOTCountLanguagesCode && m <= xeTeXOTFeatureCode then
    if let some opened := opened? then return ← layoutItem m opened
    complain f "an OpenType Layout font"
  else
    let some opened := opened? | return 0
    return if m == xeTeXCountGlyphsCode then Int32.ofNat opened.font.face.glyphCount
      else if m == xeTeXOTCountScriptsCode then Int32.ofNat opened.scripts.size
      else if m == xeTeXFontTypeCode then 2 else 0
  return -1

/-- What `\fontcharwd` and the like give for a character of an OpenType font, by the code of that command. -/
def openTypeDimen (m f c : Int32) : TexM Scaled := do
  let some { font, .. } ← openedFont? f | return 0
  let char := c.toUInt32
  if m == fontCharWdCode then return .ofInt (font.advance (font.glyph char))
  if m == fontCharIcCode then return .ofInt (font.charItalicCorrection char)
  let sizes ← (Array.range 8).mapM fun i => return (← fontParam (Int32.ofNat i + 1) f).toInt
  let (height, depth) := font.charSize char sizes
  return .ofInt (if m == fontCharHtCode then height else depth)

end Tex.Engine
