import Tex.Engine.Lists
import Tex.XeTeX.Items
import Tex.XeTeX.Pictures

/-!
# XeTeX's commands that extend TeX (§1348)
-/

namespace Tex.Engine

open XeTex (Encoding)

/-- Reads the name of an encoding, and returns its number and the name, which is a string if it is one of ICU's. -/
private def scanEncoding : TexM (Int32 × StrNumber) := do
  scanFileName
  let name ← currentFile
  let known := [("auto", inputAuto), ("utf8", inputUtf8), ("utf16", inputUtf16LE), ("utf16be", inputUtf16BE),
    ("utf16le", inputUtf16LE), ("bytes", inputBytes)]
  if let some mode := known.lookup name.toLower then return (mode, 0)
  if (Encoding.ofName? name).isSome then return (inputNamed, ← stringNumber name)
  beginDiagnostic
  printNl s!"Unknown encoding `{name}'; reading as raw bytes"
  endDiagnostic true
  return (inputBytes, 0)

/-- Carries out `\XeTeXinputencoding`, which counts from the next line of the current file on. -/
private def setEncoding : Proc Unit := proc do
  let (mode, name) ← scanEncoding
  if let some encoding ← encodingOf? mode name then
    let k := (← inOpen.get).toNatClampNeg
    (← env).inputFile.modify (·.modify k ({ · with encoding }))
  else
    printErr "Encoding mode `auto' is not valid for \\XeTeXinputencoding"
    help #["You can't use `auto' encoding here, only for \\XeTeXdefaultencoding.",
      "I'll ignore this and leave the current encoding unchanged."]
    error

/-- Reads the number of a glyph. -/
private def scanGlyphNumber : Proc Int32 := proc do
  scanInt
  let glyph ← curVal.get
  if glyph >= 0 && glyph <= 65535 then return glyph
  printErr "Bad glyph number"
  help #["A glyph number must be between 0 and 65535.", "I changed this one to zero."]
  intError glyph
  return 0

/-- §1348. Carries out one of XeTeX's commands that extend TeX. -/
def doXeTeXExtension (chr : Int32) : Proc Unit := proc do
  let mode := abs (← mode.get)
  if chr == xeTeXInputEncodingCode then setEncoding
  else if chr == xeTeXDefaultEncodingCode then
    let (mode, name) ← scanEncoding
    xeTeXDefaultInputMode.set mode
    xeTeXDefaultInputEncoding.set name
  else if chr == xeTeXLinebreakLocaleCode then
    scanFileName
    let name ← curName.get
    xeTeXLinebreakLocale.set (if (← length name) == 0 then 0 else name)
  else if chr == glyphCode then
    if mode == vmode then
      backInput
      newGraf true
    else if mode == mmode then reportIllegalCase
    else
      let f ← curFont.get
      if ← isOpenType f then
        let p ← newGlyph f (← scanGlyphNumber) 0 ((← xeTeXUseGlyphMetrics.get) > 0)
        notePlace (p + 1)
        tailAppend p
      else reportUnsuitableFont extensionCmd chr f "a native platform font"
  else if chr == picFileCode || chr == pdfFileCode then
    if mode == mmode then reportIllegalCase else loadPicture (chr == pdfFileCode)
  else warnIgnored chr

end Tex.Engine
