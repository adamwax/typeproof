import Tex.Engine.Primitive
import Tex.XeTeX.Codes

/-!
# XeTeX's primitives

They exist only in XeTeX, in extended mode. `\meaning` shows the first name of two for the same thing.
-/

namespace Tex.Engine

/-- All primitives that XeTeX adds to e-TeX's. -/
def xeTeXPrimitives : Array Primitive :=
  #[⟨"XeTeXlinebreakskip", assignGlueCmd, xeTeXLinebreakSkip.loc⟩,
    ⟨"XeTeXinterchartoks", assignToksCmd, xeTeXInterCharToks.loc⟩] ++
  assignments assignIntCmd xeTeXIntBase
    ["XeTeXlinebreakpenalty", "suppressfontnotfounderror", "XeTeXdashbreakstate", "XeTeXupwardsmode",
      "XeTeXuseglyphmetrics", "XeTeXinterchartokenstate", "XeTeXinputnormalization", "XeTeXtracingfonts",
      "XeTeXinterwordspaceshaping", "XeTeXgenerateactualtext", "XeTeXhyphenatablelength"] ++
  #[⟨"ignoreprimitiveerror", assignIntCmd, ignorePrimitiveError.loc⟩,
    ⟨"partokencontext", assignIntCmd, parTokenContext.loc⟩, ⟨"showstream", assignIntCmd, showStream.loc⟩,
    ⟨"synctex", assignIntCmd, synctex.loc⟩, ⟨"tracingstacklevels", assignIntCmd, tracingStackLevels.loc⟩,
    ⟨"XeTeXprotrudechars", assignIntCmd, pdfProtrudeChars.loc⟩,
    ⟨"pdfpagewidth", assignDimenCmd, pdfPageWidth.loc⟩, ⟨"pdfpageheight", assignDimenCmd, pdfPageHeight.loc⟩,
    ⟨"lpcode", assignFontIntCmd, lpCode⟩, ⟨"rpcode", assignFontIntCmd, rpCode⟩,
    ⟨"XeTeXcharclass", xeTeXDefCodeCmd, sfCodeBase⟩,
    ⟨"Umathcodenum", xeTeXDefCodeCmd, mathCodeBase⟩, ⟨"XeTeXmathcodenum", xeTeXDefCodeCmd, mathCodeBase⟩,
    ⟨"Umathcode", xeTeXDefCodeCmd, mathCodeBase + 1⟩, ⟨"XeTeXmathcode", xeTeXDefCodeCmd, mathCodeBase + 1⟩,
    ⟨"Udelcodenum", xeTeXDefCodeCmd, delCodeBase⟩, ⟨"XeTeXdelcodenum", xeTeXDefCodeCmd, delCodeBase⟩,
    ⟨"Udelcode", xeTeXDefCodeCmd, delCodeBase + 1⟩, ⟨"XeTeXdelcode", xeTeXDefCodeCmd, delCodeBase + 1⟩,
    ⟨"Umathcharnumdef", shorthandDefCmd, xeTeXMathCharNumDefCode⟩,
    ⟨"XeTeXmathcharnumdef", shorthandDefCmd, xeTeXMathCharNumDefCode⟩,
    ⟨"Umathchardef", shorthandDefCmd, xeTeXMathCharDefCode⟩, ⟨"XeTeXmathchardef", shorthandDefCmd, xeTeXMathCharDefCode⟩,
    ⟨"Umathcharnum", mathCharNumCmd, 1⟩, ⟨"XeTeXmathcharnum", mathCharNumCmd, 1⟩,
    ⟨"Umathchar", mathCharNumCmd, 2⟩, ⟨"XeTeXmathchar", mathCharNumCmd, 2⟩,
    ⟨"Umathaccent", mathAccentCmd, 1⟩, ⟨"XeTeXmathaccent", mathAccentCmd, 1⟩,
    ⟨"Udelimiter", delimNumCmd, 1⟩, ⟨"XeTeXdelimiter", delimNumCmd, 1⟩,
    ⟨"Uradical", radicalCmd, 1⟩, ⟨"XeTeXradical", radicalCmd, 1⟩,
    ⟨"pdflastxpos", lastItemCmd, pdfLastXposCode⟩, ⟨"pdflastypos", lastItemCmd, pdfLastYposCode⟩,
    ⟨"elapsedtime", lastItemCmd, pdfElapsedTimeCode⟩, ⟨"shellescape", lastItemCmd, pdfShellEscapeCode⟩,
    ⟨"randomseed", lastItemCmd, pdfRandomSeedCode⟩] ++
  assignments lastItemCmd xeTeXVersionCode
    ["XeTeXversion", "XeTeXcountglyphs", "XeTeXcountvariations", "XeTeXvariation", "XeTeXfindvariationbyname",
      "XeTeXvariationmin", "XeTeXvariationmax", "XeTeXvariationdefault", "XeTeXcountfeatures", "XeTeXfeaturecode",
      "XeTeXfindfeaturebyname", "XeTeXisexclusivefeature", "XeTeXcountselectors", "XeTeXselectorcode",
      "XeTeXfindselectorbyname", "XeTeXisdefaultselector", "XeTeXOTcountscripts", "XeTeXOTcountlanguages",
      "XeTeXOTcountfeatures", "XeTeXOTscripttag", "XeTeXOTlanguagetag", "XeTeXOTfeaturetag", "XeTeXcharglyph",
      "XeTeXglyphindex", "XeTeXfonttype", "XeTeXfirstfontchar", "XeTeXlastfontchar", "XeTeXpdfpagecount",
      "XeTeXglyphbounds"] ++
  assignments convertCmd xeTeXRevisionCode
    ["XeTeXrevision", "XeTeXvariationname", "XeTeXfeaturename", "XeTeXselectorname", "XeTeXglyphname", "Uchar",
      "Ucharcat"] ++
  #[⟨"expanded", convertCmd, expandedCode⟩, ⟨"strcmp", convertCmd, pdfStrCmpCode⟩,
    ⟨"creationdate", convertCmd, pdfCreationDateCode⟩, ⟨"filemoddate", convertCmd, pdfFileModDateCode⟩,
    ⟨"filesize", convertCmd, pdfFileSizeCode⟩, ⟨"filedump", convertCmd, pdfFileDumpCode⟩,
    ⟨"mdfivesum", convertCmd, pdfMdFiveSumCode⟩, ⟨"uniformdeviate", convertCmd, pdfUniformDeviateCode⟩,
    ⟨"normaldeviate", convertCmd, pdfNormalDeviateCode⟩, ⟨"leftmarginkern", convertCmd, leftMarginKernCode⟩,
    ⟨"rightmarginkern", convertCmd, rightMarginKernCode⟩,
    ⟨"ifincsname", ifTestCmd, ifInCsNameCode⟩, ⟨"ifprimitive", ifTestCmd, ifPdfPrimitiveCode⟩,
    ⟨"primitive", noExpandCmd, 1⟩] ++
  assignments extensionCmd picFileCode
    ["XeTeXpicfile", "XeTeXpdffile", "XeTeXglyph", "XeTeXinputencoding", "XeTeXdefaultencoding",
      "XeTeXlinebreaklocale"] ++
  #[⟨"pdfsavepos", extensionCmd, pdfSavePosNode⟩, ⟨"resettimer", extensionCmd, pdfResetTimerCode⟩,
    ⟨"setrandomseed", extensionCmd, pdfSetRandomSeedCode⟩, ⟨"partokenname", extensionCmd, parTokenNameCode⟩]

end Tex.Engine
