import Tex.Engine.Primitive
import Tex.PdfTeX.Codes

/-!
# pdfTeX's primitives

They exist only in extended mode, like e-TeX's.
-/

namespace Tex.Engine

/-- The commands that set parameters, in the order of the parameters. -/
private def toksCommands : List String := ["pdfpageattr", "pdfpageresources", "pdfpagesattr", "pdfpkmode"]
private def intCommands : List String := [
  "ignoreprimitiveerror", "partokencontext", "pdfadjustinterwordglue", "pdfadjustspacing", "pdfappendkern",
  "pdfcompresslevel", "pdfdecimaldigits", "pdfdraftmode", "pdfforcepagebox", "pdfgamma", "pdfgentounicode",
  "pdfimageapplygamma", "pdfimagegamma", "pdfimagehicolor", "pdfimageresolution", "pdfinclusioncopyfonts",
  "pdfinclusionerrorlevel", "pdfinfoomitdate", "pdfmajorversion", "pdfminorversion", "pdfmovechars",
  "pdfobjcompresslevel", "pdfomitcharset", "pdfomitinfodict", "pdfomitprocset", "pdfoptionalwaysusepdfpagebox",
  "pdfoptionpdfinclusionerrorlevel", "pdfoutput", "pdfpagebox", "pdfpkresolution", "pdfprependkern", "pdfprotrudechars",
  "pdfptexuseunderscore", "pdfsuppressptexinfo", "pdfsuppresswarningdupdest", "pdfsuppresswarningdupmap",
  "pdfsuppresswarningpagegroup", "pdftracingfonts", "pdfuniqueresname", "showstream", "synctex", "tracingstacklevels"]
private def dimenCommands : List String := [
  "pdfdestmargin", "pdfeachlinedepth", "pdfeachlineheight", "pdffirstlineheight", "pdfhorigin", "pdfignoreddimen",
  "pdflastlinedepth", "pdflinkmargin", "pdfpageheight", "pdfpagewidth", "pdfpxdimen", "pdfthreadmargin", "pdfvorigin"]

/-- Each of these commands has the name of its parameter. -/
example : toksCommands = pdfTeXToksBase.names ∧ intCommands = pdfTeXIntBase.names
    ∧ dimenCommands = pdfTeXDimenBase.names := ⟨rfl, rfl, rfl⟩

/-- All primitives that pdfTeX adds to e-TeX's. -/
def pdfTeXPrimitives : Array Primitive :=
  assignments assignToksCmd pdfTeXToksBase toksCommands ++
  assignments assignIntCmd pdfTeXIntBase intCommands ++
  #[⟨"pdfoptionpdfminorversion", assignIntCmd, pdfMinorVersion.loc⟩] ++
  assignments assignDimenCmd pdfTeXDimenBase dimenCommands ++
  assignments lastItemCmd pdfTeXVersionCode
    ["pdftexversion", "pdflastobj", "pdflastxform", "pdflastximage", "pdflastximagepages", "pdflastximagecolordepth",
      "pdflastannot", "pdflastlink", "pdflastxpos", "pdflastypos", "pdfretval", "pdfelapsedtime", "pdfshellescape",
      "pdfrandomseed"] ++
  assignments convertCmd pdfTeXRevisionCode
    ["pdftexrevision", "pdftexbanner", "expanded", "pdfstrcmp", "pdfescapestring", "pdfescapename", "pdfescapehex",
      "pdfunescapehex", "pdfcreationdate", "pdffilemoddate", "pdffilesize", "pdffiledump", "pdfmdfivesum", "pdfmatch",
      "pdflastmatch", "pdffontname", "pdffontobjnum", "pdffontsize", "pdfpageref", "pdfxformname", "pdfximagebbox",
      "pdfinsertht", "pdfuniformdeviate", "pdfnormaldeviate", "pdfcolorstackinit", "leftmarginkern",
      "rightmarginkern"] ++
  assignments ifTestCmd ifInCsNameCode ["ifincsname", "ifpdfprimitive", "ifpdfabsnum", "ifpdfabsdim"] ++
  assignments assignFontIntCmd lpCode
    ["lpcode", "rpcode", "efcode", "knbscode", "stbscode", "shbscode", "knbccode", "knaccode", "tagcode",
      "pdfnoligatures"] ++
  assignments extensionCmd pdfLiteralNode
    ["pdfliteral", "pdfcolorstack", "pdfsetmatrix", "pdfsave", "pdfrestore", "pdfrefobj", "pdfrefxform", "pdfrefximage",
      "pdfannot", "pdfstartlink", "pdfendlink", "pdfdest", "pdfthread", "pdfstartthread", "pdfendthread", "pdfsavepos",
      "pdffakespace", "pdfrunninglinkoff", "pdfrunninglinkon", "pdfinterwordspaceon", "pdfinterwordspaceoff",
      "pdfobj", "pdfxform", "pdfximage", "pdfoutline", "pdfinfo", "pdfcatalog", "pdfnames", "pdftrailer",
      "pdftrailerid", "pdffontattr", "pdffontexpand", "pdfincludechars", "pdfmapfile", "pdfmapline",
      "pdfglyphtounicode", "pdfnobuiltintounicode", "pdfresettimer", "pdfsetrandomseed", "pdfspacefont",
      "partokenname"] ++
  #[⟨"pdfprimitive", noExpandCmd, 1⟩, ⟨"quitvmode", startParCmd, 2⟩, ⟨"letterspacefont", defFontCmd, 1⟩,
    ⟨"pdfcopyfont", defFontCmd, 2⟩]

end Tex.Engine
