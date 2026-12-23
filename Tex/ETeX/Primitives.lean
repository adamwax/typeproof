import Tex.Engine.Primitive
import Tex.ETeX.Codes

/-!
# e-TeX's primitives

They exist only in extended mode.
-/

namespace Tex.Engine

/-- All primitives that e-TeX adds. -/
def eTeXPrimitives : Array Primitive :=
  #[⟨"everyeof", assignToksCmd, everyEof.loc⟩] ++
  assignments assignIntCmd eTeXIntBase
    ["tracingassigns", "tracinggroups", "tracingifs", "tracingscantokens", "tracingnesting", "predisplaydirection",
      "lastlinefit", "savingvdiscards", "savinghyphcodes", "TeXXeTstate"] ++
  assignments setShapeCmd eTeXPenaltiesBase
    ["interlinepenalties", "clubpenalties", "widowpenalties", "displaywidowpenalties"] ++
  #[⟨"lastnodetype", lastItemCmd, lastNodeTypeCode⟩, ⟨"eTeXversion", lastItemCmd, eTeXVersionCode⟩,
    ⟨"eTeXrevision", convertCmd, eTeXRevisionCode⟩,
    ⟨"currentgrouplevel", lastItemCmd, currentGroupLevelCode⟩, ⟨"currentgrouptype", lastItemCmd, currentGroupTypeCode⟩,
    ⟨"currentiflevel", lastItemCmd, currentIfLevelCode⟩, ⟨"currentiftype", lastItemCmd, currentIfTypeCode⟩,
    ⟨"currentifbranch", lastItemCmd, currentIfBranchCode⟩,
    ⟨"fontcharwd", lastItemCmd, fontCharWdCode⟩, ⟨"fontcharht", lastItemCmd, fontCharHtCode⟩,
    ⟨"fontchardp", lastItemCmd, fontCharDpCode⟩, ⟨"fontcharic", lastItemCmd, fontCharIcCode⟩,
    ⟨"parshapelength", lastItemCmd, parShapeLengthCode⟩, ⟨"parshapeindent", lastItemCmd, parShapeIndentCode⟩,
    ⟨"parshapedimen", lastItemCmd, parShapeDimenCode⟩,
    ⟨"numexpr", lastItemCmd, eTeXExpr + intVal⟩, ⟨"dimexpr", lastItemCmd, eTeXExpr + dimenVal⟩,
    ⟨"glueexpr", lastItemCmd, eTeXExpr + glueVal⟩, ⟨"muexpr", lastItemCmd, eTeXExpr + muVal⟩,
    ⟨"gluestretchorder", lastItemCmd, glueStretchOrderCode⟩, ⟨"glueshrinkorder", lastItemCmd, glueShrinkOrderCode⟩,
    ⟨"gluestretch", lastItemCmd, glueStretchCode⟩, ⟨"glueshrink", lastItemCmd, glueShrinkCode⟩,
    ⟨"mutoglue", lastItemCmd, muToGlueCode⟩, ⟨"gluetomu", lastItemCmd, glueToMuCode⟩,
    ⟨"showgroups", xrayCmd, showGroups⟩, ⟨"showtokens", xrayCmd, showTokens⟩, ⟨"showifs", xrayCmd, showIfs⟩,
    ⟨"unexpanded", theCmd, 1⟩, ⟨"detokenize", theCmd, showTokens⟩,
    ⟨"interactionmode", setPageIntCmd, 2⟩, ⟨"middle", leftRightCmd, middleNoad⟩,
    ⟨"beginL", valignCmd, beginLCode⟩, ⟨"endL", valignCmd, endLCode⟩,
    ⟨"beginR", valignCmd, beginRCode⟩, ⟨"endR", valignCmd, endRCode⟩,
    ⟨"scantokens", inputCmd, 2⟩, ⟨"readline", readToCsCmd, 1⟩,
    ⟨"unless", expandAfterCmd, 1⟩, ⟨"ifdefined", ifTestCmd, ifDefCode⟩, ⟨"ifcsname", ifTestCmd, ifCsCode⟩,
    ⟨"iffontchar", ifTestCmd, ifFontCharCode⟩,
    ⟨"protected", prefixCmd, 8⟩,
    ⟨"marks", markCmd, marksCode⟩, ⟨"topmarks", topBotMarkCmd, topMarkCode + marksCode⟩,
    ⟨"firstmarks", topBotMarkCmd, firstMarkCode + marksCode⟩, ⟨"botmarks", topBotMarkCmd, botMarkCode + marksCode⟩,
    ⟨"splitfirstmarks", topBotMarkCmd, splitFirstMarkCode + marksCode⟩,
    ⟨"splitbotmarks", topBotMarkCmd, splitBotMarkCode + marksCode⟩,
    ⟨"pagediscards", unVboxCmd, lastBoxCode⟩, ⟨"splitdiscards", unVboxCmd, vsplitCode⟩]

end Tex.Engine
