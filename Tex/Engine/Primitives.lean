import Tex.Engine.Errors
import Tex.ETeX.Primitives
import Tex.PdfTeX.Primitives
import Tex.XeTeX.Primitives
import Std.Data.HashMap

/-!
# TeX's primitive control sequences

`tex.web` gives each primitive twice: a call that puts it in the hash table, and a case of `print_cmd_chr` that
turns it back into its name. Here one table serves both.
-/

namespace Tex.Engine

/-- TeX's own primitives, in the order of `tex.web`. -/
def primitives : Array Primitive :=
  assignments assignGlueCmd glueBase
    ["lineskip", "baselineskip", "parskip", "abovedisplayskip", "belowdisplayskip", "abovedisplayshortskip",
      "belowdisplayshortskip", "leftskip", "rightskip", "topskip", "splittopskip", "tabskip", "spaceskip",
      "xspaceskip", "parfillskip"] ++
  assignments assignMuGlueCmd thinMuSkip.loc ["thinmuskip", "medmuskip", "thickmuskip"] ++
  assignments assignToksCmd outputRoutine.loc
    ["output", "everypar", "everymath", "everydisplay", "everyhbox", "everyvbox", "everyjob", "everycr", "errhelp"] ++
  assignments assignIntCmd intBase
    ["pretolerance", "tolerance", "linepenalty", "hyphenpenalty", "exhyphenpenalty", "clubpenalty", "widowpenalty",
      "displaywidowpenalty", "brokenpenalty", "binoppenalty", "relpenalty", "predisplaypenalty",
      "postdisplaypenalty", "interlinepenalty", "doublehyphendemerits", "finalhyphendemerits", "adjdemerits", "mag",
      "delimiterfactor", "looseness", "time", "day", "month", "year", "showboxbreadth", "showboxdepth", "hbadness",
      "vbadness", "pausing", "tracingonline", "tracingmacros", "tracingstats", "tracingparagraphs", "tracingpages",
      "tracingoutput", "tracinglostchars", "tracingcommands", "tracingrestores", "uchyph", "outputpenalty",
      "maxdeadcycles", "hangafter", "floatingpenalty", "globaldefs", "fam", "escapechar", "defaulthyphenchar",
      "defaultskewchar", "endlinechar", "newlinechar", "language", "lefthyphenmin", "righthyphenmin",
      "holdinginserts", "errorcontextlines"] ++
  assignments assignDimenCmd dimenBase
    ["parindent", "mathsurround", "lineskiplimit", "hsize", "vsize", "maxdepth", "splitmaxdepth", "boxmaxdepth",
      "hfuzz", "vfuzz", "delimitershortfall", "nulldelimiterspace", "scriptspace", "predisplaysize", "displaywidth",
      "displayindent", "overfullrule", "hangindent", "hoffset", "voffset", "emergencystretch"] ++
  #[⟨" ", exSpaceCmd, 0⟩, ⟨"/", italCorrCmd, 0⟩, ⟨"accent", accentCmd, 0⟩, ⟨"advance", advanceCmd, 0⟩,
    ⟨"afterassignment", afterAssignmentCmd, 0⟩, ⟨"aftergroup", afterGroupCmd, 0⟩,
    ⟨"begingroup", beginGroupCmd, 0⟩, ⟨"char", charNumCmd, 0⟩, ⟨"csname", csNameCmd, 0⟩,
    ⟨"delimiter", delimNumCmd, 0⟩, ⟨"divide", divideCmd, 0⟩, ⟨"endcsname", endCsNameCmd, 0⟩,
    ⟨"endgroup", endGroupCmd, 0⟩, ⟨"expandafter", expandAfterCmd, 0⟩, ⟨"font", defFontCmd, 0⟩,
    ⟨"fontdimen", assignFontDimenCmd, 0⟩, ⟨"halign", halignCmd, 0⟩, ⟨"hrule", hruleCmd, 0⟩,
    ⟨"ignorespaces", ignoreSpacesCmd, 0⟩, ⟨"insert", insertCmd, 0⟩, ⟨"mark", markCmd, 0⟩,
    ⟨"mathaccent", mathAccentCmd, 0⟩, ⟨"mathchar", mathCharNumCmd, 0⟩, ⟨"mathchoice", mathChoiceCmd, 0⟩,
    ⟨"multiply", multiplyCmd, 0⟩, ⟨"noalign", noAlignCmd, 0⟩, ⟨"noboundary", noBoundaryCmd, 0⟩,
    ⟨"noexpand", noExpandCmd, 0⟩, ⟨"nonscript", nonScriptCmd, 0⟩, ⟨"omit", omitCmd, 0⟩,
    ⟨"parshape", setShapeCmd, parShapePtr.loc⟩, ⟨"penalty", breakPenaltyCmd, 0⟩, ⟨"prevgraf", setPrevGrafCmd, 0⟩,
    ⟨"radical", radicalCmd, 0⟩, ⟨"read", readToCsCmd, 0⟩, ⟨"relax", relaxCmd, tooBigChar⟩, ⟨"setbox", setBoxCmd, 0⟩,
    ⟨"the", theCmd, 0⟩, ⟨"toks", toksRegisterCmd, memBot⟩, ⟨"vadjust", vadjustCmd, 0⟩, ⟨"valign", valignCmd, 0⟩,
    ⟨"vcenter", vcenterCmd, 0⟩, ⟨"vrule", vruleCmd, 0⟩,
    ⟨"par", parEndCmd, tooBigChar⟩, ⟨"input", inputCmd, 0⟩, ⟨"endinput", inputCmd, 1⟩,
    ⟨"topmark", topBotMarkCmd, topMarkCode⟩, ⟨"firstmark", topBotMarkCmd, firstMarkCode⟩,
    ⟨"botmark", topBotMarkCmd, botMarkCode⟩, ⟨"splitfirstmark", topBotMarkCmd, splitFirstMarkCode⟩,
    ⟨"splitbotmark", topBotMarkCmd, splitBotMarkCode⟩,
    ⟨"count", registerCmd, memBot + intVal⟩, ⟨"dimen", registerCmd, memBot + dimenVal⟩,
    ⟨"skip", registerCmd, memBot + glueVal⟩, ⟨"muskip", registerCmd, memBot + muVal⟩,
    ⟨"spacefactor", setAuxCmd, hmode⟩, ⟨"prevdepth", setAuxCmd, vmode⟩, ⟨"deadcycles", setPageIntCmd, 0⟩,
    ⟨"insertpenalties", setPageIntCmd, 1⟩, ⟨"wd", setBoxDimenCmd, widthOffset⟩, ⟨"ht", setBoxDimenCmd, heightOffset⟩,
    ⟨"dp", setBoxDimenCmd, depthOffset⟩, ⟨"lastpenalty", lastItemCmd, intVal⟩, ⟨"lastkern", lastItemCmd, dimenVal⟩,
    ⟨"lastskip", lastItemCmd, glueVal⟩, ⟨"inputlineno", lastItemCmd, inputLineNoCode⟩,
    ⟨"badness", lastItemCmd, badnessCode⟩,
    ⟨"number", convertCmd, numberCode⟩, ⟨"romannumeral", convertCmd, romanNumeralCode⟩,
    ⟨"string", convertCmd, stringCode⟩, ⟨"meaning", convertCmd, meaningCode⟩, ⟨"fontname", convertCmd, fontNameCode⟩,
    ⟨"jobname", convertCmd, jobNameCode⟩,
    ⟨"if", ifTestCmd, ifCharCode⟩, ⟨"ifcat", ifTestCmd, ifCatCode⟩, ⟨"ifnum", ifTestCmd, ifIntCode⟩,
    ⟨"ifdim", ifTestCmd, ifDimCode⟩, ⟨"ifodd", ifTestCmd, ifOddCode⟩, ⟨"ifvmode", ifTestCmd, ifVmodeCode⟩,
    ⟨"ifhmode", ifTestCmd, ifHmodeCode⟩, ⟨"ifmmode", ifTestCmd, ifMmodeCode⟩, ⟨"ifinner", ifTestCmd, ifInnerCode⟩,
    ⟨"ifvoid", ifTestCmd, ifVoidCode⟩, ⟨"ifhbox", ifTestCmd, ifHboxCode⟩, ⟨"ifvbox", ifTestCmd, ifVboxCode⟩,
    ⟨"ifx", ifTestCmd, ifxCode⟩, ⟨"ifeof", ifTestCmd, ifEofCode⟩, ⟨"iftrue", ifTestCmd, ifTrueCode⟩,
    ⟨"iffalse", ifTestCmd, ifFalseCode⟩, ⟨"ifcase", ifTestCmd, ifCaseCode⟩,
    ⟨"fi", fiOrElseCmd, fiCode⟩, ⟨"or", fiOrElseCmd, orCode⟩, ⟨"else", fiOrElseCmd, elseCode⟩,
    ⟨"nullfont", setFontCmd, nullFont⟩,
    ⟨"span", tabMarkCmd, spanCode⟩, ⟨"cr", carRetCmd, crCode⟩, ⟨"crcr", carRetCmd, crCrCode⟩] ++
  assignments setPageDimenCmd 0
    ["pagegoal", "pagetotal", "pagestretch", "pagefilstretch", "pagefillstretch", "pagefilllstretch", "pageshrink",
      "pagedepth"] ++
  #[⟨"end", stopCmd, 0⟩, ⟨"dump", stopCmd, 1⟩,
    ⟨"hskip", hskipCmd, skipCode⟩, ⟨"hfil", hskipCmd, filCode⟩, ⟨"hfill", hskipCmd, fillCode⟩,
    ⟨"hss", hskipCmd, ssCode⟩, ⟨"hfilneg", hskipCmd, filNegCode⟩,
    ⟨"vskip", vskipCmd, skipCode⟩, ⟨"vfil", vskipCmd, filCode⟩, ⟨"vfill", vskipCmd, fillCode⟩,
    ⟨"vss", vskipCmd, ssCode⟩, ⟨"vfilneg", vskipCmd, filNegCode⟩,
    ⟨"mskip", mskipCmd, mskipCode⟩, ⟨"kern", kernCmd, explicit⟩, ⟨"mkern", mkernCmd, muGlue⟩,
    ⟨"moveleft", hmoveCmd, 1⟩, ⟨"moveright", hmoveCmd, 0⟩, ⟨"raise", vmoveCmd, 1⟩, ⟨"lower", vmoveCmd, 0⟩,
    ⟨"box", makeBoxCmd, boxCode⟩, ⟨"copy", makeBoxCmd, copyCode⟩, ⟨"lastbox", makeBoxCmd, lastBoxCode⟩,
    ⟨"vsplit", makeBoxCmd, vsplitCode⟩, ⟨"vtop", makeBoxCmd, vtopCode⟩, ⟨"vbox", makeBoxCmd, vtopCode + vmode⟩,
    ⟨"hbox", makeBoxCmd, vtopCode + hmode⟩,
    ⟨"shipout", leaderShipCmd, aLeaders - 1⟩, ⟨"leaders", leaderShipCmd, aLeaders⟩,
    ⟨"cleaders", leaderShipCmd, cLeaders⟩, ⟨"xleaders", leaderShipCmd, xLeaders⟩,
    ⟨"indent", startParCmd, 1⟩, ⟨"noindent", startParCmd, 0⟩,
    ⟨"unpenalty", removeItemCmd, penaltyNode⟩, ⟨"unkern", removeItemCmd, kernNode⟩,
    ⟨"unskip", removeItemCmd, glueNode⟩, ⟨"unhbox", unHboxCmd, boxCode⟩, ⟨"unhcopy", unHboxCmd, copyCode⟩,
    ⟨"unvbox", unVboxCmd, boxCode⟩, ⟨"unvcopy", unVboxCmd, copyCode⟩,
    ⟨"-", discretionaryCmd, 1⟩, ⟨"discretionary", discretionaryCmd, 0⟩, ⟨"eqno", eqNoCmd, 0⟩, ⟨"leqno", eqNoCmd, 1⟩,
    ⟨"mathord", mathCompCmd, ordNoad⟩, ⟨"mathop", mathCompCmd, opNoad⟩, ⟨"mathbin", mathCompCmd, binNoad⟩,
    ⟨"mathrel", mathCompCmd, relNoad⟩, ⟨"mathopen", mathCompCmd, openNoad⟩, ⟨"mathclose", mathCompCmd, closeNoad⟩,
    ⟨"mathpunct", mathCompCmd, punctNoad⟩, ⟨"mathinner", mathCompCmd, innerNoad⟩,
    ⟨"underline", mathCompCmd, underNoad⟩, ⟨"overline", mathCompCmd, overNoad⟩,
    ⟨"displaylimits", limitSwitchCmd, normal⟩, ⟨"limits", limitSwitchCmd, limits⟩,
    ⟨"nolimits", limitSwitchCmd, noLimits⟩,
    ⟨"displaystyle", mathStyleCmd, displayStyle⟩, ⟨"textstyle", mathStyleCmd, textStyle⟩,
    ⟨"scriptstyle", mathStyleCmd, scriptStyle⟩, ⟨"scriptscriptstyle", mathStyleCmd, scriptScriptStyle⟩,
    ⟨"above", aboveCmd, aboveCode⟩, ⟨"over", aboveCmd, overCode⟩, ⟨"atop", aboveCmd, atopCode⟩,
    ⟨"abovewithdelims", aboveCmd, delimitedCode + aboveCode⟩, ⟨"overwithdelims", aboveCmd, delimitedCode + overCode⟩,
    ⟨"atopwithdelims", aboveCmd, delimitedCode + atopCode⟩,
    ⟨"left", leftRightCmd, leftNoad⟩, ⟨"right", leftRightCmd, rightNoad⟩,
    ⟨"long", prefixCmd, 1⟩, ⟨"outer", prefixCmd, 2⟩, ⟨"global", prefixCmd, 4⟩,
    ⟨"def", defCmd, 0⟩, ⟨"gdef", defCmd, 1⟩, ⟨"edef", defCmd, 2⟩, ⟨"xdef", defCmd, 3⟩,
    ⟨"let", letCmd, normal⟩, ⟨"futurelet", letCmd, normal + 1⟩,
    ⟨"chardef", shorthandDefCmd, charDefCode⟩, ⟨"mathchardef", shorthandDefCmd, mathCharDefCode⟩,
    ⟨"countdef", shorthandDefCmd, countDefCode⟩, ⟨"dimendef", shorthandDefCmd, dimenDefCode⟩,
    ⟨"skipdef", shorthandDefCmd, skipDefCode⟩, ⟨"muskipdef", shorthandDefCmd, muSkipDefCode⟩,
    ⟨"toksdef", shorthandDefCmd, toksDefCode⟩,
    ⟨"catcode", defCodeCmd, catCodeBase⟩, ⟨"mathcode", defCodeCmd, mathCodeBase⟩, ⟨"lccode", defCodeCmd, lcCodeBase⟩,
    ⟨"uccode", defCodeCmd, ucCodeBase⟩, ⟨"sfcode", defCodeCmd, sfCodeBase⟩, ⟨"delcode", defCodeCmd, delCodeBase⟩,
    ⟨"textfont", defFamilyCmd, mathFontBase + textSize⟩, ⟨"scriptfont", defFamilyCmd, mathFontBase + scriptSize⟩,
    ⟨"scriptscriptfont", defFamilyCmd, mathFontBase + scriptScriptSize⟩,
    ⟨"hyphenation", hyphDataCmd, 0⟩, ⟨"patterns", hyphDataCmd, 1⟩,
    ⟨"hyphenchar", assignFontIntCmd, 0⟩, ⟨"skewchar", assignFontIntCmd, 1⟩,
    ⟨"batchmode", setInteractionCmd, batchMode⟩, ⟨"nonstopmode", setInteractionCmd, nonstopMode⟩,
    ⟨"scrollmode", setInteractionCmd, scrollMode⟩, ⟨"errorstopmode", setInteractionCmd, errorStopMode⟩,
    ⟨"openin", inStreamCmd, 1⟩, ⟨"closein", inStreamCmd, 0⟩, ⟨"message", messageCmd, 0⟩, ⟨"errmessage", messageCmd, 1⟩,
    ⟨"lowercase", caseShiftCmd, lcCodeBase⟩, ⟨"uppercase", caseShiftCmd, ucCodeBase⟩,
    ⟨"show", xrayCmd, showCode⟩, ⟨"showbox", xrayCmd, showBoxCode⟩, ⟨"showthe", xrayCmd, showTheCode⟩,
    ⟨"showlists", xrayCmd, showListsCode⟩,
    ⟨"openout", extensionCmd, openNode⟩, ⟨"write", extensionCmd, writeNode⟩, ⟨"closeout", extensionCmd, closeNode⟩,
    ⟨"special", extensionCmd, specialNode⟩, ⟨"immediate", extensionCmd, immediateCode⟩,
    ⟨"setlanguage", extensionCmd, setLanguageCode⟩]

/-- What this engine adds to e-TeX's primitives. -/
def ownPrimitives : TexM (Array Primitive) := return if ← isXeTeX.get then xeTeXPrimitives else pdfTeXPrimitives

private def byName (own : Array Primitive) : Std.HashMap String Primitive :=
  .ofList ((primitives ++ eTeXPrimitives ++ own).map fun primitive => (primitive.name, primitive)).toList
private def allOfPdfTeX : Std.HashMap String Primitive := byName pdfTeXPrimitives
private def allOfXeTeX : Std.HashMap String Primitive := byName xeTeXPrimitives

/-- Every primitive, by its name. -/
def allPrimitives : TexM (Std.HashMap String Primitive) := return if ← isXeTeX.get then allOfXeTeX else allOfPdfTeX

/-- The name of the primitive with a given meaning. -/
def primitiveName? (cmd chr : Int32) : TexM (Option String) := do
  return [primitives, eTeXPrimitives, ← ownPrimitives].findSome? fun table =>
    (table.find? fun primitive => primitive.cmd == cmd && primitive.chr == chr).map (·.name)

/-- The name of the primitive that takes what follows it as a primitive. -/
def primitiveOfPrimitive : TexM String := return if ← isXeTeX.get then "primitive" else "pdfprimitive"

/-- §298. Prints the meaning of a command and its operand. -/
def printCmdChr (cmd chr : Int32) : Proc Unit := proc do
  if cmd == setFontCmd then
    print "select font "
    printFontName chr
    if (← fontSize.get chr) != (← fontDsize.get chr) then
      print " at "
      printScaled (← fontSize.get chr)
      print "pt"
  else if let some name ← primitiveName? cmd chr then printEsc name
  else if cmd == leftBraceCmd then character "begin-group character "
  else if cmd == rightBraceCmd then character "end-group character "
  else if cmd == mathShiftCmd then character "math shift character "
  else if cmd == macParamCmd then character "macro parameter character "
  else if cmd == supMarkCmd then character "superscript character "
  else if cmd == subMarkCmd then character "subscript character "
  else if cmd == endvCmd then print "end of alignment template"
  else if cmd == spacerCmd then character "blank space "
  else if cmd == letterCmd then character "the letter "
  else if cmd == otherCharCmd then character "the character "
  else if cmd == tabMarkCmd then character "alignment tab character "
  else if cmd == carRetCmd then printEsc "crcr"
  else if cmd == relaxCmd then printEsc "relax"
  else if cmd == assignGlueCmd || cmd == assignMuGlueCmd then
    if chr < muSkipBase then register "skip" skipBase else register "muskip" muSkipBase
  else if cmd == assignToksCmd then register "toks" toksBase
  else if cmd == assignIntCmd then register "count" countBase
  else if cmd == assignDimenCmd then register "dimen" scaledBase
  else if cmd == charGivenCmd then
    printEsc "char"
    printHex chr
  else if cmd == mathGivenCmd then
    printEsc "mathchar"
    printHex chr
  else if cmd == xeTeXMathGivenCmd then
    printEsc "Umathchar"
    printHex (mathClass chr)
    printHex (mathFamily chr)
    printHex (mathChr chr)
  else if cmd == undefinedCsCmd then print "undefined"
  else if cmd >= callCmd && cmd <= longOuterCallCmd then
    let isProtected ← isProtected chr
    if isProtected then printEsc "protected"
    if odd (cmd - callCmd) then printEsc "long"
    if cmd >= outerCallCmd then printEsc "outer"
    if isProtected || cmd > callCmd then printChar ' '
    print "macro"
  else if cmd == registerCmd || cmd == toksRegisterCmd then
    printEsc (#["count", "dimen", "skip", "muskip"].getD (← saType chr).toNatClampNeg "toks")
    printInt (← saNumber chr)
  else if cmd == ifTestCmd && chr >= unlessCode then
    printEsc "unless"
    if let some name ← primitiveName? ifTestCmd (chr - unlessCode) then printEsc name
  else if cmd == ignoreSpacesCmd then printEsc (← primitiveOfPrimitive)
  else if cmd == endTemplateCmd then printEsc "outer endtemplate"
  else if cmd == extensionCmd then print "[unknown extension!]"
  else print "[unknown command code!]"
where
  character (description : String) : Proc Unit := proc do
    print description
    printCharacter chr
  register (name : String) (base : Pointer) : Proc Unit := proc do
    printEsc name
    printInt (chr - base)

end Tex.Engine
