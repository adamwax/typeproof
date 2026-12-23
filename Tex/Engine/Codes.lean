import Tex.Engine.Machine

/-!
# The numbers TeX gives things

Command codes, modes, node types and the regions of `eqtb`. A name follows `tex.web` in camel case, or `xetex.web` if it starts
with `xeTeX`; command codes also take the suffix `Cmd`, because many of them are Lean keywords.
-/

namespace Tex.Engine

open Lean in
/-- `regions 1 (a 256) (b 10)` lays regions of the given sizes end to end from 1: `a := 1`, `b := 257`. -/
macro doc:(docComment)? "regions " first:num regions:("(" ident num ")")* : command => do
  let mut commands := #[]
  let mut start := first.getNat
  for region in regions do
    let name : Ident := ⟨region.raw[1]⟩
    let size : NumLit := ⟨region.raw[2]⟩
    commands := commands.push (← `($[$doc:docComment]? abbrev $name : Int32 := $(quote start)))
    start := start + size.getNat
  return ⟨mkNullNode commands⟩

/-- §115. The null pointer. -/
abbrev null : Pointer := 0
/-- §110. Larger than any pointer or token, and used as a flag by §124 and §982. -/
abbrev maxHalfword : Int32 := 0x3FFFFFFF
/-- §110 -/
abbrev maxQuarterword : Int32 := 255
/-- §12. Memory starts at 1, so that 0 can be `null`. -/
abbrev memMin : Pointer := 1
abbrev memBot : Pointer := 1

/-- §22 -/
abbrev nullCode : Int32 := 0
abbrev carriageReturn : Int32 := 13
abbrev invalidCode : Int32 := 127

/-- Larger than the code of any character: TeX has 256 characters, and XeTeX all of Unicode. The operand of `\relax` and
other numbers that no character may have start here. -/
abbrev tooBigChar : Int32 := 0x110000

/-! ## Printing and interaction -/

/-- §54. Settings of `selector`; 0 to 15 select a `\write` stream. -/
codes 16 noPrint termOnly logOnly termAndLog pseudo newString
/-- §73 -/
codes 0 batchMode nonstopMode scrollMode errorStopMode
/-- §76. The last one is for a job that somebody has stopped. -/
codes 0 spotless warningIssued errorMessageIssued fatalErrorStop stopped

/-! ## Arithmetic -/

/-- §101 -/
abbrev unity : Scaled := 0x10000
abbrev two : Scaled := 0x20000
/-- §108 -/
abbrev infBad : Int32 := 10000
/-- §421 -/
abbrev maxDimen : Scaled := 0x3FFFFFFF
/-- §445 -/
abbrev infinity : Int32 := 0x7FFFFFFF
/-- §833 -/
abbrev awfulBad : Int32 := 0x3FFFFFFF
/-- §974 -/
abbrev deplorable : Int32 := 100000

/-! ## Commands (§207–§210) -/

codes 0
  relaxCmd leftBraceCmd rightBraceCmd mathShiftCmd tabMarkCmd carRetCmd macParamCmd supMarkCmd subMarkCmd endvCmd
  spacerCmd letterCmd otherCharCmd parEndCmd stopCmd delimNumCmd charNumCmd mathCharNumCmd markCmd xrayCmd
  makeBoxCmd hmoveCmd vmoveCmd unHboxCmd unVboxCmd removeItemCmd hskipCmd vskipCmd mskipCmd kernCmd
  mkernCmd leaderShipCmd halignCmd valignCmd noAlignCmd vruleCmd hruleCmd insertCmd vadjustCmd ignoreSpacesCmd
  afterAssignmentCmd afterGroupCmd breakPenaltyCmd startParCmd italCorrCmd accentCmd mathAccentCmd
  discretionaryCmd eqNoCmd leftRightCmd
  mathCompCmd limitSwitchCmd aboveCmd mathStyleCmd mathChoiceCmd nonScriptCmd vcenterCmd caseShiftCmd messageCmd
  extensionCmd
  inStreamCmd beginGroupCmd endGroupCmd omitCmd exSpaceCmd noBoundaryCmd radicalCmd endCsNameCmd charGivenCmd
  mathGivenCmd xeTeXMathGivenCmd
  lastItemCmd toksRegisterCmd assignToksCmd assignIntCmd assignDimenCmd assignGlueCmd assignMuGlueCmd
  assignFontDimenCmd assignFontIntCmd setAuxCmd
  setPrevGrafCmd setPageDimenCmd setPageIntCmd setBoxDimenCmd setShapeCmd defCodeCmd xeTeXDefCodeCmd defFamilyCmd
  setFontCmd defFontCmd registerCmd
  advanceCmd multiplyCmd divideCmd prefixCmd letCmd shorthandDefCmd readToCsCmd defCmd setBoxCmd hyphDataCmd
  setInteractionCmd
  undefinedCsCmd expandAfterCmd noExpandCmd inputCmd ifTestCmd fiOrElseCmd csNameCmd convertCmd theCmd topBotMarkCmd
  callCmd longCallCmd outerCallCmd longOuterCallCmd endTemplateCmd dontExpandCmd glueRefCmd shapeRefCmd boxRefCmd
  dataCmd

/-- Codes that only a category code, a macro body or a template can have; each shares its number with a command. -/
abbrev escapeCmd : Int32 := 0
abbrev outParamCmd : Int32 := 5
abbrev ignoreCmd : Int32 := 9
abbrev activeCharCmd : Int32 := 13
abbrev matchCmd : Int32 := 13
abbrev commentCmd : Int32 := 14
abbrev endMatchCmd : Int32 := 14
abbrev invalidCharCmd : Int32 := 15

abbrev maxCharCode : Int32 := 15
abbrev minInternal : Int32 := charGivenCmd
abbrev maxInternal : Int32 := registerCmd
abbrev maxNonPrefixedCommand : Int32 := lastItemCmd
abbrev maxCommand : Int32 := setInteractionCmd

/-- §358. The `curChr` of a `\relax` that stands for a token `\noexpand` protected. -/
abbrev noExpandFlag : Int32 := tooBigChar + 1

/-! ## Modes and groups -/

/-- §211 -/
abbrev vmode : Int32 := 1
abbrev hmode : Int32 := vmode + maxCommand + 1
abbrev mmode : Int32 := hmode + maxCommand + 1
/-- §212 -/
abbrev ignoreDepth : Scaled := -65536000

/-- §268 -/
codes 0 restoreOldValue restoreZero insertToken levelBoundary restoreSa
/-- §269 -/
codes 0
  bottomLevel simpleGroup hboxGroup adjustedHboxGroup vboxGroup vtopGroup alignGroup noAlignGroup outputGroup
  mathGroup discGroup insertGroup vcenterGroup mathChoiceGroup semiSimpleGroup mathShiftGroup mathLeftGroup

/-! ## Input states -/

/-- §303 -/
abbrev midLine : Int32 := 1
abbrev skipBlanks : Int32 := 2 + maxCharCode
abbrev newLine : Int32 := 3 + maxCharCode + maxCharCode
/-- §305 -/
codes 1 skipping defining matching aligning absorbing
/-- §307. The types from `outputText` to `everyEofText` are in the order of the parameters that hold such a list. -/
abbrev tokenList : Int32 := 0
codes 0
  parameter uTemplate vTemplate backedUp backedUpChar inserted macroText outputText everyParText everyMathText everyDisplayText
  everyHboxText everyVboxText everyJobText everyCrText markText everyEofText writeText interCharText

/-! ## Nodes -/

/-- §135–§159, §688, §689 -/
codes 0
  hlistNode vlistNode ruleNode insNode markNode adjustNode ligatureNode discNode whatsitNode mathNode glueNode
  kernNode penaltyNode unsetNode styleNode choiceNode
/-- §682–§687 -/
codes 16
  ordNoad opNoad binNoad relNoad openNoad closeNoad punctNoad innerNoad radicalNoad fractionNoad underNoad overNoad
  accentNoad vcenterNoad leftNoad rightNoad

abbrev boxNodeSize : Int32 := 7
abbrev ruleNodeSize : Int32 := 4
abbrev insNodeSize : Int32 := 5
abbrev smallNodeSize : Int32 := 2
abbrev glueSpecSize : Int32 := 4
abbrev ifNodeSize : Int32 := 2
abbrev movementNodeSize : Int32 := 3
abbrev noadSize : Int32 := 4
abbrev radicalNoadSize : Int32 := 5
abbrev fractionNoadSize : Int32 := 6
abbrev accentNoadSize : Int32 := 5
abbrev styleNodeSize : Int32 := 3
abbrev alignStackNodeSize : Int32 := 5
abbrev spanNodeSize : Int32 := 2
abbrev activeNodeSize : Int32 := 3
abbrev passiveNodeSize : Int32 := 2
abbrev deltaNodeSize : Int32 := 7
abbrev pageInsNodeSize : Int32 := 4
abbrev writeNodeSize : Int32 := 2
abbrev openNodeSize : Int32 := 3

/-- §135. Fields of a box, as offsets from its first word; `\wd`, `\ht` and `\dp` are these numbers. -/
abbrev widthOffset : Int32 := 1
abbrev depthOffset : Int32 := 2
abbrev heightOffset : Int32 := 3

/-- §135. A glue sign or order, or the subtype of an ordinary glue or kern node. -/
abbrev normal : Int32 := 0
abbrev stretching : Int32 := 1
abbrev shrinking : Int32 := 2
/-- §138. A rule dimension that the enclosing box will supply. -/
abbrev nullFlag : Scaled := -0x40000000
/-- §147 -/
abbrev before : Int32 := 0
abbrev after : Int32 := 1
/-- §149. Subtypes of glue nodes; 1 to 18 name a glue parameter. -/
codes 98 condMathGlue muGlue aLeaders cLeaders xLeaders
/-- §150 -/
codes 1 fil fill filll
/-- §155. Subtypes of kern nodes. -/
abbrev explicit : Int32 := 1
abbrev accKern : Int32 := 2
/-- One that `\pdfprependkern` or `\pdfappendkern` made. -/
abbrev characterKern : Int32 := 3
/-- The type of a kern from `\XeTeXinterwordspaceshaping`. -/
abbrev spaceAdjustment : Int32 := 4
/-- §157 -/
abbrev infPenalty : Int32 := infBad
abbrev ejectPenalty : Int32 := -infPenalty

/-- §681. What a noad's nucleus, subscript or superscript holds; the first is `empty` in `tex.web`. -/
codes 0 empty mathChar subBox subMlist mathTextChar
/-- §682 -/
abbrev limits : Int32 := 1
abbrev noLimits : Int32 := 2
/-- §683. A fraction's thickness when the font decides it. -/
abbrev defaultCode : Int32 := 0x40000000
/-- §688 -/
abbrev displayStyle : Int32 := 0
abbrev textStyle : Int32 := 2
abbrev scriptStyle : Int32 := 4
abbrev scriptScriptStyle : Int32 := 6
abbrev cramped : Int32 := 1
/-- §699. Where the fonts for each size start in the table of families. TeX has 16 families, and XeTeX 256. -/
abbrev textSize : Int32 := 0
abbrev scriptSize : Int32 := 256
abbrev scriptScriptSize : Int32 := 512

/-- §644. How `hpack` and `vpackage` take the size they are given; `natural` in `tex.web` is 0 and `additional`. -/
codes 0 exactly additional

/-- §1341. Subtypes of whatsit nodes. -/
codes 0 openNode writeNode closeNode specialNode languageNode
/-- The stream of a `\write` whose text is a command for the system. -/
abbrev systemStream : Int32 := 18
/-- §1344 -/
abbrev immediateCode : Int32 := 4
abbrev setLanguageCode : Int32 := 5

/-! ## Operands of commands -/

/-- §382 -/
codes 0 topMarkCode firstMarkCode botMarkCode splitFirstMarkCode splitBotMarkCode
/-- §410. The kinds of value an internal quantity can have. -/
codes 0 intVal dimenVal glueVal muVal identVal tokVal
/-- §416 -/
codes 3 lastNodeTypeCode inputLineNoCode badnessCode
/-- §468 -/
codes 0 numberCode romanNumeralCode stringCode meaningCode fontNameCode eTeXRevisionCode jobNameCode
/-- §480. States of a `\read` stream; one that is being read is `normal`. -/
abbrev justOpen : Int32 := 1
abbrev closed : Int32 := 2
/-- §487 -/
codes 0
  ifCharCode ifCatCode ifIntCode ifDimCode ifOddCode ifVmodeCode ifHmodeCode ifMmodeCode ifInnerCode ifVoidCode
  ifHboxCode ifVboxCode ifxCode ifEofCode ifTrueCode ifFalseCode ifCaseCode
/-- §489 -/
codes 1 ifCode fiCode elseCode orCode
/-- §780 -/
codes 0x110001 spanCode crCode crCrCode
/-- §1058 -/
codes 0 filCode fillCode ssCode filNegCode skipCode mskipCode
/-- §1071. `\vtop`, `\vbox` and `\hbox` are `vtopCode`, `vtopCode + vmode` and `vtopCode + hmode`. -/
codes 0 boxCode copyCode lastBoxCode vsplitCode vtopCode
/-- §1071. What becomes of a box: smaller contexts shift it by that amount, larger ones store or ship it. -/
abbrev boxFlag : Int32 := 0x40000000
abbrev globalBoxFlag : Int32 := 0x40008000
abbrev shipOutFlag : Int32 := 0x40010000
abbrev leaderFlag : Int32 := 0x40010001
/-- §1178 -/
codes 0 aboveCode overCode atopCode delimitedCode
/-- §1222 -/
codes 0 charDefCode mathCharDefCode countDefCode dimenDefCode skipDefCode muSkipDefCode toksDefCode
/-- §1291 -/
codes 0 showCode showBoxCode showTheCode showListsCode

/-! ## The regions of `eqtb` (§222–§247) -/

/-- The most fonts, and the most multiletter control sequences, that `eqtb` has room for. -/
abbrev fontCapacity : Nat := 9000
abbrev hashCapacity : Nat := 665536

regions 1
  (activeBase 0x110000) (singleBase 0x110000) (nullCs 1) (hashBase 665536)
  (frozenControlSequence 1) (frozenCr 1) (frozenEndGroup 1) (frozenRight 1) (frozenFi 1) (frozenEndTemplate 1)
  (frozenEndv 1) (frozenRelax 1) (endWrite 1) (frozenPrimitive 1) (frozenDontExpand 1) (frozenNullFont 9001)
  (undefinedControlSequence 1)
  (glueBase 18) (xeTeXGlueBase 1) (skipBase 256) (muSkipBase 256)
  (localBase 10) (eTeXToksBase 1) (pdfTeXToksBase 4) (xeTeXToksBase 1) (toksBase 256) (eTeXPenaltiesBase 4)
  (boxBase 256)
  (curFontLoc 1) (mathFontBase 768)
  (catCodeBase 0x110000) (lcCodeBase 0x110000) (ucCodeBase 0x110000) (sfCodeBase 0x110000) (mathCodeBase 0x110000)
  (intBase 55) (eTeXIntBase 10) (pdfTeXIntBase 42) (xeTeXIntBase 14) (countBase 256) (delCodeBase 0x110000)
  (dimenBase 21) (pdfTeXDimenBase 13) (scaledBase 256) (eqtbEnd 0)

example : frozenControlSequence - hashBase = Int32.ofNat hashCapacity := by decide
example : undefinedControlSequence - frozenNullFont = Int32.ofNat fontCapacity + 1 := by decide

abbrev frozenProtection : Pointer := frozenControlSequence
/-- §222. The identifier of font `f` is the control sequence at `fontIdBase + f`. -/
abbrev fontIdBase : Pointer := frozenNullFont
abbrev eqtbSize : Pointer := eqtbEnd - 1

/-- §221 -/
abbrev levelZero : Int32 := 0
abbrev levelOne : Int32 := 1
/-- §232 -/
abbrev nullFont : Int32 := 0

/-! ## Math codes (§232)

A math code has the character in its lowest 21 bits, then the class in 3 bits, and the family in the highest 8. The numbers
of 15 bits that TeX uses for them are turned into this when they are read, and back when they are shown. -/

/-- §232. The class of a character that can be in the current family. -/
abbrev varClass : Int32 := 7
/-- §232. The math code of a character that acts as an active one in formulas. -/
abbrev activeMathCode : Int32 := 0x1FFFFF

@[always_inline, inline] def mathChr (code : Int32) : Int32 := ⟨code.toUInt32 &&& 0x1FFFFF⟩
@[always_inline, inline] def mathClass (code : Int32) : Int32 := ⟨code.toUInt32 >>> 21 &&& 7⟩
@[always_inline, inline] def mathFamily (code : Int32) : Int32 := ⟨code.toUInt32 >>> 24⟩
@[always_inline, inline] def packMathCode (class_ family chr : Int32) : Int32 :=
  ⟨family.toUInt32 <<< 24 ||| class_.toUInt32 <<< 21 ||| chr.toUInt32⟩

/-- §232. The math code that TeX writes as the number `n`. -/
def mathCodeOf (n : Int32) : Int32 :=
  if n == 0x8000 then activeMathCode else packMathCode (n / 0x1000) (n / 0x100 % 16) (n % 256)
/-- §232. The number that TeX writes for a math code. -/
def mathNumber (code : Int32) : Int32 :=
  if mathChr code == activeMathCode then 0x8000
  else 0x1000 * mathClass code + 0x100 * mathFamily code + mathChr code

/-! ## Tokens (§289) -/

/-- A character is the token `charLimit * cmd + chr`. -/
abbrev charLimit : Int32 := 0x200000
@[always_inline, inline] def tokenCmd (t : Int32) : Int32 := ⟨t.toUInt32 >>> 21⟩
@[always_inline, inline] def tokenChr (t : Int32) : Int32 := ⟨t.toUInt32 &&& 0x1FFFFF⟩
/-- A control sequence is this flag plus its location in `eqtb`. -/
abbrev csTokenFlag : Int32 := 0x1FFFFFF
abbrev leftBraceToken : Int32 := 0x200000
abbrev leftBraceLimit : Int32 := 0x400000
abbrev rightBraceToken : Int32 := 0x400000
abbrev rightBraceLimit : Int32 := 0x600000
abbrev mathShiftToken : Int32 := 0x600000
abbrev tabToken : Int32 := 0x800000
abbrev outParamToken : Int32 := 0xA00000
abbrev macParamToken : Int32 := 0xC00000
abbrev spaceToken : Int32 := 0x1400020
abbrev letterToken : Int32 := 0x1600000
abbrev otherToken : Int32 := 0x1800000
abbrev matchToken : Int32 := 0x1A00000
abbrev endMatchToken : Int32 := 0x1C00000
/-- Before the parameters of a macro that `\protected` defined. -/
abbrev protectedToken : Int32 := 0x1C00001
/-- §780 -/
abbrev endTemplateToken : Int32 := csTokenFlag + frozenEndTemplate
/-- §1371 -/
abbrev endWriteToken : Int32 := csTokenFlag + endWrite

/-! ## Fonts -/

/-- §544 -/
codes 0 noTag ligTag listTag extTag
/-- §547. The seven parameters every font has. -/
codes 1 slantCode spaceCode spaceStretchCode spaceShrinkCode xHeightCode quadCode extraSpaceCode
/-- §549. A character code that no font has, and a `bcharLabel` that leads nowhere. -/
abbrev nonChar : Int32 := tooBigChar
abbrev nonAddress : Int32 := 0

end Tex.Engine
