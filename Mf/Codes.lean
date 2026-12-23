import Mf.Machine

/-!
# The numbers Metafont gives things

A name follows `mf.web` in camel case. Command codes take the suffix `Cmd`, types `Type`, name types `Name` and operation
codes `Op`.
-/

namespace Mf

open Tex

/-- §158. The null pointer. -/
abbrev null : Pointer := 0
abbrev memMin : Pointer := 0
/-- §153. Larger than any pointer, and used as a flag by §166. -/
abbrev maxHalfword : Int32 := 0xFFFFFFF
/-- §324. What the coordinates of edges are measured from, and the bound on everything that is packed with a weight. -/
abbrev zeroField : Int32 := 4096

/-! ## Printing and interaction -/

/-- §54. Settings of `selector`. -/
codes 0 noPrint termOnly logOnly termAndLog pseudo newString
/-- §68 -/
codes 0 batchMode nonstopMode scrollMode errorStopMode
/-- §71 -/
codes 0 spotless warningIssued errorMessageIssued fatalErrorStop

/-! ## Arithmetic -/

/-- §95. The largest number that Metafont likes. -/
abbrev elGordo : Int32 := 0x7FFFFFFF
/-- §101. Scaled numbers. -/
abbrev quarterUnit : Scaled := 0x4000
abbrev halfUnit : Scaled := 0x8000
abbrev threeQuarterUnit : Scaled := 0xC000
abbrev unity : Scaled := 0x10000
abbrev two : Scaled := 0x20000
abbrev three : Scaled := 0x30000
/-- §105 -/
abbrev fractionHalf : Fraction := 0x8000000
abbrev fractionOne : Fraction := 0x10000000
abbrev fractionTwo : Fraction := 0x20000000
abbrev fractionThree : Fraction := 0x30000000
abbrev fractionFour : Fraction := 0x40000000
/-- §106 -/
abbrev fortyFiveDeg : Angle := 45 * 0x100000
abbrev ninetyDeg : Angle := 90 * 0x100000
abbrev oneEightyDeg : Angle := 180 * 0x100000
abbrev threeSixtyDeg : Angle := 360 * 0x100000

/-- §139. The octants, by what has to be done with a vector in them to bring it into the first. -/
abbrev negateX : Int32 := 1
abbrev negateY : Int32 := 2
abbrev switchXAndY : Int32 := 4
abbrev firstOctant : Int32 := 1
abbrev secondOctant : Int32 := 5
abbrev thirdOctant : Int32 := 6
abbrev fourthOctant : Int32 := 2
abbrev fifthOctant : Int32 := 4
abbrev sixthOctant : Int32 := 8
abbrev seventhOctant : Int32 := 7
abbrev eighthOctant : Int32 := 3

/-! ## Commands (§186) -/

codes 1
  ifTestCmd fiOrElseCmd inputCmd iterationCmd repeatLoopCmd exitTestCmd relaxCmd scanTokensCmd expandAfterCmd
  definedMacroCmd displayCmd saveCmd interimCmd letCmd newInternalCmd macroDefCmd shipOutCmd addToCmd cullCmd tfmCmd
  protectionCmd showCmd modeCmd randomSeedCmd messageCmd everyJobCmd delimitersCmd openWindowCmd specialCmd typeNameCmd
  leftDelimiterCmd beginGroupCmd nullaryCmd unaryCmd strOpCmd cycleCmd primaryBinaryCmd capsuleTokenCmd stringTokenCmd
  internalQuantityCmd tagTokenCmd numericTokenCmd plusOrMinusCmd tertiarySecondaryMacroCmd tertiaryBinaryCmd leftBraceCmd
  pathJoinCmd ampersandCmd expressionTertiaryMacroCmd expressionBinaryCmd equalsCmd andCmd secondaryPrimaryMacroCmd
  slashCmd secondaryBinaryCmd paramTypeCmd controlsCmd tensionCmd atLeastCmd curlCmd macroSpecialCmd rightDelimiterCmd
  leftBracketCmd rightBracketCmd rightBraceCmd withOptionCmd cullOpCmd thingToAddCmd ofTokenCmd fromTokenCmd toTokenCmd
  atTokenCmd inWindowCmd stepTokenCmd untilTokenCmd ligKernTokenCmd assignmentCmd skipToCmd bcharLabelCmd doubleColonCmd
  colonCmd commaCmd semicolonCmd endGroupCmd stopCmd

/-- §186. The bounds of what the scanner tells apart. -/
abbrev minCommand : Int32 := definedMacroCmd + 1
abbrev maxStatementCommand : Int32 := typeNameCmd
abbrev minPrimaryCommand : Int32 := typeNameCmd
abbrev minSuffixToken : Int32 := internalQuantityCmd
abbrev maxSuffixToken : Int32 := numericTokenCmd
abbrev maxPrimaryCommand : Int32 := plusOrMinusCmd
abbrev minTertiaryCommand : Int32 := plusOrMinusCmd
abbrev maxTertiaryCommand : Int32 := tertiaryBinaryCmd
abbrev minExpressionCommand : Int32 := leftBraceCmd
abbrev maxExpressionCommand : Int32 := equalsCmd
abbrev minSecondaryCommand : Int32 := andCmd
abbrev maxSecondaryCommand : Int32 := secondaryBinaryCmd
abbrev maxCommandCode : Int32 := stopCmd
/-- §186. Added to the command code of a protected token. -/
abbrev outerTag : Int32 := maxCommandCode + 1

example : stopCmd = 85 := by decide

/-- §186. Whether a command is a macro with a definition that counts its references. -/
@[inline] def isMacroCmd (cmd : Int32) : Bool :=
  cmd == definedMacroCmd || cmd == secondaryPrimaryMacroCmd || cmd == tertiarySecondaryMacroCmd
    || cmd == expressionTertiaryMacroCmd

/-! ## Types (§187) and name types (§188) -/

codes 0
  undefinedType vacuousType booleanType unknownBooleanType stringType unknownStringType penType unknownPenType
  futurePenType pathType unknownPathType pictureType unknownPictureType transformType pairType numericType knownType
  dependentType protoDependentType independentType tokenListType structuredType unsuffixedMacroType suffixedMacroType

/-- §187. Added to the type of a variable while it has no value. -/
abbrev unknownTag : Int32 := 1

/-- §187. Whether a type is that of a variable that belongs to a ring of variables without a value. -/
@[inline] def isUnknownType (t : Int32) : Bool :=
  t == unknownBooleanType || t == unknownStringType || t == unknownPenType || t == unknownPictureType
    || t == unknownPathType

codes 0
  rootName savedRootName structuredRootName subscrName attrName xPartName yPartName xxPartName xyPartName yxPartName
  yyPartName capsuleName tokenName

/-! ## Operations (§189) -/

codes 30
  trueOp falseOp nullPictureOp nullPenOp jobNameOp readStringOp penCircleOp normalDeviateOp oddOp knownOp unknownOp notOp
  decimalOp reverseOp makePathOp makePenOp totalWeightOp octOp hexOp asciiOp charOp lengthOp turningOp xPartOp yPartOp
  xxPartOp xyPartOp yxPartOp yyPartOp sqrtOp mExpOp mLogOp sinDOp cosDOp floorOp uniformDeviateOp charExistsOp angleOp
  cycleOp plusOp minusOp timesOp overOp pythagAddOp pythagSubOp orOp andOp lessThanOp lessOrEqualOp greaterThanOp
  greaterOrEqualOp equalToOp unequalToOp concatenateOp rotatedByOp slantedByOp scaledByOp shiftedByOp transformedByOp
  xScaledOp yScaledOp zScaledOp intersectOp doubleDotOp substringOp subpathOp directionTimeOp pointOp precontrolOp
  postcontrolOp penOffsetOp

/-- §189. The first of the operations that are followed by `of`. -/
abbrev minOf : Int32 := substringOp

example : penOffsetOp = 100 := by decide

/-- §226. How the parameters of a macro are given. -/
codes 0 generalMacro primaryMacro secondaryMacro tertiaryMacro exprMacro ofMacro suffixMacro textMacro

/-- §393. Where one octant borders on another: at an axis or at a diagonal. -/
codes 0 axisTransition diagonalTransition

/-! ## Operands of commands -/

/-- §683. What kind of definition or loop begins or ends. -/
codes 0 endDef startDef varDef
codes 0 endFor startForever
/-- §688 -/
codes 0 quoteCode macroPrefix macroAt macroSuffix
/-- §738 -/
codes 1 ifCode fiCode elseCode elseIfCode
/-- §1037 -/
codes 0 showTokenCode showStatsCode showCode showVarCode showDependenciesCode
/-- §403 -/
codes 0 doublePathCode contourCode alsoCode
/-- §1052 -/
codes 0 dropCode keepCode
/-- §1079 -/
codes 0 messageCode errMessageCode errHelpCode
/-- §1101 -/
codes 0 charListCode ligTableCode extensibleCode headerByteCode fontDimenCode
/-- §1092. What the `charRemainder` of a character is for. -/
codes 0 noTag ligTag listTag extTag
/-- §1093. In a ligature program, a step that skips this many others is the last one. -/
abbrev stopFlag : Int32 := 128
/-- §1093. The operation codes of a ligature program from this one on are kerns. -/
abbrev kernFlag : Int32 := 128
/-- §1096. How many bytes the header of a TFM file can have. -/
abbrev headerSize : Int32 := 100

/-- §659. What the scanner is doing, for what an unexpected end of its input would mean. -/
codes 0 normal skipping flushing absorbing varDefining opDefining loopDefining

/-- §632. The types of token lists. If `index` is smaller, it is the number of a file or of a line from the terminal. -/
codes 1000 foreverText loopText parameterText backedUp inserted macroText

/-! ## Character classes (§198) -/

abbrev digitClass : Int32 := 0
abbrev periodClass : Int32 := 1
abbrev spaceClass : Int32 := 2
abbrev percentClass : Int32 := 3
abbrev stringClass : Int32 := 4
abbrev rightParenClass : Int32 := 8
abbrev letterClass : Int32 := 9
abbrev leftBracketClass : Int32 := 17
abbrev rightBracketClass : Int32 := 18
abbrev invalidClass : Int32 := 20

/-- §198. Whether each character of a class is a token of its own. -/
@[inline] def isIsolatedClass (c : Int32) : Bool := c >= 5 && c <= 8

/-- §199. The class of a character. Tokens consist of characters of the same class. As in TeX Live, tabs and form feeds are like
spaces. -/
def charClass (c : Int32) : Int32 :=
  if c == '\t' || c == 12 then spaceClass
  else if c < ' ' || c >= 127 then invalidClass
  else (classes.get! (c - ' ').toNatClampNeg).toUInt32.toInt32
where
  /-- The classes of the characters from the space on. -/
  classes : ByteArray := ⟨#[
    2, 14, 4, 15, 15, 3, 15, 11, 7, 8, 13, 12, 5, 12, 1, 13,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 6, 10, 10, 10, 14,
    15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
    9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 13, 18, 16, 9,
    11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
    9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 19, 10, 19, 16]⟩

/-! ## Sizes of nodes and places that never move (§175) -/

/-- §475 -/
abbrev coordNodeSize : Int32 := 3
/-- §472 -/
abbrev penNodeSize : Int32 := 10
abbrev nullCoords : Pointer := memMin
abbrev nullPen : Pointer := nullCoords + coordNodeSize
abbrev depHead : Pointer := nullPen + penNodeSize
abbrev zeroVal : Pointer := depHead + 2
abbrev tempVal : Pointer := zeroVal + 2
abbrev endAttr : Pointer := tempVal
abbrev infVal : Pointer := endAttr + 2
abbrev badVardef : Pointer := infVal + 2
abbrev loMemStatMax : Pointer := badVardef + 1

/-- §214 -/
abbrev tokenNodeSize : Int32 := 2
/-- §228 -/
abbrev valueNodeSize : Int32 := 2
/-- §229 -/
abbrev attrNodeSize : Int32 := 3
abbrev subscrNodeSize : Int32 := 3
/-- §229. The attribute `[]`. -/
abbrev collectiveSubscript : Int32 := 0
/-- §230 -/
abbrev pairNodeSize : Int32 := 4
abbrev transformNodeSize : Int32 := 12
/-- §250 -/
abbrev saveNodeSize : Int32 := 2
/-- §255 -/
abbrev knotNodeSize : Int32 := 7
/-- §587 -/
abbrev depNodeSize : Int32 := 2
/-- §325, §326 -/
abbrev rowNodeSize : Int32 := 2
abbrev edgeHeaderSize : Int32 := 6
/-- §324. An edge is the number 8 · column + weight + `zeroW`. -/
abbrev zeroW : Int32 := 4
/-- §324. What ends the unsorted edges of a row if its sorted ones have been shown. -/
abbrev void : Pointer := null + 1
/-- §585. The serial numbers of independent variables are multiples of this. -/
abbrev sScale : Int32 := 64

/-! ## Knots (§255, §256) -/

/-- §255, §256, §272. The types of a knot on its left and on its right. -/
codes 0 endpoint explicitKnot givenKnot curlKnot openKnot endCycle

end Mf
