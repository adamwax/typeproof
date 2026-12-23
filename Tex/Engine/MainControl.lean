import Tex.Engine.Alignments
import Tex.Engine.MainLoop
import Tex.Engine.Messages

/-!
# The chief executive (§1029, §1030, §1045–§1069)

`main_control` in `tex.web` is one large `case` on the mode and the command. Here each mode has a procedure for the
commands that mean something else in other modes, and `commonCommand` carries out the rest.
-/

namespace Tex.Engine

/-- §1069 -/
private def extraRightBrace : Proc Unit := proc do
  printErr "Extra }, or forgotten "
  let group ← curGroup.get
  if group == semiSimpleGroup then printEsc "endgroup"
  else if group == mathShiftGroup then printChar '$'
  else printEsc "right"
  help #["I've deleted a group-closing symbol because it seems to be",
    "spurious, as in `$x}$'. But perhaps the } is legitimate and",
    "you forgot something else, as in `\\hbox{$x}'. In such cases",
    "the way to recover is to insert both the forgotten and the",
    "deleted material, e.g., by typing `I$}'."]
  error
  alignState.incr

/-- Whether macros have to end a paragraph before the current token ends the list that it is in. That is so if
`\partokencontext` is at least `level`. -/
private def leavesParOpen (level : Int32) : Proc Bool := proc do
  if (← mode.get) != hmode then return false
  return (← parTokenContext.get) >= level

/-- §1068. Carries out a right brace, whose meaning depends on the group that it ends. -/
private def handleRightBrace : Proc Unit := proc do
  let group ← curGroup.get
  let isBox := group == vboxGroup || group == vtopGroup || group == vcenterGroup
  let isVertical := isBox || group == insertGroup || group == outputGroup || group == noAlignGroup
  if group == simpleGroup then unsave
  else if isVertical && (← leavesParOpen (if isBox then 1 else 2)) then insertPar
  else if group == hboxGroup then package false
  else if group == adjustedHboxGroup then
    adjustTail.set (← adjustHead)
    package false
  else if group == vboxGroup || group == vtopGroup then
    endGraf
    package (group == vtopGroup)
  else if group == mathGroup then finMathGroup
  else if group == outputGroup then resumePage
  else if group == insertGroup then finishInsertOrAdjust
  else if group == discGroup then buildDiscretionary
  else if group == alignGroup then insertCr
  else if group == noAlignGroup then
    endGraf
    unsave
    alignPeek
  else if group == vcenterGroup then finVcenter
  else if group == mathChoiceGroup then buildChoices
  else if group == bottomLevel then
    printErr "Too many }'s"
    help #["You've closed more groups than you opened.", "Such booboos are generally harmless, so keep going."]
    error
  else if group == semiSimpleGroup || group == mathShiftGroup || group == mathLeftGroup then extraRightBrace
  else confusion "rightbrace"

/-- §1131. Ends an entry of an alignment at the end of its template. -/
private partial def doEndv : Proc Unit := proc do
  let level ← inputPtr.get
  saveInput level
  if !(← isTemplateFinished level) then fatalError "(interwoven alignment preambles are not allowed)"
  if ← leavesParOpen 2 then insertPar
  else if (← curGroup.get) == alignGroup then
    endGraf
    if ← finCol then finRow
  else offSave
where
  /-- Whether the innermost level that has not been read to its end is a template that is at its end. -/
  isTemplateFinished (level : Int32) : Proc Bool := proc do
    let isFinished := (← inputStack.get (8 * level + 3)) == null && (← inputStack.get (8 * level)) == tokenList
    if (← inputStack.get (8 * level + 1)) == vTemplate then return isFinished
    if isFinished then isTemplateFinished (level - 1) else return false

/-- §1056. Appends a rule to the current list. -/
private def appendRule : Proc Unit := proc do
  tailAppend (← scanRuleSpec)
  let m := abs (← mode.get)
  if m == vmode then prevDepth.set (← pdfIgnoredDimen.get)
  else if m == hmode then spaceFactor.set 1000

/-- §1073. Appends a box that a command such as `\raise` shifts. -/
private def shiftBox : Proc Unit := proc do
  let isNegative := (← curChr.get) != 0
  scanNormalDimen
  let shift ← curVal.get
  scanBox (if isNegative then -shift else shift)

/-- §1045, §1210. Carries out a command that means the same in all modes, or that is not allowed in the current one. -/
private def commonCommand (cmd : Int32) : Proc Unit := proc do
  if cmd == relaxCmd then return
  else if cmd == rightBraceCmd then handleRightBrace
  else if cmd == beginGroupCmd then newSaveLevel semiSimpleGroup
  else if cmd == endGroupCmd then
    if (← curGroup.get) == semiSimpleGroup then unsave else offSave
  else if cmd == makeBoxCmd then beginBox 0
  else if cmd == breakPenaltyCmd then appendPenalty
  else if cmd == kernCmd then appendKern
  else if cmd == removeItemCmd then deleteLast
  else if cmd == leaderShipCmd then scanBox (leaderFlag - aLeaders + (← curChr.get))
  else if cmd == extensionCmd then doExtension
  else if cmd == afterAssignmentCmd then
    getToken
    afterToken.set (← curTok.get)
  else if cmd == afterGroupCmd then
    getToken
    saveForAfter (← curTok.get)
  else if cmd == caseShiftCmd then shiftCase
  else if cmd == markCmd then makeMark
  else if cmd == insertCmd then beginInsertOrAdjust
  else if cmd == carRetCmd || cmd == tabMarkCmd then alignError
  else if cmd == noAlignCmd then noAlignError
  else if cmd == omitCmd then omitError
  else if cmd == endCsNameCmd then csError
  else if cmd == inStreamCmd then openOrCloseIn
  else if cmd == messageCmd then issueMessage
  else if cmd == xrayCmd then showWhatever
  else reportIllegalCase

/-- §1046. Whether a command belongs in formulas only. -/
private def isMathOnly (cmd : Int32) : Bool :=
  cmd == supMarkCmd || cmd == subMarkCmd || cmd == mathCharNumCmd || cmd == mathGivenCmd || cmd == xeTeXMathGivenCmd
    || cmd == mathCompCmd || cmd == delimNumCmd || cmd == leftRightCmd || cmd == aboveCmd || cmd == radicalCmd || cmd == mathStyleCmd
    || cmd == mathChoiceCmd || cmd == vcenterCmd || cmd == nonScriptCmd || cmd == mkernCmd || cmd == limitSwitchCmd
    || cmd == mskipCmd || cmd == mathAccentCmd

/-- §1090. Whether a command starts a paragraph in vertical mode. -/
private def startsParagraph (cmd : Int32) : Bool :=
  cmd == letterCmd || cmd == otherCharCmd || cmd == charNumCmd || cmd == charGivenCmd || cmd == mathShiftCmd
    || cmd == unHboxCmd || cmd == vruleCmd || cmd == accentCmd || cmd == discretionaryCmd || cmd == hskipCmd
    || cmd == valignCmd || cmd == exSpaceCmd || cmd == noBoundaryCmd

/-- §1045. Carries out a command other than `\end` in vertical mode. -/
private def verticalCommand (cmd : Int32) : Proc Unit := proc do
  if cmd == spacerCmd then return
  else if startsParagraph cmd then
    backInput
    newGraf true
  else if cmd == parEndCmd then
    normalParagraph
    if (← mode.get) > 0 then buildPage
  else if cmd == startParCmd then newGraf ((← curChr.get) > 0)
  else if cmd == vskipCmd then appendGlue
  else if cmd == leftBraceCmd then newSaveLevel simpleGroup
  else if cmd == hruleCmd then appendRule
  else if cmd == unVboxCmd then unpackage
  else if cmd == hmoveCmd then shiftBox
  else if cmd == halignCmd then initAlign
  else if cmd == endvCmd then doEndv
  else if isMathOnly cmd then insertDollarSign
  else commonCommand cmd

/-- §1130. Carries out `\valign`, or one of the commands that say where text in one direction starts and ends. -/
private def valignOrDirection : Proc Unit := proc do
  let chr ← curChr.get
  if chr == 0 then initAlign
  else if ← mixesDirections then tailAppend (← newMath 0 chr)
  else
    printErr "Improper "
    printCmdChr valignCmd chr
    help #["Sorry, this optional e-TeX feature has been disabled."]
    error

/-- §1045. Carries out a command that is not part of the inner loop in horizontal mode. -/
private def horizontalCommand (cmd : Int32) : Proc Unit := proc do
  if cmd == spacerCmd then
    if (← spaceFactor.get) == 1000 then appendNormalSpace else appSpace
  else if cmd == exSpaceCmd then appendNormalSpace
  else if cmd == leftBraceCmd then newSaveLevel simpleGroup
  else if cmd == mathShiftCmd then initMath
  else if cmd == hskipCmd then appendGlue
  else if cmd == parEndCmd then
    if (← alignState.get) < 0 then offSave
    endGraf
    if (← mode.get) == vmode then buildPage
  else if cmd == unHboxCmd then unpackage
  else if cmd == discretionaryCmd then appendDiscretionary
  else if cmd == vruleCmd then appendRule
  else if cmd == italCorrCmd then appendItalicCorrection
  else if cmd == accentCmd then makeAccent
  else if cmd == startParCmd then indentInHmode
  else if cmd == vmoveCmd then shiftBox
  else if cmd == vadjustCmd then beginInsertOrAdjust
  else if cmd == valignCmd then valignOrDirection
  else if cmd == endvCmd then doEndv
  else if cmd == stopCmd || cmd == vskipCmd || cmd == hruleCmd || cmd == unVboxCmd || cmd == halignCmd then
    headForVmode
  else if isMathOnly cmd then insertDollarSign
  else commonCommand cmd

/-- Whether `\XeTeXinterchartoks` has something to read before a command that is not a character. -/
@[inline] private def endsCharacters : TexM Bool := do
  if (← xeTeXInterCharTokens.get) > 0 then readAfterCharacter else return false

/-- §1045. Carries out a command in math mode. -/
private def mathCommand (cmd : Int32) : Proc Unit := proc do
  if cmd == letterCmd || cmd == otherCharCmd || cmd == charGivenCmd || cmd == charNumCmd || cmd == mathCharNumCmd
      || cmd == mathGivenCmd || cmd == xeTeXMathGivenCmd || cmd == delimNumCmd then mathCharacter
  else if cmd == spacerCmd || cmd == noBoundaryCmd then return
  else if cmd == leftBraceCmd then mathLeftBrace
  else if cmd == mathShiftCmd then mathShift
  else if cmd == supMarkCmd || cmd == subMarkCmd then subSup
  else if cmd == mathCompCmd then mathComp
  else if cmd == leftRightCmd then mathLeftRight
  else if cmd == mathStyleCmd then mathStyle
  else if cmd == hskipCmd || cmd == mskipCmd then appendGlue
  else if cmd == mkernCmd then appendKern
  else if cmd == limitSwitchCmd then mathLimitSwitch
  else if cmd == aboveCmd then mathFraction
  else if cmd == radicalCmd then mathRadical
  else if cmd == accentCmd || cmd == mathAccentCmd then mathAc
  else if cmd == vcenterCmd then vcenter
  else if cmd == mathChoiceCmd then appendChoices
  else if cmd == nonScriptCmd then nonScript
  else if cmd == exSpaceCmd then
    if !(← endsCharacters) then appendNormalSpace
  else if cmd == unHboxCmd then unpackage
  else if cmd == vruleCmd then appendRule
  else if cmd == vmoveCmd then shiftBox
  else if cmd == vadjustCmd then beginInsertOrAdjust
  else if cmd == discretionaryCmd then appendDiscretionary
  else if cmd == italCorrCmd then tailAppend (← newKern 0)
  else if cmd == startParCmd then indentInHmode
  else if cmd == eqNoCmd then eqNo
  else if cmd == halignCmd then
    if ← privileged then
      if (← curGroup.get) == mathShiftGroup then initAlign else offSave
  else if cmd == endvCmd || cmd == parEndCmd || cmd == stopCmd || cmd == vskipCmd || cmd == unVboxCmd
      || cmd == valignCmd || cmd == hruleCmd then insertDollarSign
  else commonCommand cmd

mutual

/-- §1030. Reads the next command and carries it out, and so on until the job ends. -/
partial def nextCommand : Proc Unit := proc do
  letWatch true
  getXToken
  thisCommand

/-- §1030. Carries out the command that has been read, and then those after it. -/
private partial def thisCommand : Proc Unit := proc do
  if (← tracingCommands.get) > 0 then showCurCmdChr
  let cmd ← curCmd.get
  let m := abs (← mode.get)
  if m == hmode && !isCharacter cmd && cmd != charNumCmd && cmd != noBoundaryCmd then if ← endsCharacters then return ← nextCommand
  if cmd > maxNonPrefixedCommand then
    prefixedCommand
    nextCommand
  else if cmd == ignoreSpacesCmd then
    getNonBlank
    thisCommand
  else if m == hmode then
    if isCharacter cmd then characters
    else if cmd == charNumCmd then
      scanUsvNum
      curChr.set (← curVal.get)
      characters
    else if cmd == noBoundaryCmd then
      getXToken
      let cmd ← curCmd.get
      if isCharacter cmd || cmd == charNumCmd then cancelBoundary.set true
      thisCommand
    else
      horizontalCommand cmd
      nextCommand
  else if m == mmode then
    mathCommand cmd
    nextCommand
  else if cmd == stopCmd then
    if !(← itsAllOver) then nextCommand
  else
    verticalCommand cmd
    nextCommand

private partial def characters : Proc Unit := proc do
  if ← mainLoop then thisCommand else nextCommand

end

/-- §1030. Carries out commands until the job ends. -/
def mainControl : Proc Unit := proc do
  if (← everyJob.get) != null then beginTokenList (← everyJob.get) everyJobText
  nextCommand

end Tex.Engine
