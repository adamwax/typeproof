import Tex.Engine.FontMetrics

/-!
# Actions that several modes share

`tex.web` declares these with the chief executive, but paragraphs, alignments, formulas and the output routine call
them too.
-/

namespace Tex.Engine

/-- §1070. Gives the parameters that shape a single paragraph their usual values. -/
def normalParagraph : Proc Unit := proc do
  if (← looseness.get) != 0 then eqWordDefine looseness.loc 0
  if (← hangIndent.get) != 0 then eqWordDefine hangIndent.loc 0
  if (← hangAfter.get) != 1 then eqWordDefine hangAfter.loc 1
  if (← parShapePtr.get) != null then eqDefine parShapePtr.loc shapeRefCmd null
  if (← interLinePenalties.get) != null then eqDefine interLinePenalties.loc shapeRefCmd null

/-- §1091. Brings `\lefthyphenmin` or `\righthyphenmin` between 1 and 63. -/
def normMin (h : Int32) : Int32 := if h <= 0 then 1 else if h >= 63 then 63 else h

/-- §934. Sets `curLang` from `\language`. -/
def setCurLang : Proc Unit := proc do
  let l ← language.get
  curLang.set (if l <= 0 || l > 255 then 0 else l)

/-- §1065. Makes `p`, and what it links to, the tokens that end the current group, and prints them. -/
private def matchGroup (p : Pointer) : Proc Unit := proc do
  let group ← curGroup.get
  if group == semiSimpleGroup then
    setInfo p (csTokenFlag + frozenEndGroup)
    printEsc "endgroup"
  else if group == mathShiftGroup then
    setInfo p (mathShiftToken + '$')
    printChar '$'
  else if group == mathLeftGroup then
    setInfo p (csTokenFlag + frozenRight)
    let period ← getAvail
    setLink p period
    setInfo period (otherToken + '.')
    printEsc "right."
  else
    setInfo p (rightBraceToken + '}')
    printChar '}'

/-- §1064. Ends the current group, because the current token cannot appear in it. -/
def offSave : Proc Unit := proc do
  if (← curGroup.get) == bottomLevel then
    printErr "Extra "
    printCmdChr (← curCmd.get) (← curChr.get)
    help #["Things are pretty mixed up, but I think the worst is over."]
    error
  else
    backInput
    let p ← getAvail
    setLink (← tempHead) p
    printErr "Missing "
    matchGroup p
    print " inserted"
    insList p
    help #["I've inserted something that you may have forgotten.",
      "(See the <inserted text> above.)",
      "With luck, this will get me unwedged. But if you",
      "really didn't forget anything, try typing `2' now; then",
      "my insertion and my current dilemma will both disappear."]
    error

end Tex.Engine
