import Tex.Engine.Formulas
import Tex.Engine.MathLists
import Tex.ETeX.Displays

/-!
# Entering and leaving math mode (§1137–§1149, §1193–§1207)

A formula in the text becomes part of the current hlist. A display interrupts its paragraph: TeX breaks what there is of
the paragraph into lines, puts the display below them in the enclosing vertical list, and then resumes the paragraph.
-/

namespace Tex.Engine

/-! ## Entering math mode (§1138–§1149) -/

/-- §1139. Goes into ordinary math mode. -/
private def beginMath : Proc Unit := proc do
  pushMath mathShiftGroup
  eqWordDefine curFam.loc (-1)
  if (← everyMath.get) != null then beginTokenList (← everyMath.get) everyMathText

/-- §1147. What a node adds to the length of a line. -/
private structure Extent where
  /-- The natural width of the node. -/
  d : Scaled
  /-- Whether the node can be seen, unlike blank space. -/
  isVisible : Bool := false
  /-- Whether the node is glue that was stretched or shrunk. -/
  isSet : Bool := false

/-- §1147. The extent of the character in the word `p`. -/
private def characterExtent (p : Pointer) : TexM Extent := do
  let f ← font p
  return { d := ← charWidth f (← charInfo f (← character p)), isVisible := true }

/-- §1148. The extent of the glue `p` in the last line of the paragraph; leaders are visible. -/
private def glueExtent (p : Pointer) : TexM Extent := do
  let q ← gluePtr p
  let sign ← glueSign (← justBox.get)
  let order ← glueOrder (← justBox.get)
  let isSet ←
    if sign == stretching then pure (order == (← stretchOrder q) && (← stretch q) != 0)
    else if sign == shrinking then pure (order == (← shrinkOrder q) && (← shrink q) != 0)
    else pure false
  return { d := ← width q, isVisible := (← subtype p) >= aLeaders, isSet }

/-- §1147, §1361. The extent of node `p` in the last line of the paragraph. XeTeX's words and pictures are visible, unlike the
images and forms of pdfTeX. -/
private def nodeExtent (p : Pointer) : TexM Extent := do
  if ← isCharNode p then return ← characterExtent p
  let t ← type p
  if t == hlistNode || t == vlistNode || t == ruleNode then return { d := ← width p, isVisible := true }
  else if t == ligatureNode then characterExtent (ligChar p)
  else if t == kernNode || t == marginKernNode then return { d := ← width p }
  else if ← isSizedWhatsit p then return { d := ← width p, isVisible := (← subtype p) > parTokenNameCode }
  else if t == glueNode then glueExtent p
  else if t == edgeNode then
    curDir.set (← subtype p)
    return { d := ← width p }
  else return { d := 0 }

/-- §1146. How far to the right the last line of the paragraph extends without the blank space at its end, plus two ems.
It is `maxDimen` if that depends on glue that was stretched or shrunk, and `-maxDimen` if there is only blank space. If
the line ends with text from right to left, as `isReversed` says, this is about its mirror image. -/
private partial def lastLineExtent (isReversed : Bool) : Proc Scaled := proc do
  let line ← justBox.get
  let start ← tempHead
  let shift ← shiftAmount line
  let (p, shift) ←
    if !isReversed then do
      setLink start null
      pure (← listPtr line, shift)
    else do
      let p ← newMath 0 beginLCode
      setLink start p
      copyExtents (← listPtr line) p (← newMath 0 endLCode)
      curDir.set rightToLeft
      pure (p, -shift - (← width line))
  if ← mixesDirections then lrPtr.set (← pushEnd (← lrPtr.get) before)
  let w ← measure p (shift + 2 * (← quad (← curFont.get))) (-maxDimen)
  let w ← if ← mixesDirections then checkDirections w else pure w
  curDir.set leftToRight
  flushNodeList (← link start)
  return w
where
  /-- §1146. Goes on with node `p`; `v` is the extent of what comes before it, and `w` that of the visible part. -/
  measure (p : Pointer) (v w : Scaled) : Proc Scaled := proc do
    if p == null then return w
    let isMath ← if ← isCharNode p then pure false else pure ((← type p) == mathNode)
    if isMath then
      let d ← width p
      let some p ← passDirection p | return maxDimen
      measure (← link p) (if v < maxDimen then v + d else v) w
    else
      let { d, isVisible, isSet } ← nodeExtent p
      if isSet || v >= maxDimen then
        if isVisible then return maxDimen
        measure (← link p) maxDimen w
      else measure (← link p) (v + d) (if isVisible then v + d else w)
  /-- Empties the stack of text directions. The extent `w` is of no use if a direction ended that had not started. -/
  checkDirections (w : Scaled) : Proc Scaled := proc do
    while (← lrPtr.get) != null do lrPtr.set (← popEnd (← lrPtr.get))
    if (← lrProblems.get) == 0 then return w
    lrProblems.set 0
    return maxDimen

/-- §1149. The length and the indentation of the line that a display goes on. A display counts as three lines, and this
is the second. -/
private def displayLine : TexM (Scaled × Scaled) := do
  let n := (← prevGraf.get) + 2
  let shape ← parShapePtr.get
  if shape != null then
    let p := shape + 2 * min n (← info shape)
    return (← right p, ← right (p - 1))
  let indent ← hangIndent.get
  let after ← hangAfter.get
  if indent != 0 && (after >= 0 && n > after || n - 1 < -after) then
    return ((← hsize.get) - abs indent, max indent 0)
  return (← hsize.get, 0)

/-- §1145. Goes into display math mode. -/
private def beginDisplay : Proc Unit := proc do
  let isExtended ← eTeXMode.get
  let (w, direction, prototype) ←
    if (← head.get) == (← tail.get) then do
      popNest
      pure (-maxDimen, ← directionBefore, null)
    else do
      lineBreak true
      let prototype ← if isExtended then displayPrototype else pure null
      let direction ← directionBefore
      pure (← lastLineExtent (direction < 0), direction, prototype)
  let (l, s) ← displayLine
  pushMath mathShiftGroup
  mode.set mmode
  eqWordDefine curFam.loc (-1)
  eqWordDefine preDisplaySize.loc w
  lrBox.set prototype
  if isExtended then eqWordDefine preDisplayDirection.loc direction
  eqWordDefine displayWidth.loc l
  eqWordDefine displayIndent.loc s
  if (← everyDisplay.get) != null then beginTokenList (← everyDisplay.get) everyDisplayText
  if (← nestPtr.get) == 1 then buildPage

/-- §1138. Carries out a `$` in horizontal mode. The token after it is not expanded, since it could be `\ifmmode`. -/
def initMath : Proc Unit := proc do
  getToken
  if (← curCmd.get) == mathShiftCmd && (← mode.get) > 0 then beginDisplay
  else
    backInput
    beginMath

/-- §1142. Starts the equation number of a display, and saves which side it goes on. -/
def startEqNo : Proc Unit := proc do
  setSaved 0 (← curChr.get)
  savePtr.incr
  beginMath

/-- §1140. Carries out `\eqno` or `\leqno`. -/
def eqNo : Proc Unit := proc do
  if ← privileged then
    if (← curGroup.get) == mathShiftGroup then startEqNo else offSave

/-! ## Finishing a display (§1197–§1207) -/

/-- §1197. Checks that a second `$` follows the one that ends a display. -/
private def checkSecondDollar : Proc Unit := proc do
  getXToken
  if (← curCmd.get) != mathShiftCmd then
    printErr "Display math should end with $$"
    help #["The `$' that I just saw supposedly matches a previous `$$'.",
      "So I shall assume that you typed `$$' both times."]
    backError

/-- §1200. Resumes the paragraph that a display interrupted. -/
def resumeAfterDisplay : Proc Unit := proc do
  if (← curGroup.get) != mathShiftGroup then confusion "display"
  unsave
  prevGraf.modify (· + 3)
  pushNest
  mode.set hmode
  spaceFactor.set 1000
  setCurLang
  let lang ← curLang.get
  clang.set lang
  prevGraf.set ((normMin (← leftHyphenMin.get) * 0x40 + normMin (← rightHyphenMin.get)) * 0x10000 + lang)
  scanOptionalSpace
  if (← nestPtr.get) == 1 then buildPage

/-- §1206, §1207. Finishes a display that is an `\halign`. The list of its rows goes from `p` to `q`, and `\prevdepth`
was `depth` at their end. -/
def finishDisplayedAlignment (p q : Pointer) (depth : Scaled) : Proc Unit := proc do
  doAssignments
  if (← curCmd.get) != mathShiftCmd then
    printErr "Missing $$ inserted"
    help #["Displays can use special alignments (like \\eqalignno)",
      "only if nothing but the alignment itself is between $$'s."]
    backError
  else checkSecondDollar
  flushNodeList (← lrBox.get)
  popNest
  tailAppend (← newPenalty (← preDisplayPenalty.get))
  tailAppend (← newParamGlue aboveDisplaySkip)
  setLink (← tail.get) p
  if p != null then tail.set q
  tailAppend (← newPenalty (← postDisplayPenalty.get))
  tailAppend (← newParamGlue belowDisplaySkip)
  prevDepth.set depth
  resumeAfterDisplay

/-- §1201. Packs the display `p` again, because its box `b` is too wide for a line of width `z` that has `q` to spare.
If the equation number, of width `e`, still does not fit, it goes on a line of its own. Returns the new box, and `e` or
0 accordingly. -/
private def squeeze (b p : Pointer) (z e q : Scaled) : TexM (Pointer × Scaled) := do
  let w ← width b
  let hasInfiniteShrink :=
    (← totalShrink.get fil) != 0 || (← totalShrink.get fill) != 0 || (← totalShrink.get filll) != 0
  if e != 0 && (w - (← totalShrink.get normal) + q <= z || hasInfiniteShrink) then
    freeNode b boxNodeSize
    return (← hpack p (z - q) exactly, e)
  if w <= z then return (b, 0)
  freeNode b boxNodeSize
  return (← hpack p z exactly, 0)

/-- §1202. How far to indent the display `p`, of width `w`, in a line of width `z` with an equation number of width
`e`. -/
private def displacement (p : Pointer) (w z e : Scaled) : Proc Scaled := proc do
  let d := half (z - w)
  if e <= 0 || d >= 2 * e then return d
  if p != null then
    if !(← isCharNode p) then
      if (← type p) == glueNode then return 0
  return half (z - w - e)

/-- §1203–§1205. Appends the box `b` with a display to the vertical list, `d` from the side where the text starts, along
with the glue and the penalties around it. The box `a` with the equation number, unless it is null, goes on that side if
`l` says so. It has width `e`, or goes on a line of its own if that is 0. The list of adjustments that ends at `t` comes
last. The lines are like the `prototype` unless that is null. -/
private def appendDisplay (prototype b a : Pointer) (l : Bool) (d e : Scaled) (t : Pointer) : Proc Unit := proc do
  let z ← displayWidth.get
  let indent ← displayIndent.get
  let s := if (← preDisplayDirection.get) < 0 then -indent - z else indent
  tailAppend (← newPenalty (← preDisplayPenalty.get))
  let isShort := !l && d + s > (← preDisplaySize.get)
  if l && e == 0 then
    appendDisplayLine prototype a 0
    tailAppend (← newPenalty infPenalty)
  else tailAppend (← newParamGlue (if isShort then aboveDisplayShortSkip else aboveDisplaySkip))
  if e == 0 then appendDisplayLine prototype b d
  else
    let r ← newKern (z - (← width b) - e - d)
    let (first, second) := if l then (a, b) else (b, a)
    setLink first r
    setLink r second
    appendDisplayLine prototype (← hpack first 0 additional) (if l then 0 else d)
  let isNumberBelow := a != null && e == 0 && !l
  if isNumberBelow then
    tailAppend (← newPenalty infPenalty)
    appendDisplayLine prototype a (z - (← width a))
  if t != (← adjustHead) then
    setLink (← tail.get) (← link (← adjustHead))
    tail.set t
  appendKept preAdjust
  tailAppend (← newPenalty (← postDisplayPenalty.get))
  if !isNumberBelow then tailAppend (← newParamGlue (if isShort then belowDisplayShortSkip else belowDisplaySkip))

/-- §1199. Finishes the display with mlist `p`. The box `a` holds its equation number, which goes on the left if `l`
says so, or is null; `danger` says that the fonts for the display are missing. -/
private def finishDisplay (prototype p a : Pointer) (l danger : Bool) : Proc Unit := proc do
  curMlist.set p
  curStyle.set displayStyle
  mlistPenalties.set false
  mlistToHlist
  adjustTail.set (← adjustHead)
  let b ← hpack (← link (← tempHead)) 0 additional
  let p ← listPtr b
  let t ← adjustTail.get
  adjustTail.set null
  let z ← displayWidth.get
  let hasNumber := a != null && !danger
  let e ← if hasNumber then width a else pure 0
  let q ← if hasNumber then pure (e + (← mathQuad textSize)) else pure 0
  let (b, e) ← if (← width b) + q > z then squeeze b p z e q else pure (b, e)
  setSubtype b dlist
  appendDisplay prototype b a l (← displacement p (← width b) z e) e t
  flushNodeList prototype
  resumeAfterDisplay

/-! ## Leaving math mode (§1193–§1196) -/

/-- §1195. Whether a font for math symbols or extensions lacks parameters. If so, complains and throws the current mlist
away. -/
private def lacksMathFonts : Proc Bool := proc do
  if ← isDeficient 2 totalMathsyParams then deleteFormula "2" "symbol"
  else if ← isDeficient 3 totalMathexParams then deleteFormula "3" "extension"
  else return false
where
  /-- §1195. Whether a font in family `n` has fewer than `total` parameters. -/
  isDeficient (n total : Int32) : Proc Bool := proc do
    for size in [textSize, scriptSize, scriptScriptSize] do
      if (← fontParams.get (← famFnt (n + size))) < total then return true
    return false
  /-- §1195. Complains about the fonts in family `n`, and returns `true`. -/
  deleteFormula (n kind : String) : Proc Bool := proc do
    printErr s!"Math formula deleted: Insufficient {kind} fonts"
    help #[s!"Sorry, but I can't typeset math unless \\textfont {n}",
      s!"and \\scriptfont {n} and \\scriptscriptfont {n} have all",
      s!"the \\fontdimen values needed in math {kind} fonts."]
    error
    flushMath
    return true

/-- §1196. Puts the formula with mlist `p` into the text. -/
private def finishMath (p : Pointer) : Proc Unit := proc do
  tailAppend (← newMath (← mathSurround.get) before)
  curMlist.set p
  curStyle.set textStyle
  mlistPenalties.set ((← mode.get) > 0)
  mlistToHlist
  let q ← tail.get
  setLink q (← link (← tempHead))
  tail.set (← lastInList q)
  tailAppend (← newMath (← mathSurround.get) after)
  spaceFactor.set 1000
  unsave

/-- §1194. Ends the equation number with mlist `p`. Returns a box with it, and whether it goes on the left. -/
private def finishEqNo (p : Pointer) : TexM (Pointer × Bool) := do
  checkSecondDollar
  curMlist.set p
  curStyle.set textStyle
  mlistPenalties.set false
  mlistToHlist
  let a ← hpack (← link (← tempHead)) 0 additional
  setSubtype a dlist
  unsave
  savePtr.decr
  return (a, (← saved 0) == 1)

/-- §1194. Ends a formula in the text, a display or an equation number, and with that also its display. -/
def afterMath : Proc Unit := proc do
  let prototype ← lrBox.get
  let danger ← lacksMathFonts
  let m ← mode.get
  let p ← finMlist null
  if (← mode.get) == -m then
    let (a, l) ← finishEqNo p
    let prototype ← lrBox.get
    let danger ← lacksMathFonts
    let p ← finMlist null
    finishDisplay prototype p a l danger
  else if m < 0 then finishMath p
  else
    checkSecondDollar
    finishDisplay prototype p null false danger

/-- §1193. Carries out a `$` in math mode. -/
def mathShift : Proc Unit := proc do
  if (← curGroup.get) == mathShiftGroup then afterMath else offSave

end Tex.Engine
