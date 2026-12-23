import Tex.Engine.Noads

/-!
# Building math lists (§1136, §1150–§1192)

In math mode the current list is an mlist. Each of its fields can hold a formula of its own, which TeX builds on a new
level of the semantic nest and of the save stack. When a command like `\over` splits a formula, the part before it
waits in `incompleatNoad` until the formula ends.
-/

namespace Tex.Engine

/-- §1136. Starts a formula inside the current one, in a group with code `c`. -/
def pushMath (c : Int32) : Proc Unit := proc do
  pushNest
  mode.set (-mmode)
  incompleatNoad.set null
  newSaveLevel c

/-! ## Single characters (§1151–§1155) -/

/-- §1151. Makes field `a` hold the character with math code `c`, which is in family `\fam` if its class is variable. -/
private def setMathField (a : Pointer) (c : Int32) : Proc Unit := proc do
  let current ← curFam.get
  let isCurrent := mathClass c == varClass && current >= 0 && current < (← familyCount)
  setMathCodeIn a (packMathCode 0 (if isCurrent then current else mathFamily c) (mathChr c))
  setMathType a mathChar
  notePlace a

/-- §1152. Puts back what `curChr` means as an active character. -/
private def treatAsActive : Proc Unit := proc do
  let cs := (← curChr.get) + activeBase
  curCs.set cs
  curCmd.set (← eqType cs)
  curChr.set (← equiv cs)
  xToken
  backInput

/-- §1155. Appends a noad for the character with math code `c`. -/
def setMathChar (c : Int32) : Proc Unit := proc do
  if mathChr c == activeMathCode then treatAsActive
  else
    let p ← newNoad
    setMathField (nucleus p) c
    setType p (if mathClass c == varClass then ordNoad else ordNoad + mathClass c)
    tailAppend p

/-- §1151, §1154. The math code that a `mathCharNumCmd`, `delimNumCmd`, `mathGivenCmd` or `xeTeXMathGivenCmd` stands for. For
a delimiter, it is that of its smallest variant. -/
private def scanMathCode (cmd : Int32) : Proc Int32 := proc do
  let chr ← curChr.get
  if cmd == xeTeXMathGivenCmd then return chr
  if cmd == mathGivenCmd then return mathCodeOf chr
  if chr == 0 then
    if cmd == mathCharNumCmd then
      scanFifteenBitInt
      return mathCodeOf (← curVal.get)
    scanTwentySevenBitInt
    return mathCodeOf ((← curVal.get) / 0x1000)
  if cmd == mathCharNumCmd && chr == 1 then scanMathCodeNum else scanMathParts
  curVal.get

/-- §1154. Appends the character that the current command stands for, which can be a `letterCmd`, `otherCharCmd`,
`charGivenCmd` or `charNumCmd`, or one that `scanMathCode` knows. -/
def mathCharacter : Proc Unit := proc do
  let cmd ← curCmd.get
  if cmd == mathGivenCmd || cmd == xeTeXMathGivenCmd || cmd == mathCharNumCmd || cmd == delimNumCmd then
    setMathChar (← scanMathCode cmd)
  else
    if cmd == charNumCmd then
      scanCharNum
      curChr.set (← curVal.get)
    setMathChar (← mathCode (← curChr.get))

/-! ## Fields and delimiters (§1150, §1151, §1153, §1160, §1161) -/

/-- §1151. Reads what field `p` is to hold: a character, or a formula in braces that `finMathGroup` will put there. -/
partial def scanMath (p : Pointer) : Proc Unit := proc do
  getNonBlankNonRelax
  dispatch
where
  /-- §1151. Decides what the current token starts. -/
  dispatch : Proc Unit := proc do
    let cmd ← curCmd.get
    if cmd == letterCmd || cmd == otherCharCmd || cmd == charGivenCmd then
      let c ← mathCode (← curChr.get)
      if mathChr c == activeMathCode then
        treatAsActive
        scanMath p
      else setMathField p c
    else if cmd == charNumCmd then
      scanCharNum
      curChr.set (← curVal.get)
      curCmd.set charGivenCmd
      dispatch
    else if cmd == mathGivenCmd || cmd == xeTeXMathGivenCmd || cmd == mathCharNumCmd || cmd == delimNumCmd then
      setMathField p (← scanMathCode cmd)
    else subformula
  /-- §1153. Starts a formula in braces, and saves `p` until it ends. -/
  subformula : Proc Unit := proc do
    backInput
    scanLeftBrace
    setSaved 0 p
    savePtr.incr
    pushMath mathGroup

/-- §1150. Starts a formula in braces that stands by itself. -/
def mathLeftBrace : Proc Unit := proc do
  tailAppend (← newNoad)
  backInput
  scanMath (nucleus (← tail.get))

/-- §1161. Complains that there is no delimiter where one must be. -/
private def missingDelimiter : Proc Unit := proc do
  printErr "Missing delimiter (. inserted)"
  help #["I was expecting to see something like `(' or `\\{' or",
    "`\\}' here. If you typed, e.g., `{' instead of `\\{', you",
    "should probably delete the `{' by typing `1' now, so that",
    "braces don't get unbalanced. Otherwise just proceed.",
    "Acceptable delimiters are characters whose \\delcode is",
    "nonnegative, or you can use `\\delimiter <delimiter code>'."]
  backError
  curVal.set 0

/-- §1160. Reads the delimiter code after `\radical` or `\delimiter`, or after one of these with a `U` before it. The class
that comes after `\Udelimiter` makes no difference. -/
private def scanDelimiterCode : Proc Unit := proc do
  if (← curChr.get) == 0 then scanTwentySevenBitInt
  else if (← curCmd.get) == radicalCmd then scanDelimiterParts
  else
    scanMathParts
    curVal.modify fun code => extendedDelCode + mathFamily code * charLimit + mathChr code

/-- §1160. Reads a delimiter into word `p`, or just its code if `r` says that it follows `\radical`. A code that has room for
all of Unicode has no larger variant, because fonts for that know their own. -/
def scanDelimiter (p : Pointer) (r : Bool) : Proc Unit := proc do
  if r then scanDelimiterCode
  else
    getNonBlankNonRelax
    let cmd ← curCmd.get
    if cmd == letterCmd || cmd == otherCharCmd then curVal.set (← delCode (← curChr.get))
    else if cmd == delimNumCmd then scanDelimiterCode
    else curVal.set (-1)
  if (← curVal.get) < 0 then missingDelimiter
  let c ← curVal.get
  if c >= extendedDelCode then
    setSmallVariant p (packMathCode 0 (c / charLimit % 256) (c % charLimit))
    setLargeVariant p 0
  else
    setSmallVariant p (packMathCode 0 (c / 0x100000 % 16) (c / 0x1000 % 256))
    setLargeVariant p (packMathCode 0 (c / 256 % 16) (c % 256))
  notePlace p

/-! ## Noads with one field to fill in (§1158–§1168) -/

/-- §1158. Appends a noad of the type that the current command gives, and reads its nucleus. -/
def mathComp : Proc Unit := proc do
  let p ← newNoad
  tailAppend p
  setType p (← curChr.get)
  scanMath (nucleus p)

/-- §1159. Carries out `\limits`, `\nolimits` or `\displaylimits`. -/
def mathLimitSwitch : Proc Unit := proc do
  let p ← tail.get
  if (← head.get) != p then
    if (← type p) == opNoad then
      setSubtype p (← curChr.get)
      return
  printErr "Limit controls must follow a math operator"
  help #["I'm ignoring this misplaced \\limits or \\nolimits command."]
  error

/-- §1163. Carries out `\radical`. -/
def mathRadical : Proc Unit := proc do
  let p ← getNode radicalNoadSize
  tailAppend p
  setKind p radicalNoad normal
  setEmptyFields p
  scanDelimiter (leftDelimiter p) true
  scanMath (nucleus p)

/-- §1165, §1166. Carries out `\mathaccent`, or `\accent` as if it were that. -/
def mathAc : Proc Unit := proc do
  if (← curCmd.get) == accentCmd then
    printErr "Please use "
    printEsc "mathaccent"
    print " for accents in math mode"
    help #["I'm changing \\accent to \\mathaccent here; wish me luck.",
      "(Accents are not the same in formulas as they are in text.)"]
    error
  let p ← getNode accentNoadSize
  tailAppend p
  setKind p accentNoad normal
  setEmptyFields p
  if (← curChr.get) == 0 then
    scanFifteenBitInt
    setMathField (accentChr p) (mathCodeOf (← curVal.get))
  else
    if ← scanKeyword "bottom" then setSubtype p bottomAccent
    if ← scanKeyword "fixed" then setSubtype p ((← subtype p) + fixedAccent)
    scanMathParts
    setMathField (accentChr p) (← curVal.get)
  scanMath (nucleus p)

/-- §1167. Carries out `\vcenter`: starts its box. -/
def vcenter : Proc Unit := proc do
  scanSpec vcenterGroup false
  normalParagraph
  pushNest
  mode.set (-vmode)
  prevDepth.set (← pdfIgnoredDimen.get)
  if (← everyVbox.get) != null then beginTokenList (← everyVbox.get) everyVboxText

/-- §1168. Ends the box of a `\vcenter`. -/
def finVcenter : Proc Unit := proc do
  endGraf
  unsave
  savePtr.modify (· - 2)
  let p ← vpack (← link (← head.get)) (← saved 1) (← saved 0)
  popNest
  let noad ← newNoad
  tailAppend noad
  setType noad vcenterNoad
  setField (nucleus noad) subBox p

/-! ## Styles and choices (§1171–§1174) -/

/-- §1171. Carries out `\displaystyle`, `\textstyle`, `\scriptstyle` or `\scriptscriptstyle`. -/
def mathStyle : Proc Unit := proc do tailAppend (← newStyle (← curChr.get))

/-- §1171. Carries out `\nonscript`. -/
def nonScript : Proc Unit := proc do
  let p ← newGlue zeroGlue
  tailAppend p
  setSubtype p condMathGlue

/-- §1172. Carries out `\mathchoice`: starts the first of its four formulas. -/
def appendChoices : Proc Unit := proc do
  tailAppend (← newChoice)
  savePtr.incr
  setSaved (-1) 0
  pushMath mathChoiceGroup
  scanLeftBrace

/-! ## Subscripts and superscripts (§1175–§1177) -/

/-- §1176, §1177. Reads a subscript or a superscript of the last noad, or of a new one if that cannot have it. -/
def subSup : Proc Unit := proc do
  let cmd ← curCmd.get
  let script (noad : Pointer) : Pointer := supscr noad + cmd - supMarkCmd
  let p ← tail.get
  let isAllowed ← if p != (← head.get) then scriptsAllowed p else pure false
  let t ← if isAllowed then mathType (script p) else pure empty
  if isAllowed && t == empty then scanMath (script p)
  else
    let p ← newNoad
    tailAppend p
    if t != empty then
      if cmd == supMarkCmd then
        printErr "Double superscript"
        help #["I treat `x^1^2' essentially like `x^1{}^2'."]
      else
        printErr "Double subscript"
        help #["I treat `x_1_2' essentially like `x_1{}_2'."]
      error
    scanMath (script p)

/-! ## Fractions (§1181–§1185) -/

/-- §1183. Complains about a second `\over` or the like in a formula, after reading what belongs to it. -/
private def ambiguousFraction (c : Int32) : Proc Unit := proc do
  if c >= delimitedCode then
    scanDelimiter (← garbage) false
    scanDelimiter (← garbage) false
  if c % delimitedCode == aboveCode then scanNormalDimen
  printErr "Ambiguous; you need another { and }"
  help #["I'm ignoring this fraction specification, since I don't",
    "know whether a construction like `x \\over y \\over z'",
    "means `{x \\over y} \\over z' or `x \\over {y \\over z}'."]
  error

/-- §1181, §1182. Carries out `\over` and its relatives: the formula so far becomes a numerator. -/
def mathFraction : Proc Unit := proc do
  let c ← curChr.get
  if (← incompleatNoad.get) != null then ambiguousFraction c
  else
    let p ← getNode fractionNoadSize
    incompleatNoad.set p
    setKind p fractionNoad normal
    setField (numerator p) subMlist (← link (← head.get))
    setField (denominator p) empty null
    for delimiter in [leftDelimiter p, rightDelimiter p] do
      setSmallVariant delimiter 0
      setLargeVariant delimiter 0
    setLink (← head.get) null
    tail.set (← head.get)
    if c >= delimitedCode then
      scanDelimiter (leftDelimiter p) false
      scanDelimiter (rightDelimiter p) false
    let kind := c % delimitedCode
    if kind == aboveCode then
      scanNormalDimen
      setThickness p (← curVal.get)
    else setThickness p (if kind == overCode then defaultCode else 0)

/-! ## Ends of formulas (§1173, §1174, §1184–§1192) -/

/-- The latest `\left` or `\middle` of the current formula, on the level of the nest that it started. -/
abbrev delimPtr : Global := eTeXAux

/-- §1184, §1185. Ends the current formula, and returns its mlist. If `p` is not null, it is a right noad, and becomes
the last item. -/
def finMlist (p : Pointer) : Proc Pointer := proc do
  let fraction ← incompleatNoad.get
  let q ←
    if fraction == null then do
      setLink (← tail.get) p
      link (← head.get)
    else do
      setField (denominator fraction) subMlist (← link (← head.get))
      if p == null then pure fraction
      else
        let q ← info (numerator fraction)
        let last ← delimPtr.get
        if (← type q) != leftNoad || last == null then confusion "right"
        setInfo (numerator fraction) (← link last)
        setLink last fraction
        setLink fraction p
        pure q
  popNest
  return q

/-- §1174. Ends one of the four formulas of a `\mathchoice`, and starts the next. -/
def buildChoices : Proc Unit := proc do
  unsave
  let p ← finMlist null
  let noad ← tail.get
  let n ← saved (-1)
  if n == 0 then setDisplayMlist noad p
  else if n == 1 then setTextMlist noad p
  else if n == 2 then setScriptMlist noad p
  else
    setScriptScriptMlist noad p
    savePtr.decr
    return
  setSaved (-1) (n + 1)
  pushMath mathChoiceGroup
  scanLeftBrace

/-- §1186, §1187. Ends a formula in braces, and puts it into the field that `scanMath` saved. The braces make no
difference around a single Ord without scripts, nor around an accent that is all there is in an Ord. -/
partial def finMathGroup : Proc Unit := proc do
  unsave
  savePtr.decr
  let a ← saved 0
  setMathType a subMlist
  let p ← finMlist null
  setInfo a p
  if p == null then return
  if (← link p) != null then return
  let t ← type p
  if t == ordNoad then
    if (← mathType (subscr p)) == empty && (← mathType (supscr p)) == empty then
      copyCharacter a (nucleus p)
      freeNode p noadSize
  else if t == accentNoad then
    let last ← tail.get
    if a == nucleus last && (← type last) == ordNoad then
      setLink (← before last (← head.get)) p
      freeNode last noadSize
      tail.set p
where
  /-- §1187. The item before `p` in the list that `q` is in. -/
  before (p q : Pointer) : Proc Pointer := proc do
    let next ← link q
    if next == p then return q
    before p next

/-- §1192. Complains about a `\right` or `\middle` that does not belong to a `\left`. -/
private def extraDelimiter (name : String) : Proc Unit := proc do
  scanDelimiter (← garbage) false
  printErr "Extra "
  printEsc name
  help #[s!"I'm ignoring a \\{name} that had no matching \\left."]
  error

/-- §1191. Carries out `\left`, which starts a formula, `\right`, which ends it, or `\middle`, which ends one part of it
and starts the next. -/
def mathLeftRight : Proc Unit := proc do
  let t ← curChr.get
  let group ← curGroup.get
  if t != leftNoad && group != mathLeftGroup then
    if group == mathShiftGroup then extraDelimiter (if t == middleNoad then "middle" else "right") else offSave
  else
    let p ← newNoad
    setType p t
    scanDelimiter (delimiter p) false
    if t == middleNoad then setKind p rightNoad middleNoad
    let q ←
      if t == leftNoad then pure p
      else do
        let q ← finMlist p
        unsave
        pure q
    if t == rightNoad then
      let noad ← newNoad
      tailAppend noad
      setType noad innerNoad
      setField (nucleus noad) subMlist q
    else
      pushMath mathLeftGroup
      setLink (← head.get) q
      tail.set p
      delimPtr.set p

end Tex.Engine
