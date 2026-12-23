import Tex.ETeX.Assignments
import Tex.Engine.Modes
import Tex.Engine.PageBuilder

/-!
# Making boxes, glue and kerns (§1060, §1061, §1074–§1087)

A box's context says what becomes of it: see `boxFlag` in `Codes.lean`.
-/

namespace Tex.Engine

/-- §1060. Appends the glue that the current command asks for. -/
def appendGlue : Proc Unit := proc do
  let s ← curChr.get
  if s == skipCode then scanGlue glueVal
  else if s == mskipCode then scanGlue muVal
  else curVal.set (if s == filCode then filGlue else if s == fillCode then fillGlue else if s == ssCode then ssGlue
    else filNegGlue)
  let spec ← curVal.get
  tailAppend (← newGlue spec)
  if s >= skipCode then
    setGlueRefCount spec ((← glueRefCount spec) - 1)
    if s > skipCode then setSubtype (← tail.get) muGlue

/-- §1061 -/
def appendKern : Proc Unit := proc do
  let s ← curChr.get
  scanDimen (s == muGlue) false false
  let p ← newKern (← curVal.get)
  setSubtype p s
  tailAppend p

/-- §1076. Appends `curBox` to the current list, shifted by `shift`. -/
private def appendBox (shift : Scaled) : Proc Unit := proc do
  let b ← curBox.get
  if b == null then return
  setShiftAmount b shift
  let m ← mode.get
  if abs m == vmode then
    appendKept preAdjust
    appendToVlist b
    let adjustments ← adjustTail.get
    if adjustments != null then
      if (← adjustHead) != adjustments then
        setLink (← tail.get) (← link (← adjustHead))
        tail.set adjustments
      adjustTail.set null
    if m > 0 then buildPage
  else if abs m == hmode then
    spaceFactor.set 1000
    tailAppend b
  else
    let p ← newNoad
    setLink (p + 1) subBox
    setInfo (p + 1) b
    tailAppend p

/-- §1078. Appends leaders of type `kind` that repeat `curBox`. -/
private def appendLeaders (kind : Int32) : Proc Unit := proc do
  getNonBlankNonRelax
  if (← curCmd.get) == if abs (← mode.get) == vmode then vskipCmd else hskipCmd then
    appendGlue
    let p ← tail.get
    setSubtype p kind
    setLeaderPtr p (← curBox.get)
  else
    printErr "Leaders not followed by proper glue"
    help #["You should say `\\leaders <box or rule><hskip or vskip>'.",
      "I found the <box or rule>, but there's no suitable",
      "<hskip or vskip>, so I'm ignoring these leaders."]
    backError
    flushNodeList (← curBox.get)

/-- §1075. Puts `curBox` where its context wants it. -/
def boxEnd (context : Int32) : Proc Unit := proc do
  let b ← curBox.get
  if context < boxFlag then appendBox context
  else if context < globalBoxFlag then defineBox false (context - boxFlag) b
  else if context < shipOutFlag then defineBox true (context - globalBoxFlag) b
  else if b != null then
    if context > shipOutFlag then appendLeaders (context - leaderFlag + aLeaders) else shipOut b

/-- §1081, §1105. Takes `last`, which `effectiveTail` gave, off the current list, together with the nodes for a formula
around it if a line break left it all alone. Returns `false` if `last` belongs to a discretionary. -/
partial def detachTail (last : Pointer) : Proc Bool := proc do go null (← head.get)
where
  go (previous q : Pointer) : Proc Bool := proc do
    let mut p := q
    let mut startsFormula := false
    if !(← isCharNode q) then
      if (← type q) == discNode then
        for _ in upTo 1 (← replaceCount q) do p := ← link p
        if p == last then return false
      else if (← type q) == mathNode then startsFormula := (← subtype q) == beginMCode
    let next ← link p
    if next != last then return ← go p next
    let rest ← link last
    setLink p rest
    setLink last null
    if rest == null then
      if startsFormula then confusion "tail1"
      tail.set p
    else if startsFormula then
      tail.set previous
      setLink previous null
      flushNodeList p
    return true

/-- §1080. Takes the last box off the current list, and returns null if there is none. -/
private def takeLastBox : Proc Pointer := proc do
  let last ← effectiveTail
  if abs (← mode.get) == mmode then
    youCant
    help #["Sorry; this \\lastbox will be void."]
    error
  else if (← mode.get) == vmode && (← head.get) == last then
    youCant
    help #["Sorry...I usually can't take things from the current page.", "This \\lastbox will therefore be void."]
    error
  else if !(← isCharNode last) then
    if (← type last) == hlistNode || (← type last) == vlistNode then
      if ← detachTail last then
        setShiftAmount last 0
        return last
  return null

/-- §1082. Splits a box register as `\vsplit` asks. -/
private def splitBox : Proc Pointer := proc do
  scanRegisterNum
  let n ← curVal.get
  if !(← scanKeyword "to") then
    printErr "Missing `to' inserted"
    help #["I'm working on `\\vsplit<box number> to <dimen>';", "will look for the <dimen> next."]
    error
  scanNormalDimen
  vsplit n (← curVal.get)

/-- §1083. Starts a `\hbox`, `\vbox` or `\vtop` according to whether `k` is `hmode`, `vmode` or 0. -/
private def startBox (context k : Int32) : Proc Unit := proc do
  setSaved 0 context
  if k == hmode then
    let isAdjusted := context < boxFlag && abs (← mode.get) == vmode
    scanSpec (if isAdjusted then adjustedHboxGroup else hboxGroup) true
    pushNest
    mode.set (-hmode)
    spaceFactor.set 1000
    if (← everyHbox.get) != null then beginTokenList (← everyHbox.get) everyHboxText
  else
    scanSpec (if k == vmode then vboxGroup else vtopGroup) true
    normalParagraph
    pushNest
    mode.set (-vmode)
    prevDepth.set (← pdfIgnoredDimen.get)
    if (← everyVbox.get) != null then beginTokenList (← everyVbox.get) everyVboxText

/-- §1079. Carries out a command that makes a box. -/
def beginBox (context : Int32) : Proc Unit := proc do
  let chr ← curChr.get
  if chr >= vtopCode then startBox context (chr - vtopCode)
  else
    if chr == lastBoxCode then curBox.set (← takeLastBox)
    else if chr == vsplitCode then curBox.set (← splitBox)
    else
      scanRegisterNum
      let n ← curVal.get
      let b ← fetchBox n
      if chr == copyCode then curBox.set (← copyNodeList b)
      else
        curBox.set b
        changeBox n null
    boxEnd context

/-- §1084. Reads a box, or for leaders perhaps a rule. -/
def scanBox (context : Int32) : Proc Unit := proc do
  getNonBlankNonRelax
  let cmd ← curCmd.get
  if cmd == makeBoxCmd then beginBox context
  else if context >= leaderFlag && (cmd == hruleCmd || cmd == vruleCmd) then
    curBox.set (← scanRuleSpec)
    boxEnd context
  else
    printErr "A <box> was supposed to be here"
    help #["I was expecting to see \\hbox or \\vbox or \\copy or \\box or",
      "something like that. So you might find something missing in",
      "your output. But keep trying; you can fix this later."]
    backError

/-- §1086, §1087. Ends a box that `startBox` started. -/
def package (isTop : Bool) : Proc Unit := proc do
  let d ← boxMaxDepth.get
  unsave
  savePtr.modify (· - 3)
  let list ← link (← head.get)
  let size ← saved 2
  let how ← saved 1
  if (← mode.get) == -hmode then curBox.set (← hpack list size how)
  else
    let b ← vpackage list size how d
    curBox.set b
    if isTop then
      let p ← listPtr b
      let h ← if p != null then do if (← type p) <= ruleNode then height p else pure 0
        else pure 0
      setDepth b ((← depth b) - h + (← height b))
      setHeight b h
  popNest
  boxEnd (← saved 0)

end Tex.Engine
