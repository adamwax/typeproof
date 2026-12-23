import Tex.Engine.Hyphenate
import Tex.Engine.PostLineBreak
import Tex.Engine.TryBreak

/-!
# Breaking a paragraph into lines (§813–§816, §827, §834, §847–§849, §862–§876)

`lineBreak` goes over the paragraph at most three times, until there is a way to break it. The first pass uses
`\pretolerance`, the second uses `\tolerance` and tries to hyphenate words, and the last adds `\emergencystretch`.
-/

namespace Tex.Engine

/-! ## Getting ready (§816, §827, §847–§849) -/

/-- §816. Moves the current list to `tempHead`, ends it with `\parfillskip` glue in place of a space, and returns to
the enclosing semantic level. -/
private def takeParagraph : Proc Unit := proc do
  setLink (← tempHead) (← link (← head.get))
  let last ← tail.get
  let endsInGlue ← if ← isCharNode last then pure false else pure ((← type last) == glueNode)
  if endsInGlue then
    setType last penaltyNode
    deleteGlueRef (← gluePtr last)
    flushNodeList (← leaderPtr last)
    setPenalty last infPenalty
  else tailAppend (← newPenalty infPenalty)
  let glue ← newParamGlue parFillSkip
  setLink (← tail.get) glue
  lastLineFill.set glue
  let paragraph ← prevGraf.get
  initCurLang.set (paragraph % 0x10000)
  initLHyf.set (paragraph / 0x400000)
  initRHyf.set (paragraph / 0x10000 % 64)
  popNest

/-- §825. Makes sure that a glue parameter cannot shrink without limit, and returns it. -/
private def finiteGlue (param : Param) : Proc Pointer := proc do
  let p ← param.get
  if !(← shrinksInfinitely p) then return p
  let q ← finiteShrink p
  param.set q
  return q

/-- §827. Sets `background` to the size of an empty line. -/
private def setBackground : Proc Unit := proc do
  noShrinkErrorYet.set true
  let q ← finiteGlue leftSkip
  let r ← finiteGlue rightSkip
  background.set 1 ((← width q) + (← width r))
  for k in [2, 3, 4, 5, 7, 8] do background.set k 0
  background.set (2 + (← stretchOrder q)) (← stretch q)
  let stretchability ← stretch r
  background.modify (2 + (← stretchOrder r)) (· + stretchability)
  background.set 6 ((← shrink q) + (← shrink r))
  checkLastLine

/-- §848, §849. Works out the sizes of the lines, and the number after which all lines are equivalent. -/
private def setLineLengths : Proc Unit := proc do
  let shape ← parShapePtr.get
  let full ← hsize.get
  let indent ← hangIndent.get
  if shape != null then
    let n ← info shape
    lastSpecialLine.set (n - 1)
    secondWidth.set (← right (shape + 2 * n))
    secondIndent.set (← right (shape + 2 * n - 1))
  else if indent == 0 then
    lastSpecialLine.set 0
    secondWidth.set full
    secondIndent.set 0
  else
    let lines ← hangAfter.get
    let narrow := full - abs indent
    let margin := if indent >= 0 then indent else 0
    lastSpecialLine.set (abs lines)
    if lines < 0 then
      firstWidth.set narrow
      firstIndent.set margin
      secondWidth.set full
      secondIndent.set 0
    else
      firstWidth.set full
      firstIndent.set 0
      secondWidth.set narrow
      secondIndent.set margin
  easyLine.set (← if (← looseness.get) == 0 then lastSpecialLine.get else pure maxHalfword)

/-! ## A pass over the paragraph (§864–§871) -/

/-- §864. Makes an active node for the beginning of the paragraph. -/
private def startPass : Proc Unit := proc do
  let q ← getNode (← activeSize.get)
  let active ← activeHead
  setKind q unhyphenated decentFit
  setLink q active
  setBreakNode q null
  setLineNumber q ((← prevGraf.get) + 1)
  setTotalDemerits q 0
  if ← doLastLineFit.get then
    setActiveShort q 0
    setActiveGlue q 0
  setLink active q
  doAll fun k => do activeWidth.set k (← background.get k)
  passive.set null
  printedNode.set (← tempHead)
  passNumber.set 0
  fontInShortDisplay.set nullFont
  lastCharacter.set null
  breaksBefore.set 0

/-- §865. Frees the active nodes from `q` on, with the delta nodes between them. -/
private partial def freeActiveNodes (q : Pointer) : Proc Unit := proc do
  if q != (← activeHead) then
    let next ← link q
    freeNode q (← if (← type q) == deltaNode then deltaSize.get else activeSize.get)
    freeActiveNodes next

/-- §865. Frees the passive nodes from `q` on. -/
private partial def freePassiveNodes (q : Pointer) : Proc Unit := proc do
  if q != null then
    let next ← link q
    freeNode q passiveNodeSize
    freePassiveNodes next

/-- §865 -/
private def freeBreakNodes : Proc Unit := proc do
  freeActiveNodes (← link (← activeHead))
  freePassiveNodes (← passive.get)

/-- §866. Makes the lines up to the current place longer by `w`. -/
@[inline] private def addWidth (w : Scaled) : TexM Unit := activeWidth.modify 1 (· + w)

/-- Goes past node `p` in the search for characters that can go into the margin. -/
@[inline] private def notePassed (p : Pointer) : TexM Unit := do
  if ← countsProtrusion.get then noteLastCharacter p

/-- Allows for how much wider and narrower node `p`, which comes after node `before`, can become. -/
@[inline] private def noteExpansion (before p : Pointer) : TexM Unit := do
  if ← countsExpansion.get then countExpansion activeWidth before p

/-- §867. Adds the widths of the characters from `p` on, which come to `total` so far, and returns the last of them. -/
private partial def addCharacters (p : Pointer) (total : Scaled := 0) : Proc Pointer := proc do
  noteExpansion null p
  let total := total + (← characterWidth p)
  let next ← link p
  if ← isCharNode next then addCharacters next total
  else
    notePassed p
    addWidth total
    return p

/-- §868. Whether glue after node `p` is a legal breakpoint. -/
@[inline] private def allowsBreak (p : Pointer) : TexM Bool := do
  if ← isCharNode p then return true
  if ← precedesBreak p then return true
  return (← type p) == kernNode && (← subtype p) != explicit

/-- §868. Adds the size of the glue node `p`. -/
private def addGlue (p : Pointer) : Proc Unit := proc do
  let mut q ← gluePtr p
  if ← shrinksInfinitely q then
    q := ← finiteShrink q
    setGluePtr p q
  addWidth (← width q)
  let y ← stretch q
  let z ← shrink q
  activeWidth.modify (2 + (← stretchOrder q)) (· + y)
  activeWidth.modify 6 (· + z)

/-- §866. Tries to break at the kern or math node `p` if glue follows it, and adds its width. -/
private def kernBreak (autoBreaking : Bool) (p : Pointer) : Proc Unit := proc do
  let next ← link p
  if autoBreaking && !(← isCharNode next) then
    if (← type next) == glueNode then tryBreak 0 unhyphenated
  addWidth (← width p)

/-- §869. Tries to break at the discretionary `p`, and returns the node after the text that it replaces. -/
private def scanDiscretionary (p : Pointer) : Proc Pointer := proc do
  let pre ← preBreak p
  doText fun k => discWidth.set k 0
  countTextList discWidth null pre "disc3"
  if pre == null then tryBreak (← exHyphenPenalty.get) hyphenated
  else
    doText fun k => do
      let w ← discWidth.get k
      activeWidth.modify k (· + w)
    tryBreak (← hyphenPenalty.get) hyphenated
    doText fun k => do
      let w ← discWidth.get k
      activeWidth.modify k (· - w)
  notePassed p
  let mut s := p
  for _ in upTo 1 (← replaceCount p) do
    let next ← link s
    countText activeWidth s next "disc4"
    notePassed next
    s := next
  link s

/-- §866. Goes on from node `p` until the paragraph ends or there are no more active nodes, trying to break wherever
that is legal. Glue is a breakpoint only if `autoBreaking` holds, which it does outside formulas, and if `prevP`, the
node before `p`, is not discardable. -/
private partial def scanParagraph (autoBreaking : Bool) (prevP p : Pointer) : Proc Unit := proc do
  curP.set p
  if p == null then return
  let active ← activeHead
  if (← link active) == active then return
  if ← isCharNode p then
    let last ← addCharacters p
    return ← scanParagraph autoBreaking last (← link last)
  let t ← type p
  if t == glueNode then
    if autoBreaking then
      if ← allowsBreak prevP then tryBreak 0 unhyphenated
    addGlue p
    if autoBreaking && (← secondPass.get) then hyphenateNextWord
  else if t == ligatureNode then
    noteExpansion prevP p
    addWidth (← characterWidth (ligChar p))
  else if t == kernNode then
    noteExpansion prevP p
    if (← subtype p) == explicit then kernBreak autoBreaking p else addWidth (← width p)
  else if t == penaltyNode then tryBreak (← penalty p) unhyphenated
  else if t == mathNode then
    let kind ← subtype p
    let autoBreaking := if kind < lCode then odd kind else autoBreaking
    kernBreak autoBreaking p
    notePassed p
    return ← scanParagraph autoBreaking p (← link p)
  else if t == discNode then return ← scanParagraph autoBreaking p (← scanDiscretionary p)
  else if t == hlistNode || t == vlistNode || t == ruleNode then addWidth (← width p)
  else if t == whatsitNode then
    advPast p
    if ← isSizedWhatsit p then addWidth (← width p)
  else if t != markNode && t != insNode && t != adjustNode then confusion "paragraph"
  notePassed p
  scanParagraph autoBreaking p (← link p)

/-! ## Choosing the breakpoints (§863, §872–§875) -/

/-- §874. Looks for the active node with the fewest demerits from `r` on. -/
private partial def findFewestDemerits (r : Pointer) : Proc Unit := proc do
  if r != (← activeHead) then
    if (← type r) != deltaNode then
      let d ← totalDemerits r
      if d < (← fewestDemerits.get) then
        fewestDemerits.set d
        bestBet.set r
    findFewestDemerits (← link r)

/-- §875. Looks for the active node from `r` on that comes closest to the desired looseness. -/
private partial def findLooseness (r : Pointer) : Proc Unit := proc do
  if r != (← activeHead) then
    if (← type r) != deltaNode then
      let diff := (← lineNumber r) - (← bestLine.get)
      lineDiff.set diff
      let actual ← actualLooseness.get
      let desired ← looseness.get
      let d ← totalDemerits r
      if diff < actual && desired <= diff || diff > actual && desired >= diff then
        bestBet.set r
        actualLooseness.set diff
        fewestDemerits.set d
      else if diff == actual && d < (← fewestDemerits.get) then
        bestBet.set r
        fewestDemerits.set d
    findLooseness (← link r)

/-- §873. Breaks at the end of the paragraph, and returns whether the desired breakpoints have been found. -/
private def tryFinalBreak : Proc Bool := proc do
  tryBreak ejectPenalty hyphenated
  let active ← activeHead
  let first ← link active
  if first == active then return false
  fewestDemerits.set awfulBad
  findFewestDemerits first
  bestLine.set (← lineNumber (← bestBet.get))
  let desired ← looseness.get
  if desired == 0 then return true
  actualLooseness.set 0
  findLooseness first
  bestLine.set (← lineNumber (← bestBet.get))
  if (← actualLooseness.get) == desired then return true
  finalPass.get

/-- §863. Goes over the paragraph until there is a way to break it. -/
private partial def findBreakpoints : Proc Unit := proc do
  let isTraced := (← tracingParagraphs.get) > 0
  let limit ← pretolerance.get
  if limit >= 0 then
    if isTraced then
      beginDiagnostic
      printNl "@firstpass"
    threshold.set limit
    secondPass.set false
    finalPass.set false
  else
    prepareSecondPass
    if isTraced then beginDiagnostic
  makePass isTraced
  if isTraced then
    endDiagnostic true
    normalizeSelector
  if ← doLastLineFit.get then adjustLastLine
where
  prepareSecondPass : Proc Unit := proc do
    threshold.set (← tolerance.get)
    secondPass.set true
    finalPass.set ((← emergencyStretch.get) <= 0)
  makePass (isTraced : Bool) : Proc Unit := proc do
    if (← threshold.get) > infBad then threshold.set infBad
    if ← secondPass.get then initializeHyphenation
    startPass
    let first ← link (← tempHead)
    scanParagraph true first first
    if (← curP.get) == null then
      if ← tryFinalBreak then return
    freeBreakNodes
    if ← secondPass.get then
      if isTraced then printNl "@emergencypass"
      let extra ← emergencyStretch.get
      background.modify 2 (· + extra)
      finalPass.set true
    else
      if isTraced then printNl "@secondpass"
      prepareSecondPass
    makePass isTraced

/-- §815. Breaks the current paragraph, or the part of it before a display, into lines, and appends them to the enclosing
vertical list. -/
def lineBreak (beforeDisplay : Bool) : Proc Unit := proc do
  packBeginLine.set (← modeLine.get)
  takeParagraph
  setBackground
  minimumDemerits.set awfulBad
  for fitClass in upTo veryLooseFit tightFit do minimalDemerits.set fitClass awfulBad
  setLineLengths
  countsProtrusion.set ((← pdfProtrudeChars.get) > 1)
  let expands := (← pdfAdjustSpacing.get) > 1
  countsExpansion.set expands
  deltaSize.set (if expands then deltaNodeSize + 2 else deltaNodeSize)
  for known in [paragraphStep, paragraphStretch, paragraphShrink] do known.set 0
  findBreakpoints
  postLineBreak beforeDisplay
  freeBreakNodes
  packBeginLine.set 0

/-- §1096. Ends the current paragraph, if there is one. -/
def endGraf : Proc Unit := proc do
  if (← mode.get) == hmode then
    if (← head.get) == (← tail.get) then popNest else lineBreak false
    let directions ← lrSave.get
    if directions != null then
      flushList directions
      lrSave.set null
    normalParagraph
    errorCount.set 0

end Tex.Engine
