import Tex.PdfTeX.MarginKerns

/-!
# Making the lines of a paragraph (§876–§890)

After the breakpoints have been chosen, `postLineBreak` cuts the list at `tempHead` there and appends the lines to the
enclosing vertical list.
-/

namespace Tex.Engine

/-- §878. Reverses the links from the passive node `q` back to the start of the paragraph, and returns the first one.
After that, `prevBreak` leads to the next breakpoint. -/
private partial def reverseBreaks (q next : Pointer) : Proc Pointer := proc do
  if q == null then return next
  let previous ← prevBreak q
  setPrevBreak q next
  reverseBreaks previous q

/-- Notes in `lrSave` what the math node `p` starts or ends, if text directions may be mixed. An end that nothing has
started does not count. -/
private def noteDirection (p : Pointer) : Proc Unit := proc do
  if ← mixesDirections then
    let stack ← lrSave.get
    let kind ← subtype p
    if !odd kind then lrSave.set (← pushEnd stack (endOf kind))
    else if stack != null then
      if ← matchesTop stack p then lrSave.set (← popEnd stack)

/-- §879. Drops nodes from the beginning of the next line, up to the next breakpoint `stop` or a node that stays. -/
private partial def pruneLine (stop : Pointer) : Proc Unit := proc do go (← tempHead)
where
  go (r : Pointer) : Proc Unit := proc do
    let q ← link r
    let isEnd ← if q == stop then pure true else staysAfterBreak q
    if isEnd then
      if r != (← tempHead) then
        setLink r null
        flushNodeList (← link (← tempHead))
        setLink (← tempHead) q
    else
      if (← type q) == mathNode then noteDirection q
      go q

/-- §883. Destroys the text that the discretionary `q` replaces, and returns the node after it. -/
private def destroyReplacedText (q : Pointer) : Proc Pointer := proc do
  let t ← replaceCount q
  if t == 0 then return ← link q
  let mut s := q
  for _ in upTo 1 t do s := ← link s
  let r ← link s
  setLink s null
  flushNodeList (← link q)
  setReplaceCount q 0
  return r

/-- §882–§885. Makes the break at the discretionary `q` compulsory, and returns the last node before the break. -/
private def makeCompulsory (q : Pointer) : Proc Pointer := proc do
  let mut r ← destroyReplacedText q
  let post ← postBreak q
  if post != null then
    setLink (← lastNode post) r
    r := post
    setPostBreak q null
  let mut last := q
  let pre ← preBreak q
  if pre != null then
    setLink q pre
    last := ← lastNode pre
    setPreBreak q null
  setLink last r
  return last

/-- §886. Puts `\rightskip` glue after node `q`, and returns it. -/
private def appendRightSkip (q : Pointer) : Proc Pointer := proc do
  let r ← newParamGlue rightSkip
  setLink r (← link q)
  setLink q r
  return r

/-- §881. Makes the line that breaks at `p` end in `\rightskip` glue, and returns its last node. -/
private def endLine (p : Pointer) : Proc Pointer := proc do
  let protrudes := (← pdfProtrudeChars.get) > 0
  if p == null then
    if protrudes then protrudeRight (← tempHead) (← lastLineFill.get)
    return ← appendRightSkip (← lastNode (← tempHead))
  let t ← type p
  let hasPreBreak ← if t == discNode then pure ((← preBreak p) != null) else pure false
  if protrudes && !hasPreBreak then protrudeRight (← tempHead) p
  if t == glueNode then
    deleteGlueRef (← gluePtr p)
    let glue ← rightSkip.get
    setGluePtr p glue
    setSubtype p (rightSkip.loc - glueBase + 1)
    addGlueRef glue
    return p
  if t == discNode then
    let last ← makeCompulsory p
    let glue ← appendRightSkip last
    if protrudes && hasPreBreak then protrudeHyphen last
    return glue
  if t == mathNode || t == kernNode then setWidth p 0
  if t == mathNode then noteDirection p
  appendRightSkip p

/-- §880. Starts the text directions again at the beginning of a line that went on past the end of the line before, and
notes those that start and end in the line, which breaks at `stop`. -/
private partial def startDirections (stop : Pointer) : Proc Unit := proc do
  let first ← link (← tempHead)
  setLink (← tempHead) (← addStarts first (← lrSave.get))
  noteAll first
where
  addStarts (list stack : Pointer) : Proc Pointer := proc do
    if stack == null then return list
    let p ← newMath 0 (beginOf (← info stack))
    setLink p list
    addStarts p (← link stack)
  noteAll (p : Pointer) : Proc Unit := proc do
    if p != stop then
      if !(← isCharNode p) then
        if (← type p) == mathNode then noteDirection p
      noteAll (← link p)

/-- §880. Ends the text directions that go on in the next line, before the `\rightskip` glue `q` at the end of the line.
-/
private partial def endDirections (q : Pointer) : Proc Unit := proc do
  let stack ← lrSave.get
  if stack != null then addEnds (← nodeBefore (← tempHead)) stack
where
  nodeBefore (p : Pointer) : Proc Pointer := proc do
    let next ← link p
    if next == q then return p
    nodeBefore next
  addEnds (last stack : Pointer) : Proc Unit := proc do
    if stack == null then setLink last q
    else
      let p ← newMath 0 (← info stack)
      setLink last p
      addEnds p (← link stack)

/-- §887. Detaches the line that ends at `q` from the paragraph, and returns it with `\leftskip` glue before it. -/
private def detachLine (q : Pointer) : Proc Pointer := proc do
  let rest ← link q
  setLink q null
  let first ← link (← tempHead)
  setLink (← tempHead) rest
  let first ← if (← pdfProtrudeChars.get) > 0 then protrudeLeft first else pure first
  if (← leftSkip.get) == zeroGlue then return first
  let r ← newParamGlue leftSkip
  setLink r first
  return r

/-- §889. Packs the list `q` into a box for line `l`, and shifts it as the shape of the paragraph demands. -/
private def packLine (q : Pointer) (l : Int32) : Proc Unit := proc do
  let (lineWidth, indent) ←
    if l > (← lastSpecialLine.get) then pure (← secondWidth.get, ← secondIndent.get)
    else
      let shape ← parShapePtr.get
      if shape == null then pure (← firstWidth.get, ← firstIndent.get)
      else pure (← right (shape + 2 * l), ← right (shape + 2 * l - 1))
  adjustTail.set (← adjustHead)
  let line ← hpack q lineWidth exactly (expands := (← pdfAdjustSpacing.get) > 0)
  justBox.set line
  setShiftAmount line indent

/-- Gives line `l` the height and the depth that pdfTeX's parameters want. Those for the first and the last line count more
than those for each line. -/
private def resizeLine (l : Int32) : Proc Unit := proc do
  let line ← justBox.get
  let isFirst := l == (← prevGraf.get) + 1
  let isLast := l + 1 == (← bestLine.get)
  resize (if isFirst then pdfFirstLineHeight else pdfEachLineHeight) pdfEachLineHeight (setHeight line)
  resize (if isLast then pdfLastLineDepth else pdfEachLineDepth) pdfEachLineDepth (setDepth line)
where
  resize (special general : Param) (set : Scaled → TexM Unit) : Proc Unit := proc do
    let ignored ← pdfIgnoredDimen.get
    let size ← special.get
    let size ← if size == ignored then general.get else pure size
    if size != ignored then set size

/-- §888. Appends line `l`, and around it the material from inside it that belongs to the vertical list. -/
private def appendLine (l : Int32) : Proc Unit := proc do
  appendKept preAdjust
  resizeLine l
  appendToVlist (← justBox.get)
  let last ← adjustTail.get
  if (← adjustHead) != last then
    setLink (← tail.get) (← link (← adjustHead))
    tail.set last
  adjustTail.set null

/-- §890. Entry `n` of a list of penalties, whose last entry stands for all that would follow. If there is no list, the
penalty is `single` for `n = 1` and otherwise 0. -/
private def penaltyFor (penalties single : Param) (n : Int32) : Proc Int32 := proc do
  let list ← penalties.get
  if list == null then return ← if n == 1 then single.get else pure 0
  penalty (list + min n (← penalty list))

/-- §890. Appends the penalty for a page break after line `l`, unless it is the last. -/
private def appendLinePenalty (l : Int32) (beforeDisplay isBroken : Bool) : Proc Unit := proc do
  let stop ← bestLine.get
  if l + 1 != stop then
    let mut pen ← if (← interLinePenalties.get) == null then interLinePenalty.get
      else penaltyFor interLinePenalties interLinePenalty l
    pen := pen + (← penaltyFor clubPenalties clubPenalty (l - (← prevGraf.get)))
    pen := pen + (← if beforeDisplay then penaltyFor displayWidowPenalties displayWidowPenalty (stop - l - 1)
      else penaltyFor widowPenalties widowPenalty (stop - l - 1))
    if isBroken then pen := pen + (← brokenPenalty.get)
    if pen != 0 then tailAppend (← newPenalty pen)

/-- §877. Breaks the paragraph at the chosen breakpoints and appends its lines, with the penalties between them. -/
partial def postLineBreak (beforeDisplay : Bool) : Proc Unit := proc do
  let first ← reverseBreaks (← breakNode (← bestBet.get)) null
  let stop ← makeLines first ((← prevGraf.get) + 1)
  if stop != (← bestLine.get) || (← link (← tempHead)) != null then confusion "line breaking"
  prevGraf.set ((← bestLine.get) - 1)
where
  /-- §880. Makes line `l`, which ends at the passive node `p`, and those after it; returns the number after the last.
  -/
  makeLines (p : Pointer) (l : Int32) : Proc Int32 := proc do
    let stop ← curBreak p
    let isBroken := stop != null && (← type stop) == discNode
    let startsNext := isBroken && (← postBreak stop) != null
    let isMixed ← mixesDirections
    if isMixed then startDirections stop
    let last ← endLine stop
    if isMixed then endDirections last
    packLine (← detachLine last) l
    appendLine l
    appendLinePenalty l beforeDisplay isBroken
    let next ← prevBreak p
    if next == null then return l + 1
    if !startsNext then pruneLine (← curBreak next)
    makeLines next (l + 1)

end Tex.Engine
