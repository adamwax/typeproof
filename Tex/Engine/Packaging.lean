import Tex.ETeX.Directions
import Tex.Engine.Characters
import Tex.PdfTeX.Expansion

/-!
# Packaging (§644–§679)

`hpack` puts a horizontal list into a box, and `vpackage` a vertical one. They measure their lists differently, but
set the glue in the same way and make the same complaints, so that part is shared.
-/

namespace Tex.Engine

/-- §645. Reads the size of a box and its left brace, and saves the group `c`; `threeCodes` keeps `saved 0`. -/
def scanSpec (c : Int32) (threeCodes : Bool) : Proc Unit := proc do
  let s ← saved 0
  let isExact ← scanKeyword "to"
  let hasSize ← if isExact then pure true else scanKeyword "spread"
  if hasSize then scanNormalDimen else curVal.set 0
  if threeCodes then
    setSaved 0 s
    savePtr.incr
  setSaved 0 (if isExact then exactly else additional)
  setSaved 1 (← curVal.get)
  savePtr.modify (· + 2)
  newSaveLevel c
  scanLeftBrace

/-! ## What both kinds of box have in common -/

/-- What sets the reports on an hbox apart from those on a vbox. -/
private structure BoxKind where
  type : Int32
  name : String
  tooLarge : String
  badnessLimit : Param
  fuzz : Param

private def hboxes : BoxKind := ⟨hlistNode, "\\hbox", "pt too wide", hbadness, hfuzz⟩
private def vboxes : BoxKind := ⟨vlistNode, "\\vbox", "pt too high", vbadness, vfuzz⟩

/-- §649, §650, §668. Makes a box for a list that has not been measured. -/
private def startBox (kind : BoxKind) (list : Pointer) : Proc Pointer := proc do
  lastBadness.set 0
  let r ← getNode boxNodeSize
  setKind r kind.type 0
  setShiftAmount r 0
  setListPtr r list
  for o in upTo normal filll do
    totalStretch.set o 0
    totalShrink.set o 0
  return r

/-- §656, §671. Adds what the glue `g` can stretch and shrink to the totals. -/
private def countGlue (g : Pointer) : Proc Unit := proc do
  let stretch ← stretch g
  let shrink ← shrink g
  totalStretch.modify (← stretchOrder g) (· + stretch)
  totalShrink.modify (← shrinkOrder g) (· + shrink)

/-- §659, §665. The highest order of infinity whose total is not zero. -/
private def highestOrder (totals : Table) : Proc Int32 := proc do
  if (← totals.get filll) != 0 then return filll
  if (← totals.get fill) != 0 then return fill
  if (← totals.get fil) != 0 then return fil
  return normal

/-- §663, §675. Completes a report on the box `r`: says where the box was made, and displays it. -/
private def finishReport (kind : BoxKind) (r : Pointer) : Proc Unit := proc do
  let isInOutput ← outputActive.get
  if isInOutput then print ") has occurred while \\output is active"
  else
    let start ← packBeginLine.get
    if start == 0 then print ") detected at line "
    else
      print (if start > 0 then ") in paragraph at lines " else ") in alignment at lines ")
      printInt (abs start)
      print "--"
    printInt (← line.get)
  if kind.type == hlistNode then
    printLn
    fontInShortDisplay.set nullFont
    shortDisplay (← listPtr r)
    printLn
  else if !isInOutput then printLn
  beginDiagnostic
  showBox r
  endDiagnostic true

/-- The last node of the list that goes on from `p`. -/
private partial def lastNode (p : Pointer) : Proc Pointer := proc do
  let next ← link p
  if next == null then return p else lastNode next

/-- §666, §677. Reports that the list in `r` is too large by `excess`, and marks a horizontal one with a rule. -/
private def reportOverfull (kind : BoxKind) (r : Pointer) (excess : Scaled) : Proc Unit := proc do
  let exceedsFuzz := excess > (← kind.fuzz.get)
  if exceedsFuzz || (← kind.badnessLimit.get) < 100 then
    let ruleWidth ← overfullRule.get
    if kind.type == hlistNode && ruleWidth > 0 && exceedsFuzz then
      let rule ← newRule
      setWidth rule ruleWidth
      setLink (← lastNode (← listPtr r)) rule
    printLn
    printNl s!"Overfull {kind.name} ("
    printScaled excess
    print kind.tooLarge
    finishReport kind r

/-- §657–§667, §672–§678. Sets the glue in `r` to make up for `x`, the size of the box less that of its list. -/
private def setGlue (kind : BoxKind) (r : Pointer) (x : Scaled) : Proc Unit := proc do
  if x == 0 then
    setGlueSign r normal
    setGlueOrder r normal
    setGlueSet r 0.0
    return
  let isStretching := x > 0
  let size := abs x
  let totals := if isStretching then totalStretch else totalShrink
  let o ← highestOrder totals
  let total ← totals.get o
  setGlueOrder r o
  if total == 0 then
    setGlueSign r normal
    setGlueSet r 0.0
  else
    setGlueSign r (if isStretching then stretching else shrinking)
    setGlueSet r (size.toFloat / total.toFloat)
  if o == normal && (← listPtr r) != null then
    if !isStretching && total < size then
      lastBadness.set 1000000
      setGlueSet r 1.0
      reportOverfull kind r (size - total)
    else
      let b := badness size total
      lastBadness.set b
      if b > (← kind.badnessLimit.get) then
        printLn
        printNl (if !isStretching then "Tight" else if b > 100 then "Underfull" else "Loose")
        print s!" {kind.name} (badness "
        printInt b
        finishReport kind r

/-! ## Horizontal lists -/

/-- §135. The word of a box whose `link` is `listPtr`, so that it can stand for a node before the list. -/
private abbrev listOffset : Int32 := 5

/-- §652. Returns a character node that stands for the ligature node `p` and links to what follows it. -/
def ligatureAsCharacter (p : Pointer) : Proc Pointer := proc do
  let q ← ligTrick
  copyCharacter q (ligChar p)
  setLink q (← link p)
  return q

/-- §655. Moves node `p`, which comes somewhere after `q`, to the adjustment list or to `preAdjust`; returns the node
before it. -/
private partial def adjust (p q : Pointer) : Proc Pointer := proc do
  let r ← link q
  if r != p then adjust p r
  else
    let next ← link p
    let tail ← adjustTail.get
    if (← type p) == adjustNode then
      let first ← adjustPtr p
      if (← subtype p) != 0 then
        if first != null then keepNodes preAdjust first (← lastNode first)
      else
        setLink tail first
        adjustTail.set (← lastNode tail)
      freeNode p smallNodeSize
    else
      setLink tail p
      adjustTail.set p
    setLink q next
    return q

/-- §651. Notes what the math node `p` starts or ends. An end that nothing has started becomes a kern. -/
private def noteDirection (p : Pointer) : Proc Unit := proc do
  let stack ← lrPtr.get
  let kind ← subtype p
  if !odd kind then lrPtr.set (← pushEnd stack (endOf kind))
  else if ← matchesTop stack p then lrPtr.set (← popEnd stack)
  else
    lrProblems.incr
    setKind p kernNode explicit

/-! ### Words in OpenType fonts

A word can be in several pieces with a possible break after each. In a box, those between which there is no break become one
word again, so that the font can set it as a whole. -/

/-- The node right before `p`, which comes somewhere after `q`, and how many nodes from `p` on belong to what a discretionary
replaces. -/
private partial def nodeBefore (p q : Pointer) (replaced : Int32) : TexM (Pointer × Int32) := do
  let isDisc ← if ← isCharNode q then pure false else pure ((← type q) == discNode)
  let replaced ← if isDisc then replaceCount q else pure (replaced - 1)
  if (← link q) == p then return (q, replaced)
  nodeBefore p (← link q) replaced

/-- The last piece of a word in font `f` that has come to the node `last`, with the text up to there; and the whole text. -/
private partial def wholeWord (f : Int32) (last : Pointer) (text : Array UInt32) : TexM (Pointer × Array UInt32) := do
  let mut next ← link last
  if next != null && !(← isCharNode next) then if (← type next) == discNode then next := ← link next
  if !(← isWord next) then return (last, text)
  if (← wordFont next) != f then return (last, text)
  wholeWord f next (text ++ (← wordAt next).text)

/-- Makes one word of the word at `p`, which comes after node `q`, and the pieces that follow it. -/
private def joinPieces (q p : Pointer) : Proc Pointer := proc do
  let f ← wordFont p
  let (last, text) ← wholeWord f p (← wordAt p).text
  if last == p then return p
  let word ← newWord f text (← places.get (p + 1))
  setLink q word
  setLink word (← link last)
  setLink last null
  flushNodeList p
  return word

/--
§649–§656. Measures the list in the hbox `r` from node `p` on, and returns its natural width. What comes before `p`,
such as `q`, has the height `h`, the depth `d` and the width `x`.
-/
private partial def measureHlist (r p q : Pointer) (h d x : Scaled) : Proc Scaled := proc do
  if p == null then
    let tail ← adjustTail.get
    if tail != null then setLink tail null
    setHeight r h
    setDepth r d
    return x
  else if ← isCharNode p then
    let f ← font p
    let i ← charInfo f (← character p)
    let hd := heightDepth i
    let h := max h (← charHeight f hd)
    let d := max d (← charDepth f hd)
    measureHlist r (← link p) q h d (x + (← charWidth f i))
  else
    let t ← type p
    if t == hlistNode || t == vlistNode || t == ruleNode || t == unsetNode then
      let s ← if t >= ruleNode then pure 0 else shiftAmount p
      let h := max h ((← height p) - s)
      let d := max d ((← depth p) + s)
      measureHlist r (← link p) q h d (x + (← width p))
    else if (t == insNode || t == markNode || t == adjustNode) && (← adjustTail.get) != null then
      let q ← adjust p q
      measureHlist r (← link q) q h d x
    else if t == glueNode then
      let g ← gluePtr p
      let x := x + (← width g)
      countGlue g
      if (← subtype p) >= aLeaders then
        let leaders ← leaderPtr p
        let h := max h (← height leaders)
        let d := max d (← depth leaders)
        measureHlist r (← link p) q h d x
      else measureHlist r (← link p) q h d x
    else if t == mathNode then
      if ← mixesDirections then noteDirection p
      measureHlist r (← link p) q h d (x + (← width p))
    else if t == kernNode || t == marginKernNode then measureHlist r (← link p) q h d (x + (← width p))
    else if t == ligatureNode then measureHlist r (← ligatureAsCharacter p) q h d x
    else if ← isSizedWhatsit p then
      if (← subtype p) == wordNode then
        let (q, replaced) ← nodeBefore p q 1
        let p ← if replaced <= 0 then joinPieces q p else pure p
        measureHlist r (← link p) q (max h (← height p)) (max d (← depth p)) (x + (← width p))
      else measureHlist r (← link p) q (max h (← height p)) (max d (← depth p)) (x + (← width p))
    else measureHlist r (← link p) q h d x

/-- §649. Ends the text directions that go on past the end of the list in `r`, and reports what did not match. -/
private partial def endDirections (r : Pointer) : Proc Unit := proc do
  if (← info (← lrPtr.get)) != before then addEnds (← lastNode (r + listOffset))
  if (← lrProblems.get) > 0 then
    reportDirections
    finishReport hboxes r
  let rest ← popEnd (← lrPtr.get)
  lrPtr.set rest
  if rest != null then confusion "LR1"
where
  addEnds (last : Pointer) : Proc Unit := proc do
    let stack ← lrPtr.get
    let code ← info stack
    if code != before then
      let q ← newMath 0 code
      setLink last q
      lrProblems.modify (· + 10000)
      lrPtr.set (← popEnd stack)
      addEnds q

/-- §649. Puts the horizontal list `p` into a box of width `w`, or `w` more than natural if `m` is `additional`. If
`expands` holds, its characters can become wider or narrower for that. When that can help, pdfTeX packs the list twice, and
reports problems with the text directions the first time. -/
def hpack (p : Pointer) (w : Scaled) (m : Int32) (expands : Bool := false) : Proc Pointer := proc do
  let r ← startBox hboxes p
  let isMixed ← mixesDirections
  if isMixed then lrPtr.set (← pushEnd (← lrPtr.get) before)
  let x ← measureHlist r p (r + listOffset) 0 0 0
  let w := if m == additional then x + w else w
  setWidth r w
  let missing := w - x
  let possible ← if expands then possibleExpansion (← listPtr r) missing else pure 0
  if possible == 0 then
    setGlue hboxes r missing
    if isMixed then endDirections r
  else
    setGlue hboxes r 0
    if isMixed then endDirections r
    setGlue hboxes r (missing - (← expandLine (← listPtr r) missing possible))
  return r

/-! ## Vertical lists -/

/--
§668–§671. Measures the list in the vbox `r` from node `p` on, and returns its natural height. What comes before `p`
has the width `w`, the depth `d` and the height `x`; `l` is the greatest depth allowed.
-/
private partial def measureVlist (r p : Pointer) (l w d x : Scaled) : Proc Scaled := proc do
  if p == null then
    setWidth r w
    setDepth r (min d l)
    return if d > l then x + d - l else x
  else if ← isCharNode p then
    confusion "vpack"
    return x
  else
    let t ← type p
    if t == hlistNode || t == vlistNode || t == ruleNode || t == unsetNode then
      let s ← if t >= ruleNode then pure 0 else shiftAmount p
      let w := max w ((← width p) + s)
      measureVlist r (← link p) l w (← depth p) (x + d + (← height p))
    else if t == glueNode then
      let g ← gluePtr p
      let x := x + d + (← width g)
      countGlue g
      if (← subtype p) >= aLeaders then
        let w := max w (← width (← leaderPtr p))
        measureVlist r (← link p) l w 0 x
      else measureVlist r (← link p) l w 0 x
    else if t == kernNode then measureVlist r (← link p) l w 0 (x + d + (← width p))
    else if ← isSizedWhatsit p then
      measureVlist r (← link p) l (max w (← width p)) (← depth p) (x + d + (← height p))
    else measureVlist r (← link p) l w d x

/--
§668. Puts the vertical list `p` into a box whose height is `h`, or `h` more than natural if `m` is `additional`, and
whose depth is at most `l`.
-/
def vpackage (p : Pointer) (h : Scaled) (m : Int32) (l : Scaled) : Proc Pointer := proc do
  let r ← startBox vboxes p
  let x ← measureVlist r p l 0 0 0
  let h := if m == additional then x + h else h
  setHeight r h
  setGlue vboxes r (h - x)
  return r

/-- §668 -/
def vpack (p : Pointer) (h : Scaled) (m : Int32) : Proc Pointer := vpackage p h m maxDimen

/-- §679. Appends the box `b` to the current vertical list, after glue that puts its baseline in the right place. -/
def appendToVlist (b : Pointer) : Proc Unit := proc do
  let previous ← prevDepth.get
  if previous > (← pdfIgnoredDimen.get) then
    let d := (← width (← baselineSkip.get)) - previous - (← height b)
    if d < (← lineSkipLimit.get) then tailAppend (← newParamGlue lineSkip)
    else
      let p ← newSkipParam baselineSkip
      setWidth (← tempPtr.get) d
      tailAppend p
  tailAppend b
  prevDepth.set (← depth b)

end Tex.Engine
