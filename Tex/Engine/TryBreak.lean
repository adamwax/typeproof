import Tex.ETeX.LastLine
import Tex.PdfTeX.Expansion
import Tex.PdfTeX.MarginKerns

/-!
# Trying a breakpoint (§829–§861)

The active list holds the breakpoints from which a line to the current one, `curP`, may still be feasible. In it, nodes
with equal line numbers form a class. `tryBreak` goes through the list once, notes the best way to reach `curP` in each
class, and adds active nodes for it after the class. Meanwhile `curActiveWidth` holds the size of the line from the
active node of interest to `curP`.
-/

namespace Tex.Engine

/-- §841, §842, §870, §871. The width of a node in a discretionary, or in the text that a discretionary replaces. -/
private def discretionaryWidth (s : Pointer) (place : String) : Proc Scaled := proc do
  if ← isCharNode s then return ← characterWidth s
  let t ← type s
  if t == ligatureNode then characterWidth (ligChar s)
  else if t == hlistNode || t == vlistNode || t == ruleNode || t == kernNode then width s
  else if t == whatsitNode then if hasSize (← subtype s) then width s else return 0
  else
    confusion place
    return 0

/-- §840, §869. Adds the size of such a node `s`, which comes after `before`, to `sizes`, or takes it out if `sign` is -1.
-/
def countText (sizes : Table) (before s : Pointer) (place : String) (sign : Int32 := 1) : Proc Unit := proc do
  let w ← discretionaryWidth s place
  sizes.modify 1 (· + sign * w)
  if ← countsExpansion.get then countExpansion sizes before s sign

/-- §840, §869. Adds the size of one of the lists in a discretionary to `sizes`. -/
partial def countTextList (sizes : Table) (before s : Pointer) (place : String) : Proc Unit := proc do
  if s != null then
    countText sizes before s place
    countTextList sizes s (← link s) place

/-- Does something for each of the distances that the size of a text consists of. -/
@[always_inline, inline] def doText (f : Int32 → TexM Unit) : TexM Unit := do
  f 1
  if ← countsExpansion.get then
    f 7
    f 8

/-! ## Sets of distances (§829–§861)

Each of these does for one distance what `tex.web` does for all six with `do_all_six`.
-/

/-- §823. Does something for each of the distances that count, which are eight if characters can become wider. -/
@[always_inline, inline] def doAll (f : Int32 → TexM Unit) : TexM Unit := do
  doAllSix f
  if ← countsExpansion.get then
    f 7
    f 8

@[always_inline, inline] private def copyToCurActive (k : Int32) : TexM Unit := do
  curActiveWidth.set k (← activeWidth.get k)
@[always_inline, inline] private def updateWidth (r : Pointer) (k : Int32) : TexM Unit := do
  curActiveWidth.set k ((← curActiveWidth.get k) + (← right (r + k)))
@[always_inline, inline] private def downdateWidth (r : Pointer) (k : Int32) : TexM Unit := do
  curActiveWidth.set k ((← curActiveWidth.get k) - (← right (r + k)))
@[always_inline, inline] private def updateActive (r : Pointer) (k : Int32) : TexM Unit := do
  activeWidth.set k ((← activeWidth.get k) + (← right (r + k)))
@[always_inline, inline] private def combineTwoDeltas (q r : Pointer) (k : Int32) : TexM Unit := do
  setRight (q + k) ((← right (q + k)) + (← right (r + k)))
@[always_inline, inline] private def setBreakWidthToBackground (k : Int32) : TexM Unit := do
  breakWidth.set k (← background.get k)
@[always_inline, inline] private def storeBreakWidth (k : Int32) : TexM Unit := do
  activeWidth.set k (← breakWidth.get k)
@[always_inline, inline] private def convertToBreakWidth (q : Pointer) (k : Int32) : TexM Unit := do
  setRight (q + k) ((← right (q + k)) - (← curActiveWidth.get k) + (← breakWidth.get k))
@[always_inline, inline] private def newDeltaToBreakWidth (q : Pointer) (k : Int32) : TexM Unit := do
  setRight (q + k) ((← breakWidth.get k) - (← curActiveWidth.get k))
@[always_inline, inline] private def newDeltaFromBreakWidth (q : Pointer) (k : Int32) : TexM Unit := do
  setRight (q + k) ((← curActiveWidth.get k) - (← breakWidth.get k))

/-! ## New active nodes (§836–§846) -/

/-- §840. Allows for the texts of the discretionary `p` in `breakWidth`, and returns the node after a break there. -/
private def addDiscretionary (p : Pointer) : Proc Pointer := proc do
  let mut v := p
  for _ in upTo 1 (← replaceCount p) do
    let next ← link v
    countText breakWidth v next "disc1" (-1)
    v := next
  let post ← postBreak p
  countTextList breakWidth null post "disc2"
  doText fun k => do
    let before ← discWidth.get k
    breakWidth.modify k (· + before)
  if post == null then link v else return null

/-- §837, §838. Takes the nodes from `s` on that disappear after a break out of `breakWidth`. -/
private partial def subtractDiscarded (s : Pointer) : Proc Unit := proc do
  if s == null then return
  if ← isCharNode s then return
  let t ← type s
  if t == glueNode then
    let v ← gluePtr s
    let w ← width v
    let y ← stretch v
    let z ← shrink v
    breakWidth.modify 1 (· - w)
    breakWidth.modify (2 + (← stretchOrder v)) (· - y)
    breakWidth.modify 6 (· - z)
  else if t == mathNode || t == kernNode && (← subtype s) == explicit then
    let w ← width s
    breakWidth.modify 1 (· - w)
  else if t != penaltyNode then return
  subtractDiscarded (← link s)

/-- §837. Sets `breakWidth` to the size of a line from `curP` to `curP`. -/
private def computeBreakWidth (breakType : Int32) : Proc Unit := proc do
  doAll setBreakWidthToBackground
  let p ← curP.get
  subtractDiscarded (← if breakType > unhyphenated && p != null then addDiscretionary p else pure p)

/-- §843, §844. Puts a delta node between `prevR` and `r`, with distances that `setDistance` fills in, and returns it.
-/
@[inline] private def insertDelta (prevR r : Pointer) (setDistance : Pointer → Int32 → TexM Unit) : TexM Pointer := do
  let q ← getNode (← deltaSize.get)
  setLink q r
  setKind q deltaNode 0
  doAll (setDistance q)
  setLink prevR q
  return q

/-- §846. Traces the active node `q` that goes with the newest passive node, `p`. -/
private def printNewBreak (p q : Pointer) : Proc Unit := proc do
  printNl "@@"
  printInt (← serial p)
  print ": line "
  printInt ((← lineNumber q) - 1)
  printChar '.'
  printInt (← fitness q)
  if (← type q) == hyphenated then printChar '-'
  print " t="
  printInt (← totalDemerits q)
  if ← doLastLineFit.get then printFit q
  print " -> @@"
  let previous ← prevBreak p
  if previous == null then printChar '0' else printInt (← serial previous)

/-- §845. Makes a passive node and an active one for a break at `curP` that ends a line of class `fitClass`, and
returns the active node, which it puts between `prevR` and `r`. -/
private def insertActive (breakType fitClass : Int32) (prevR r : Pointer) : Proc Pointer := proc do
  let p ← getNode passiveNodeSize
  setLink p (← passive.get)
  passive.set p
  setCurBreak p (← curP.get)
  passNumber.incr
  setSerial p (← passNumber.get)
  setPrevBreak p (← bestPlace.get fitClass)
  let q ← getNode (← activeSize.get)
  setBreakNode q p
  setLineNumber q ((← bestPlLine.get fitClass) + 1)
  setKind q breakType fitClass
  setTotalDemerits q (← minimalDemerits.get fitClass)
  if ← doLastLineFit.get then
    setActiveShort q (← bestPlShort.get fitClass)
    setActiveGlue q (← bestPlGlue.get fitClass)
  setLink q r
  setLink prevR q
  if (← tracingParagraphs.get) > 0 then printNewBreak p q
  return q

/-- §843. Makes `curActiveWidth` differ from `breakWidth` by what is between `prevR` and `r`, so that an active node
for `curP` can follow; returns the node it has to follow. -/
private def prepareForBreaks (prevR r : Pointer) : Proc Pointer := proc do
  if (← type prevR) == deltaNode then
    doAll (convertToBreakWidth prevR)
    return prevR
  if prevR == (← activeHead) then
    doAll storeBreakWidth
    return prevR
  insertDelta prevR r newDeltaToBreakWidth

/-- §836. Makes active nodes before `r` for the best breaks at `curP` in the class that ends there, and returns the
last of them. Unless `r` is the end of the list, that one links to a delta node. -/
private def createActiveNodes (breakType : Int32) (noBreakYet : Bool) (prevR r : Pointer) : Proc Pointer := proc do
  if noBreakYet then computeBreakWidth breakType
  let mut prevR ← prepareForBreaks prevR r
  let allowance := abs (← adjDemerits.get)
  let best ← minimumDemerits.get
  let limit := if allowance >= awfulBad - best then awfulBad - 1 else best + allowance
  for fitClass in upTo veryLooseFit tightFit do
    if (← minimalDemerits.get fitClass) <= limit then prevR := ← insertActive breakType fitClass prevR r
    minimalDemerits.set fitClass awfulBad
  minimumDemerits.set awfulBad
  if r != (← activeHead) then discard (insertDelta prevR r newDeltaFromBreakWidth)
  return prevR

/-! ## Feasible breaks (§851–§859) -/

/-- §859. The demerits of a line from `r` to `curP`, without those of the lines before it. -/
private def demerits (pi breakType r b fitClass : Int32) : Proc Int32 := proc do
  let mut d := (← linePenalty.get) + b
  d := if abs d >= 10000 then 100000000 else d * d
  if pi > 0 then d := d + pi * pi
  else if pi > ejectPenalty then d := d - pi * pi
  if breakType == hyphenated && (← type r) == hyphenated then
    d := d + (← if (← curP.get) != null then doubleHyphenDemerits.get else finalHyphenDemerits.get)
  if abs (fitClass - (← fitness r)) > 1 then d := d + (← adjDemerits.get)
  return d

/-- §857. Prints what is between `printedNode` and `curP`. -/
private def printUpToBreak : Proc Unit := proc do
  let p ← curP.get
  let start ← link (← printedNode.get)
  printNl ""
  if p == null then shortDisplay start
  else
    let next ← link p
    setLink p null
    printNl ""
    shortDisplay start
    setLink p next
  printedNode.set p

/-- §856. Traces a feasible break at `curP` for a line from `r`; an artificial one has no demerits. -/
private def printFeasibleBreak (pi r b d : Int32) (artificial : Bool) : Proc Unit := proc do
  let p ← curP.get
  if (← printedNode.get) != p then printUpToBreak
  printNl "@"
  if p == null then printEsc "par"
  else
    let t ← type p
    if t != glueNode then
      printEsc (if t == penaltyNode then "penalty" else if t == discNode then "discretionary"
        else if t == kernNode then "kern" else "math")
  print " via @@"
  let start ← breakNode r
  if start == null then printChar '0' else printInt (← serial start)
  print " b="
  if b > infBad then printChar '*' else printInt b
  print " p="
  printInt pi
  print " d="
  if artificial then printChar '*' else printInt d

/-- §855. Takes note of a feasible line number `l`, which goes from `r` to `curP`, if no better one is known. -/
private def recordBreak (pi breakType r l b fitClass : Int32) (fit? : Option Fit) (artificial : Bool) :
    Proc Unit := proc do
  let d ← if artificial then pure 0 else demerits pi breakType r b fitClass
  if (← tracingParagraphs.get) > 0 then printFeasibleBreak pi r b d artificial
  let d := d + (← totalDemerits r)
  if d <= (← minimalDemerits.get fitClass) then
    minimalDemerits.set fitClass d
    bestPlace.set fitClass (← breakNode r)
    bestPlLine.set fitClass l
    if let some fit := fit? then
      bestPlShort.set fitClass fit.short
      bestPlGlue.set fitClass fit.glue
    if d < (← minimumDemerits.get) then minimumDemerits.set d

/-! ## The loop over the active list (§829–§835, §850, §854, §858–§861) -/

/-- §860, §861. Removes the active node `r` that follows `prevR`, and a delta node next to it that is no longer between
two active nodes. Returns the node before what is left. -/
private def deactivate (prevPrevR prevR r : Pointer) : Proc Pointer := proc do
  let next ← link r
  setLink prevR next
  freeNode r (← activeSize.get)
  let active ← activeHead
  if prevR == active then
    if (← type next) == deltaNode then
      doAll (updateActive next)
      doAll copyToCurActive
      setLink active (← link next)
      freeNode next (← deltaSize.get)
  else if (← type prevR) == deltaNode then
    if next == active then
      doAll (downdateWidth prevR)
      setLink prevPrevR active
      freeNode prevR (← deltaSize.get)
      return prevPrevR
    if (← type next) == deltaNode then
      doAll (updateWidth next)
      doAll (combineTwoDeltas prevR next)
      setLink prevR (← link next)
      freeNode next (← deltaSize.get)
  return prevR

/-- §850. The width of line `l`. -/
private def widthOfLine (l : Int32) : Proc Scaled := proc do
  if l > (← lastSpecialLine.get) then return ← secondWidth.get
  let shape ← parShapePtr.get
  if shape == null then firstWidth.get else right (shape + 2 * l)

/-- §829. Considers a line to `curP` from each active node after `prevR`. If `prevR` is a delta node, `prevPrevR` is
the node before it. Line numbers up to `oldL` belong to the present class, whose lines have the width `lineWidth`. -/
private partial def scanActive (pi breakType : Int32) (prevPrevR prevR : Pointer) (oldL : Int32) (lineWidth : Scaled)
    (noBreakYet : Bool) : Proc Unit := proc do
  let r ← link prevR
  if (← type r) == deltaNode then
    doAll (updateWidth r)
    scanActive pi breakType prevR r oldL lineWidth noBreakYet
  else
    let mut prevPrevR := prevPrevR
    let mut prevR := prevR
    let mut oldL := oldL
    let mut lineWidth := lineWidth
    let mut noBreakYet := noBreakYet
    let l ← lineNumber r
    if l > oldL then
      let isEnd := r == (← activeHead)
      if (← minimumDemerits.get) < awfulBad && (oldL != (← easyLine.get) || isEnd) then
        prevPrevR := ← createActiveNodes breakType noBreakYet prevR r
        prevR := ← link prevPrevR
        noBreakYet := false
      if isEnd then return
      oldL := if l > (← easyLine.get) then maxHalfword - 1 else l
      lineWidth := ← widthOfLine l
    let mut shortfall := lineWidth - (← curActiveWidth.get 1)
    let mut first := null
    let mut last := null
    if ← countsProtrusion.get then
      first := ← firstOfLine (← breakNode r)
      last := ← lastOfLine (← breakNode r)
      shortfall := shortfall + (← protrusion lpCode first) + (← protrusion rpCode last)
    if ← countsExpansion.get then shortfall := ← shortfallAfterExpansion shortfall first last
    let fit? ← if ← doLastLineFit.get then fitLine r shortfall else pure none
    let b ← match fit? with
      | some fit => pure fit.badness
      | none => lineBadness shortfall
    let fitClass := match fit? with
      | some fit => fit.fitClass
      | none => fitnessClass shortfall b
    if b <= infBad && pi != ejectPenalty then
      if b <= (← threshold.get) then recordBreak pi breakType r l b fitClass fit? false
      scanActive pi breakType prevPrevR r oldL lineWidth noBreakYet
    else
      let active ← activeHead
      let isLastResort := (← finalPass.get) && (← minimumDemerits.get) == awfulBad
      let artificial := isLastResort && (← link r) == active && prevR == active
      if artificial || b <= (← threshold.get) then
        recordBreak pi breakType r l b fitClass fit? artificial
      scanActive pi breakType prevPrevR (← deactivate prevPrevR prevR r) oldL lineWidth noBreakYet

/-- §858. Moves `printedNode` past the text that the discretionary at `curP` replaces, if that has been printed. -/
private def skipReplacedText : Proc Unit := proc do
  let p ← curP.get
  if p == (← printedNode.get) && p != null then
    if (← type p) == discNode then
      for _ in upTo 1 (← replaceCount p) do printedNode.set (← link (← printedNode.get))

/-- §829. Finds the feasible lines that end at `curP`, where a break of type `breakType` has the penalty `pi`. -/
def tryBreak (pi breakType : Int32) : Proc Unit := proc do
  if pi < infPenalty then
    if ← countsProtrusion.get then noteLineEnd
    doAll copyToCurActive
    scanActive (max pi ejectPenalty) breakType null (← activeHead) 0 0 true
  skipReplacedText

end Tex.Engine
