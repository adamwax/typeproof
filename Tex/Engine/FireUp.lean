import Tex.Engine.VertBreak

/-!
# Sending a page to the output routine (§980–§982, §991–§995, §1012–§1025)

When the page builder knows the best break, `fireUp` puts the page into box 255, moves the insertions into their boxes,
and puts everything after the break back into the contribution list. Then it starts the user's output routine or, if
there is none, ships the page out.
-/

namespace Tex.Engine

/-- §980. What is on the current page so far; if it has neither insertions nor boxes, it is `empty`. -/
codes 1 insertsOnly boxThere

/-- §982. Where `pageSoFar` has the desired height of the page and its present height. The orders of stretch follow. -/
codes 0 pageGoal pageTotal
/-- §982. Where `pageSoFar` has the shrink and the depth of the page. -/
codes 6 pageShrink pageDepth

/-- §981. Types of page insertion nodes, which say whether an insertion of their class has overflowed. -/
codes 0 inserting splitUp

/-- §981. Where the last insertion of an overflowed class will be broken, and the node of that insertion. -/
field brokenPtr := right 1
field brokenIns := left 1
/-- §981. The last insertion of a class so far, and the last to go on the best page known. While a page is being put
together, `lastInsPtr` is the last node in the class's box instead. -/
field lastInsPtr := right 2
field bestInsPtr := left 2

/-- §991. Makes the current page empty. -/
private def startNewPage : Proc Unit := proc do
  let start ← pageHead
  pageContents.set empty
  pageTail.set start
  setLink start null
  lastGlue.set maxHalfword
  lastPenalty.set 0
  lastKern.set 0
  lastNodeType.set (-1)
  pageSoFar.set pageDepth 0
  pageMaxDepth.set 0

/-- §992. Completes an error message about box `n`, and gets rid of what is in it. -/
def boxError (n : Int32) : Proc Unit := proc do
  error
  beginDiagnostic
  printNl "The following box has been deleted:"
  showBox (← box n)
  endDiagnostic true
  flushNodeList (← box n)
  setBox n null

/-- §993. Makes sure that box `n`, which is to take insertions, is not an `\hbox`. -/
def ensureVbox (n : Int32) : Proc Unit := proc do
  let p ← box n
  if p != null then
    if (← type p) == hlistNode then
      printErr "Insertions can only be added to a vbox"
      help #["Tut tut: You're trying to \\insert into a",
        "\\box register that now contains an \\hbox.",
        "Proceed, and I'll discard its present contents."]
      boxError n

/-- §995. Makes `p` the last node of the contribution list. -/
def setContribTail (p : Pointer) : Proc Unit := proc do
  if (← nestPtr.get) == 0 then tail.set p else nest.set 2 p

/-! ## Putting the page together (§1014–§1022) -/

/-- §1015 -/
private def emptyBox255 : Proc Unit := proc do
  if (← box 255) != null then
    printErr ""
    printEsc "box"
    print "255 is not void"
    help #["You shouldn't use \\box255 except in \\output routines.",
      "Proceed, and I'll discard its present contents."]
    boxError 255

/-- §1018. Finds the last node in the box of each class from `r` on that has insertions on this page. -/
private partial def prepareBoxes (r : Pointer) : Proc Unit := proc do
  if r != (← pageInsHead) then
    if (← bestInsPtr r) != null then
      let n ← subtype r
      ensureVbox n
      if (← box n) == null then setBox n (← newNullBox)
      setLastInsPtr r (← lastNode ((← box n) + 5))
    prepareBoxes (← link r)

/-- §1021. Packs the box of class `r` after its last insertion, `p`, whose nodes follow `s` in it. If `p` is to be
broken, what comes after the break stays in `p`, and the result is `true`. -/
private partial def wrapUpBox (r p s : Pointer) : Proc Bool := proc do
  let mut hasRest := false
  if (← type r) == splitUp && (← brokenIns r) == p then
    let stop ← brokenPtr r
    if stop != null then
      endBefore stop s
      splitTopSkip.set (← splitTopPtr p)
      let rest ← prunePageTop stop false
      setInsPtr p rest
      if rest != null then
        let b ← vpack rest 0 additional
        tempPtr.set b
        setHeight p ((← height b) + (← depth b))
        freeNode b boxNodeSize
        hasRest := true
  setBestInsPtr r null
  let n ← subtype r
  let list ← listPtr (← box n)
  tempPtr.set list
  freeNode (← box n) boxNodeSize
  setBox n (← vpack list 0 additional)
  return hasRest
where
  endBefore (stop s : Pointer) : Proc Unit := proc do
    let next ← link s
    if next == stop then setLink s null else endBefore stop next

/-- §1020. Moves what the insertion `p` holds into the box of its class, which is `r` or comes after it. Returns `true`
if `p` still has something for the next page. -/
private partial def insertMaterial (p r : Pointer) : Proc Bool := proc do
  if (← subtype r) != (← subtype p) then return ← insertMaterial p (← link r)
  let best ← bestInsPtr r
  if best == null then return true
  let s ← lastInsPtr r
  setLink s (← insPtr p)
  if best == p then return ← wrapUpBox r p s
  setLastInsPtr r (← lastNode s)
  return false

/-- §1014, §1020, §1022. Takes care of the marks and insertions from node `p`, which follows `prevP`, up to `stop`. An
insertion that has to wait for the next page goes after `q`, the last of those that do. Returns the node before `stop`
and the last insertion that waits. -/
private partial def takeOut (stop prevP p q : Pointer) : TexM (Pointer × Pointer) := do
  if p == stop then return (prevP, q)
  let t ← type p
  if t == insNode && (← holdingInserts.get) <= 0 then
    let waits ← insertMaterial p (← link (← pageInsHead))
    let next ← link p
    setLink prevP next
    setLink p null
    if waits then
      setLink q p
      insertPenalties.incr
      takeOut stop prevP next p
    else
      deleteGlueRef (← splitTopPtr p)
      freeNode p insNodeSize
      takeOut stop prevP next q
  else
    if t == markNode then noteMark p
    takeOut stop p (← link p) q

/-- §1017. Puts the current page up to node `prevP` into box 255, and the nodes from `p` on back into the contribution
list. The insertions that wait, up to `q`, become the current page for as long as the output routine is active. -/
private def packPage (prevP p q : Pointer) : Proc Unit := proc do
  if p != null then
    let last ← pageTail.get
    let start ← contribHead
    if (← link start) == null then setContribTail last
    setLink last (← link start)
    setLink start p
    setLink prevP null
  let savedVbadness ← vbadness.get
  vbadness.set infBad
  let savedVfuzz ← vfuzz.get
  vfuzz.set maxDimen
  setBox 255 (← vpackage (← link (← pageHead)) (← bestSize.get) exactly (← pageMaxDepth.get))
  vbadness.set savedVbadness
  vfuzz.set savedVfuzz
  if (← lastGlue.get) != maxHalfword then deleteGlueRef (← lastGlue.get)
  startNewPage
  if q != (← holdHead) then
    setLink (← pageHead) (← link (← holdHead))
    pageTail.set q

/-- §1019. Frees the page insertion nodes from `r` on. -/
private partial def freePageInsertions (r : Pointer) : Proc Unit := proc do
  let start ← pageInsHead
  if r == start then setLink start start
  else
    let next ← link r
    freeNode r pageInsNodeSize
    freePageInsertions next

/-- §1014. Puts the best page into box 255. `c` is the node that was being contributed, which is not on the page yet.
-/
private def assemblePage (c : Pointer) : Proc Unit := proc do
  if c == (← bestPageBreak.get) then bestPageBreak.set null
  emptyBox255
  insertPenalties.set 0
  let savedSplitTopSkip ← splitTopSkip.get
  if (← holdingInserts.get) <= 0 then prepareBoxes (← link (← pageInsHead))
  let hold ← holdHead
  setLink hold null
  let start ← pageHead
  let stop ← bestPageBreak.get
  let (prevP, q) ← takeOut stop start (← link start) hold
  splitTopSkip.set savedSplitTopSkip
  packPage prevP stop q
  freePageInsertions (← link (← pageInsHead))

/-! ## Output (§1012, §1013, §1023–§1025) -/

/-- §1013. Sets `\outputpenalty` to the penalty at the break, which is cancelled there. -/
private def setOutputPenalty : Proc Unit := proc do
  let p ← bestPageBreak.get
  if (← type p) == penaltyNode then
    geqWordDefine outputPenalty.loc (← penalty p)
    setPenalty p infPenalty
  else geqWordDefine outputPenalty.loc infPenalty

/-- §1023, §1026. Puts the current page, which is not empty, before the contribution list. -/
def returnPage : Proc Unit := proc do
  let last ← pageTail.get
  let contributions ← contribHead
  let start ← pageHead
  if (← link contributions) == null then setContribTail last
  setLink last (← link contributions)
  setLink contributions (← link start)
  setLink start null
  pageTail.set start

/-- §1023. Ships out box 255, for want of an output routine that does. -/
private def defaultOutput : Proc Unit := proc do
  if (← link (← pageHead)) != null then returnPage
  flushDiscards pageDiscards
  shipOut (← box 255)
  setBox 255 null

/-- §1025. Starts the user's output routine. -/
private def startOutputRoutine : Proc Unit := proc do
  outputActive.set true
  deadCycles.incr
  pushNest
  mode.set (-vmode)
  prevDepth.set (← pdfIgnoredDimen.get)
  modeLine.set (-(← line.get))
  beginTokenList (← outputRoutine.get) outputText
  newSaveLevel outputGroup
  normalParagraph
  scanLeftBrace

/-- §1012. Outputs the best page. `c` is the node that was being contributed when it was time for a page break. -/
def fireUp (c : Pointer) : Proc Unit := proc do
  setOutputPenalty
  startPageMarks
  assemblePage c
  endPageMarks
  if (← outputRoutine.get) == null then return ← defaultOutput
  if (← deadCycles.get) < (← maxDeadCycles.get) then return ← startOutputRoutine
  printErr "Output loop---"
  printInt (← deadCycles.get)
  print " consecutive dead cycles"
  help #["I've concluded that your \\output is awry; it never does a",
    "\\shipout, so I'm shipping \\box255 out myself. Next time",
    "increase \\maxdeadcycles if you want me to be more patient!"]
  error
  defaultOutput

end Tex.Engine
