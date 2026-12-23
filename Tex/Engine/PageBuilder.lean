import Tex.Engine.FireUp
import Tex.Engine.LineBreak

/-!
# The page builder (§980–§1011, §1026–§1028)

`buildPage` moves nodes from the contribution list to the current page, and keeps `pageSoFar` and the best break up to
date. Once the page is too full, or a break is forced, it calls `fireUp`.
-/

namespace Tex.Engine

/-- §987. Settles the size of the page, when its first insertion or box comes. -/
private def freezePageSpecs (contents : Int32) : Proc Unit := proc do
  pageContents.set contents
  pageMaxDepth.set (← maxDepth.get)
  for k in upTo 1 7 do pageSoFar.set k 0
  pageSoFar.set pageGoal (← vsize.get)
  leastPageCost.set awfulBad
  if (← tracingPages.get) > 0 then
    beginDiagnostic
    printNl "%% goal height="
    printScaled (← pageSoFar.get pageGoal)
    print ", max depth="
    printScaled (← pageMaxDepth.get)
    endDiagnostic false

/-- §996. Notes the glue, penalty or kern in node `p` for `\lastskip`, `\lastpenalty` and `\lastkern`, and its type. -/
private def noteLast (p : Pointer) : Proc Unit := proc do
  if (← lastGlue.get) != maxHalfword then deleteGlueRef (← lastGlue.get)
  lastGlue.set maxHalfword
  lastPenalty.set 0
  lastKern.set 0
  let t ← type p
  lastNodeType.set (t + 1)
  if t == glueNode then
    let glue ← gluePtr p
    lastGlue.set glue
    addGlueRef glue
  else if t == penaltyNode then lastPenalty.set (← penalty p)
  else if t == kernNode then lastKern.set (← width p)

/-! ## Insertions (§1008–§1011) -/

/-- §1008, §1009. How much of the page a size `h` of insertion `n` takes, which is `\count n` thousandths of it. -/
private def scaledByCount (n : Int32) (h : Scaled) : Proc Scaled := proc do
  let factor ← count n
  if factor == 1000 then return h
  return (← xOverN h 1000) * factor

/-- §1009. Makes a page insertion node for class `n` after `r`, and takes what is in box `n` and the glue `\skip n` off
the page. -/
private def newPageInsertion (n : Int32) (r : Pointer) : Proc Pointer := proc do
  let q ← getNode pageInsNodeSize
  setLink q (← link r)
  setLink r q
  setKind q inserting n
  ensureVbox n
  let b ← box n
  setHeight q (← if b == null then pure 0 else pure ((← height b) + (← depth b)))
  setBestInsPtr q null
  let glue ← skip n
  let h ← scaledByCount n (← height q)
  let w ← width glue
  let y ← stretch glue
  let z ← shrink glue
  pageSoFar.modify pageGoal (· - h - w)
  pageSoFar.modify (2 + (← stretchOrder glue)) (· + y)
  pageSoFar.modify pageShrink (· + z)
  if ← shrinksInfinitely glue then
    printErr "Infinite glue shrinkage inserted from "
    printEsc "skip"
    printInt n
    help #["The correction glue for page breaking with insertions",
      "must have finite shrinkability. But you may proceed,",
      "since the offensive shrinkability has been made finite."]
    error
  return q

/-- §1011. Traces the decision to split an insertion of class `n` at node `q`, for a box of height `w`. -/
private def printSplitCost (n : Int32) (w : Scaled) (q : Pointer) : Proc Unit := proc do
  beginDiagnostic
  printNl "% split"
  printInt n
  print " to "
  printScaled w
  printChar ','
  printScaled (← bestHeightPlusDepth.get)
  print " p="
  if q == null then printInt ejectPenalty
  else if (← type q) == penaltyNode then printInt (← penalty q)
  else printChar '0'
  endDiagnostic false

/-- §1010. Finds the best way to split the insertion `p` of class `r`, number `n`, which does not fit on the page. -/
private def splitInsertion (n : Int32) (p r : Pointer) : Proc Unit := proc do
  let factor ← count n
  let room := (← pageSoFar.get pageGoal) - (← pageSoFar.get pageTotal) - (← pageSoFar.get pageDepth)
  let w ← if factor <= 0 then pure maxDimen
    else if factor == 1000 then pure room
    else pure ((← xOverN room factor) * 1000)
  let w := min w ((← dimen n) - (← height r))
  let q ← vertBreak (← insPtr p) w (← depth p)
  setHeight r ((← height r) + (← bestHeightPlusDepth.get))
  if (← tracingPages.get) > 0 then printSplitCost n w q
  let taken ← scaledByCount n (← bestHeightPlusDepth.get)
  bestHeightPlusDepth.set taken
  pageSoFar.modify pageGoal (· - taken)
  setType r splitUp
  setBrokenPtr r q
  setBrokenIns r p
  if q == null then insertPenalties.modify (· + ejectPenalty)
  else if (← type q) == penaltyNode then
    let pi ← penalty q
    insertPenalties.modify (· + pi)

/-- §1008. The page insertion node of class `n`, or the one it would follow, from `r` on. -/
private partial def findPageInsertion (n : Int32) (r : Pointer) : Proc Pointer := proc do
  let next ← link r
  if n >= (← subtype next) then findPageInsertion n next else return r

/-- §1008. Takes account of the insertion node `p`. -/
private def appendInsertion (p : Pointer) : Proc Unit := proc do
  if (← pageContents.get) == empty then freezePageSpecs insertsOnly
  let n ← subtype p
  let r ← findPageInsertion n (← pageInsHead)
  let r ← if (← subtype r) == n then pure r else newPageInsertion n r
  if (← type r) == splitUp then
    let cost ← floatCost p
    insertPenalties.modify (· + cost)
  else
    setLastInsPtr r p
    let room := (← pageSoFar.get pageGoal) - (← pageSoFar.get pageTotal) - (← pageSoFar.get pageDepth)
      + (← pageSoFar.get pageShrink)
    let size ← height p
    let h ← scaledByCount n size
    if (h <= 0 || h <= room) && size + (← height r) <= (← dimen n) then
      pageSoFar.modify pageGoal (· - h)
      setHeight r (size + (← height r))
    else splitInsertion n p r

/-! ## Page breaks (§1005–§1007) -/

/-- §1006 -/
private def printPageCost (b pi c : Int32) : Proc Unit := proc do
  beginDiagnostic
  printNl "%"
  print " t="
  printTotals
  print " g="
  printScaled (← pageSoFar.get pageGoal)
  print " b="
  if b == awfulBad then printChar '*' else printInt b
  print " p="
  printInt pi
  print " c="
  if c == awfulBad then printChar '*' else printInt c
  if c <= (← leastPageCost.get) then printChar '#'
  endDiagnostic false

/-- §1005. Notes for each class from `r` on that its last insertion goes on the best page. -/
private partial def noteBestInsertions (r : Pointer) : Proc Unit := proc do
  if r != (← pageInsHead) then
    setBestInsPtr r (← lastInsPtr r)
    noteBestInsertions (← link r)

/-- §1005. Checks if a break at node `p`, whose penalty is `pi`, is the best so far, and returns whether it is time to
output the page. -/
private def considerPageBreak (p : Pointer) (pi : Int32) : Proc Bool := proc do
  if pi >= infPenalty then return false
  let goal ← pageSoFar.get pageGoal
  let b ← boxBadness pageSoFar goal
  let extra ← insertPenalties.get
  let c := if extra >= 10000 then awfulBad else breakCost b pi extra
  if (← tracingPages.get) > 0 then printPageCost b pi c
  if c <= (← leastPageCost.get) then
    bestPageBreak.set p
    bestSize.set goal
    leastPageCost.set c
    noteBestInsertions (← link (← pageInsHead))
  return c == awfulBad || pi <= ejectPenalty

/-! ## Contributing nodes (§994–§1004) -/

/-- §1001. Puts `\topskip` glue before the first box of the page, `p`. -/
private def startPage (p : Pointer) : Proc Unit := proc do
  if (← pageContents.get) == empty then freezePageSpecs boxThere else pageContents.set boxThere
  let glue ← newTopGlue topSkip p
  setLink (← contribHead) glue

/-- §999. Frees node `p`, which would be discarded after a page break, or keeps it for `\pagediscards`. -/
private def recycle (p : Pointer) : Proc Unit := proc do
  setLink (← contribHead) (← link p)
  setLink p null
  if (← savingVdiscards.get) <= 0 then flushNodeList p
  else
    if (← discPtr.get pageDiscards) == null then discPtr.set pageDiscards p
    else setLink (← discPtr.get lastPageDiscard) p
    discPtr.set lastPageDiscard p

/-- §998, §1003. Makes node `p` the last of the current page. -/
private def contribute (p : Pointer) : Proc Unit := proc do
  let depth ← pageSoFar.get pageDepth
  let limit ← pageMaxDepth.get
  if depth > limit then
    pageSoFar.modify pageTotal (· + depth - limit)
    pageSoFar.set pageDepth limit
  setLink (← pageTail.get) p
  pageTail.set p
  setLink (← contribHead) (← link p)
  setLink p null

/-- §1002, §1004. Adds a box of height `h` or glue of width `h` to the page, and makes `depth` the depth of the page.
-/
private def addToPage (h depth : Scaled) : Proc Unit := proc do
  let previous ← pageSoFar.get pageDepth
  pageSoFar.modify pageTotal (· + previous + h)
  pageSoFar.set pageDepth depth

/-- §994. Moves nodes from the contribution list to the current page, until none are left or the user's output routine
starts. -/
partial def buildPage : Proc Unit := proc do
  if (← link (← contribHead)) != null && !(← outputActive.get) then contributeNext
where
  /-- §997, §1000. Takes account of the first node of the contribution list, and moves it. -/
  contributeNext : Proc Unit := proc do
    let start ← contribHead
    let p ← link start
    if p == null then return ← setContribTail start
    noteLast p
    let t ← type p
    let hasBox := (← pageContents.get) == boxThere
    if t == hlistNode || t == vlistNode || t == ruleNode then
      if hasBox then
        addToPage (← height p) (← depth p)
        contribute p
      else startPage p
    else if t == whatsitNode || t == markNode then
      if ← isSizedWhatsit p then addToPage (← height p) (← depth p)
      contribute p
    else if t == insNode then
      appendInsertion p
      contribute p
    else if !hasBox && (t == glueNode || t == kernNode || t == penaltyNode) then recycle p
    else
      if t == kernNode && (← link p) == null then return
      let isTimeForBreak ← considerPageBreak p (← breakPenalty (← pageTail.get) p "page")
      if isTimeForBreak then
        fireUp p
        if ← outputActive.get then return
      else
        if t != penaltyNode then
          let w ← addGlueOrKern pageSoFar p "on current page" "The page about to be output"
          addToPage w 0
        contribute p
    contributeNext

/-! ## After the output routine (§1026–§1028) -/

/-- §1027 -/
private partial def recoverFromUnbalancedOutput : Proc Unit := proc do
  printErr "Unbalanced output routine"
  help #["Your sneaky output routine has problematic {'s and/or }'s.", "I can't handle that very well; good luck."]
  error
  skipToEnd
where
  skipToEnd : Proc Unit := proc do
    getToken
    if (← loc.get) != null then skipToEnd

/-- §1028 -/
private def checkBox255 : Proc Unit := proc do
  if (← box 255) != null then
    printErr "Output routine didn't use all of "
    printEsc "box"
    printInt 255
    help #["Your \\output commands should empty \\box255,",
      "e.g., by saying `\\shipout\\box255'.",
      "Proceed; I'll discard its present contents."]
    boxError 255

/-- §1026. Ends the user's output routine, puts the list it has made before the contributions, and goes on with the
page. -/
def resumePage : Proc Unit := proc do
  if ← config (·.isTexLive) then if (← index.get) == backedUp && (← loc.get) == null then endTokenList
  let kind ← index.get
  if (← loc.get) != null || kind != outputText && kind != backedUp then recoverFromUnbalancedOutput
  endTokenList
  endGraf
  unsave
  outputActive.set false
  insertPenalties.set 0
  checkBox255
  let list ← head.get
  let last ← tail.get
  if last != list then
    setLink (← pageTail.get) (← link list)
    pageTail.set last
  if (← link (← pageHead)) != null then returnPage
  flushDiscards pageDiscards
  popNest
  buildPage

end Tex.Engine
