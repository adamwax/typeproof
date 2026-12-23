import Tex.Engine.BreakNodes
import Tex.ETeX.MarkClasses

/-!
# Breaking vertical lists (§967–§979)

`\vsplit` and split insertions break a list all at once, while the page builder does the same step by step on the main
vertical list. What the two have in common is here too; both keep the size of the part before the current node in a
table, with its height at 1, the four orders of stretch at 2 to 5, and the shrink at 6.
-/

namespace Tex.Engine

/-- §969, §1001. Returns glue for the box or rule `p` that comes first in a list, linked to `p`. It is as long as
`param` says, less the height of `p`. -/
def newTopGlue (param : Param) (p : Pointer) : Proc Pointer := proc do
  let q ← newSkipParam param
  let spec ← tempPtr.get
  let w ← width spec
  let h ← height p
  setWidth spec (if w > h then w - h else 0)
  setLink q p
  return q

/-- What `\savingvdiscards` keeps, as entries of `discPtr`: the first node that the page builder discarded, the last one,
and the first one that `\vsplit` discarded. -/
abbrev pageDiscards : Int32 := lastBoxCode
abbrev lastPageDiscard : Int32 := copyCode
abbrev splitDiscards : Int32 := vsplitCode

/-- Frees the discarded nodes in a list that `discPtr` has. -/
def flushDiscards (list : Int32) : Proc Unit := proc do
  flushNodeList (← discPtr.get list)
  discPtr.set list null

/-- §968. Replaces the glue, kerns and penalties before the first box or rule of the vertical list `p` by
`\splittopskip` glue, and returns the new list. If `keeps`, what is replaced goes into the list for
`\splitdiscards`. -/
partial def prunePageTop (p : Pointer) (keeps : Bool) : Proc Pointer := proc do
  let start ← tempHead
  setLink start p
  prune start p null
  link start
where
  prune (prevP p lastKept : Pointer) : Proc Unit := proc do
    if p == null then return
    let t ← type p
    if t == hlistNode || t == vlistNode || t == ruleNode then setLink prevP (← newTopGlue splitTopSkip p)
    else if t == whatsitNode || t == markNode || t == insNode then prune p (← link p) lastKept
    else if t == glueNode || t == kernNode || t == penaltyNode then
      let next ← link p
      setLink p null
      setLink prevP next
      if !keeps then flushNodeList p
      else if lastKept == null then discPtr.set splitDiscards p
      else setLink lastKept p
      prune prevP next p
    else confusion "pruning"

/-! ## Steps shared with the page builder -/

/-- §973, §1000. The penalty for a break at node `p`, which follows `prevP`, or at the end of the list if `p` is null.
It is `infPenalty` if a break there is not legal. -/
def breakPenalty (prevP p : Pointer) (place : String) : Proc Int32 := proc do
  if p == null then return ejectPenalty
  let t ← type p
  if t == penaltyNode then return ← penalty p
  if t == glueNode then return if ← precedesBreak prevP then 0 else infPenalty
  if t == kernNode then
    let next ← link p
    if next == null then return infPenalty
    return if (← type next) == glueNode then 0 else infPenalty
  if t > markNode && t != whatsitNode then confusion place
  return infPenalty

/-- §975, §1007. The badness of a box of height `h` for what `sizes` describes, or `awfulBad` if that is too much. -/
@[inline] def boxBadness (sizes : Table) (h : Scaled) : TexM Int32 := do
  let height ← sizes.get 1
  if height < h then
    if (← sizes.get 3) != 0 || (← sizes.get 4) != 0 || (← sizes.get 5) != 0 then return 0
    return badness (h - height) (← sizes.get 2)
  let shrink ← sizes.get 6
  if height - h > shrink then return awfulBad
  return badness (height - h) shrink

/-- §974, §1005. The cost of a break with the badness `b` and the penalty `pi`, where `extra` counts like a penalty. -/
def breakCost (b pi extra : Int32) : Int32 :=
  if b == awfulBad then awfulBad
  else if pi <= ejectPenalty then pi
  else if b < infBad then b + pi + extra
  else deplorable

/-- §976, §1004. Adds the stretch and shrink of the glue or kern node `p` to `sizes`, and returns its width. If the
glue can shrink without limit, that is an error in what `place` and `what` name, and the node gets finite glue. -/
@[inline] def addGlueOrKern (sizes : Table) (p : Pointer) (place what : String) : TexM Scaled := do
  if (← type p) == kernNode then return ← width p
  let q ← gluePtr p
  let y ← stretch q
  let z ← shrink q
  sizes.modify (2 + (← stretchOrder q)) (· + y)
  sizes.modify 6 (· + z)
  if ← shrinksInfinitely q then
    printErr ("Infinite glue shrinkage found " ++ place)
    help #[what ++ " contains some infinitely",
      "shrinkable glue, e.g., `\\vss' or `\\vskip 0pt minus 1fil'.",
      "Such glue doesn't belong there; but you can safely proceed,",
      "since the offensive shrinkability has been made finite."]
    error
    let r ← newSpec q
    setShrinkOrder r normal
    deleteGlueRef q
    setGluePtr p r
    return ← width r
  width q

/-! ## Finding a break -/

/-- §970. The size of the part of a vertical list before the current node. -/
abbrev activeHeight : Table := activeWidth

/-- §970. Finds the best place to break the vertical list `p` for a box of height `h` and a depth of at most `d`, and
returns the node there, or null for the end of the list. The size of that box goes into `bestHeightPlusDepth`. -/
partial def vertBreak (p : Pointer) (h d : Scaled) : Proc Pointer := proc do
  doAllSix fun k => activeHeight.set k 0
  search p p 0 awfulBad null
where
  /-- §972–§974. Goes on from node `p`, which follows `prevP`. The last box before it has the depth `prevDp`, and the
  best break so far, at `best`, costs `leastCost`. -/
  search (prevP p : Pointer) (prevDp : Scaled) (leastCost : Int32) (best : Pointer) : Proc Pointer := proc do
    let mut leastCost := leastCost
    let mut best := best
    let pi ← breakPenalty prevP p "vertbreak"
    if pi < infPenalty then
      let cost := breakCost (← boxBadness activeHeight h) pi 0
      if cost <= leastCost then
        best := p
        leastCost := cost
        bestHeightPlusDepth.set ((← activeHeight.get 1) + prevDp)
      if cost == awfulBad || pi <= ejectPenalty then return best
    let t ← type p
    let depth ←
      if t == hlistNode || t == vlistNode || t == ruleNode then do
        let height ← height p
        activeHeight.modify 1 (· + prevDp + height)
        depth p
      else if ← isSizedWhatsit p then do
        let height ← height p
        activeHeight.modify 1 (· + prevDp + height)
        depth p
      else if t == glueNode || t == kernNode then do
        let w ← addGlueOrKern activeHeight p "in box being split" "The box you are \\vsplitting"
        activeHeight.modify 1 (· + prevDp + w)
        pure 0
      else pure prevDp
    if depth > d then activeHeight.modify 1 (· + depth - d)
    search p (← link p) (min depth d) leastCost best

/-! ## `\vsplit` -/

/-- §979. Notes the marks in the list from `p` on, and ends it before the node `stop`. -/
private partial def splitAt (p stop : Pointer) : Proc Unit := proc do
  if (← type p) == markNode then noteSplitMark p
  let next ← link p
  if next == stop then setLink p null else splitAt next stop

/-- §977. Splits a box of height `h` off the vertical list in box `n`, and returns it, or null if there is no such
list. The rest of the list stays in box `n`. -/
def vsplit (n : Int32) (h : Scaled) : Proc Pointer := proc do
  let v ← fetchBox n
  flushDiscards splitDiscards
  forgetSplitMarks
  if v == null then return null
  if (← type v) != vlistNode then
    printErr ""
    printEsc "vsplit"
    print " needs a "
    printEsc "vbox"
    help #["The box you are trying to split is an \\hbox.", "I can't split such a box, so I'll leave it alone."]
    error
    return null
  let stop ← vertBreak (← listPtr v) h (← splitMaxDepth.get)
  let first ← listPtr v
  if first == stop then setListPtr v null else splitAt first stop
  let rest ← prunePageTop stop ((← savingVdiscards.get) > 0)
  let first ← listPtr v
  freeNode v boxNodeSize
  changeBox n (← if rest == null then pure null else vpack rest 0 additional)
  vpackage first h exactly (← splitMaxDepth.get)

end Tex.Engine
