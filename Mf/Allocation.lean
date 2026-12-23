import Mf.ShowTokens

/-!
# Allocating and freeing nodes (§158–§177)

Nodes of one word come from the top of `mem` and larger ones from the bottom, and the two regions grow towards each other.
The number of a capsule in a transcript is where it is in `mem`, and that depends on every allocation before it, so these
procedures allocate and free in the same order as `mf.web`.
-/

namespace Mf

open Tex

private def memoryOverflow : Proc Unit := proc do overflow "main memory size" ((← config (·.memMax)) + 1 - memMin)

/-! ## One-word nodes (§161–§165, §177) -/

/-- §163. Returns a one-word node whose `link` is null. -/
def getAvail : Proc Pointer := proc do
  let mut p ← avail.get
  if p != null then avail.set (← link p)
  else if (← memEnd.get) < (← config (·.memMax)) then
    memEnd.incr
    p := ← memEnd.get
  else
    hiMemMin.decr
    p := ← hiMemMin.get
    if p <= (← loMemMax.get) then
      runaway
      memoryOverflow
  setLink p null
  dynUsed.incr
  return p

/-- §164 -/
def freeAvail (p : Pointer) : Proc Unit := proc do
  setLink p (← avail.get)
  avail.set p
  dynUsed.decr

/-- §177. Frees the list `p` of one-word nodes, up to `sentinel` or to a larger node. -/
partial def flushList (p : Pointer) : Proc Unit := proc do
  if p >= (← hiMemMin.get) && p != (← sentinel) then flushFrom p 1
where
  /-- `q` is node number `count` of the list. -/
  flushFrom (q count : Int32) : Proc Unit := proc do
    let r ← link q
    if r >= (← hiMemMin.get) && r != (← sentinel) then flushFrom r (count + 1)
    else
      setLink q (← avail.get)
      avail.set p
      dynUsed.modify (· - count)

/-! ## Nodes of several words (§166–§174) -/

/-- §169. Merges the free nodes that start at `q` into the one before them, and returns the first word in use. -/
private partial def absorbFree (q : Pointer) : Proc Pointer := proc do
  if !(← isEmpty q) then return q
  let t ← rlink q
  if q == (← rover.get) then rover.set t
  let s ← llink q
  setLlink t s
  setRlink s t
  absorbFree (q + (← nodeSize q))

/-- §167. Asked for this many words, `getNode` merges all neighbouring free nodes and returns `maxHalfword`. -/
private def everything : Int32 := 0x40000000

/-- §167. Returns a node of `s` words, from the first free node after `rover` that is large enough. Its `link` is null. -/
partial def getNode (s : Int32) : Proc Pointer := proc do search (← rover.get)
where
  search (p : Pointer) : Proc Pointer := proc do
    let q ← absorbFree (p + (← nodeSize p))
    let r := q - s
    if r > p + 1 then
      setNodeSize p (r - p)
      rover.set p
      return ← found r
    if r == p && (← rlink p) != p then
      let next ← rlink p
      let t ← llink p
      rover.set next
      setLlink next t
      setRlink t next
      return ← found p
    setNodeSize p (q - p)
    let next ← rlink p
    if next != (← rover.get) then search next
    else if s == everything then return maxHalfword
    else if (← loMemMax.get) + 2 < (← hiMemMin.get) then
      grow
      search (← rover.get)
    else
      memoryOverflow
      return null
  found (r : Pointer) : Proc Pointer := proc do
    setLink r null
    varUsed.modify (· + s)
    return r
  /-- §168. Moves the boundary of the region for nodes of several words up by up to 1000 words. -/
  grow : Proc Unit := proc do
    let q ← loMemMax.get
    let gap := (← hiMemMin.get) - q
    let t := if gap >= 1998 then q + 1000 else q + 1 + gap / 2
    let next ← rover.get
    let p ← llink next
    setRlink p q
    setLlink next q
    setRlink q next
    setLlink q p
    setLink q emptyFlag
    setNodeSize q (t - q)
    loMemMax.set t
    setLink t null
    setInfo t null
    rover.set q

/-- §172. Frees a node of `s` words. -/
def freeNode (p : Pointer) (s : Int32) : Proc Unit := proc do
  setNodeSize p s
  setLink p emptyFlag
  let next ← rover.get
  let q ← llink next
  setLlink p q
  setRlink p next
  setLlink next p
  setRlink q p
  varUsed.modify (· - s)

/-- §173. Sorts the free nodes by location, so that a base is as compact as possible. -/
partial def sortAvail : Proc Unit := proc do
  discard (getNode everything)
  let first ← rover.get
  let p ← rlink first
  setRlink first maxHalfword
  insertUntil first p
  linkBack (← rover.get)
where
  /-- §174. Sorts the nodes from `p` up to `stop` into the list at `rover`. -/
  insertUntil (stop p : Pointer) : Proc Unit := proc do
    if p == stop then return
    let next ← rlink p
    let first ← rover.get
    if p < first then
      setRlink p first
      rover.set p
    else
      let q ← lastBefore p first
      setRlink p (← rlink q)
      setRlink q p
    insertUntil stop next
  lastBefore (p q : Pointer) : Proc Pointer := proc do
    let next ← rlink q
    if next < p then lastBefore p next else return q
  linkBack (p : Pointer) : Proc Unit := proc do
    let next ← rlink p
    if next == maxHalfword then
      setRlink p (← rover.get)
      setLlink (← rover.get) p
    else
      setLlink next p
      linkBack next

/-- The last node of the list `p`. -/
partial def lastNode (p : Pointer) : Proc Pointer := proc do
  let next ← link p
  if next == null then return p else lastNode next

/-- §177. Frees the list `p` of nodes of one or two words. -/
partial def flushNodeList (p : Pointer) : Proc Unit := proc do
  if p != null then
    let q ← link p
    if p < (← hiMemMin.get) then freeNode p 2 else freeAvail p
    flushNodeList q

end Mf
