import Tex.Engine.Noads

/-!
# Displays in text of mixed directions

When a display interrupts a paragraph with explicit text directions, `\predisplaydirection` says which way the text
before it went, and the display goes on a line that is packed like the last line of that text. In extended mode a
*prototype* keeps what this takes: a box with the width, the shift and the glue of that line, around nothing but
`\leftskip` and `\rightskip`.
-/

namespace Tex.Engine

/-! ## Before a display -/

/-- What `\predisplaydirection` becomes: 1 if the text goes from left to right, -1 if it goes from right to left, and 0
if it has no explicit direction. -/
def directionBefore : Proc Int32 := proc do
  let stack ← lrSave.get
  if stack == null then return 0
  return if (← info stack) >= rCode then -1 else 1

/-- The prototype for the box around a display that follows the line `justBox`. -/
def displayPrototype : Proc Pointer := proc do
  let margin (skip : Param) : TexM Pointer := do
    if (← skip.get) == zeroGlue then newKern 0 else newParamGlue skip
  let right ← margin rightSkip
  let left ← margin leftSkip
  setLink left right
  let line ← justBox.get
  let j ← newNullBox
  setWidth j (← width line)
  setShiftAmount j (← shiftAmount line)
  setListPtr j left
  setGlueOrder j (← glueOrder line)
  setGlueSign j (← glueSign line)
  setGlueSet j (← glueSet line)
  return j

/-- Copies the list `p` after the item `h`, as far as it matters for how wide each item is, and puts the list `t` after
that. -/
partial def copyExtents (p h t : Pointer) : Proc Unit := proc do
  if p == null then setLink h t
  else
    let copy ← copyItem p
    if copy == null then copyExtents (← link p) h t
    else
      setLink h copy
      copyExtents (← link p) copy t
where
  /-- A copy of the item `p` without what is in it, or null if it takes no space. Margin kerns do not count here. -/
  copyItem (p : Pointer) : Proc Pointer := proc do
    if ← isCharNode p then return ← copyNode p
    let t ← type p
    if t == hlistNode || t == vlistNode then
      let r ← getNode boxNodeSize
      copyWords r p boxNodeSize
      setListPtr r null
      return r
    else if t == ligatureNode then
      let r ← getAvail
      copyWord r (ligChar p)
      return r
    else if t == glueNode then
      let r ← getNode smallNodeSize
      copyWords r p smallNodeSize
      addGlueRef (← gluePtr p)
      setLeaderPtr r null
      return r
    else if t == ruleNode || t == kernNode || t == mathNode || t == whatsitNode then copyNode p
    else return null

/-- Reverses what follows the math node `p` in the last line before a display, up to the end of the direction that
starts there. The rest of the line, which is a copy from then on, is left after `tempHead`. -/
partial def reverseRest (p : Pointer) : Proc Unit := proc do
  let start ← tempHead
  let rest ←
    if (← link start) == null then do
      copyExtents (← link p) start null
      link start
    else do
      let rest ← link p
      setLink p null
      flushNodeList (← link start)
      pure rest
  let edge ← newEdge (← curDir.get) 0
  curDir.set (← reflected)
  setLink start (← turn edge rest edge {})
where
  /-- Moves the items from `q` on to the front of `list`, and those after the end of the direction behind `edge`. -/
  turn (edge q list : Pointer) (unmatched : Unmatched) : Proc Pointer := proc do
    if q == null then return list
    let next ← link q
    let isMath ← if ← isCharNode q then pure false else pure ((← type q) == mathNode)
    let some unmatched ← if isMath then turnMathNode q unmatched else pure (some unmatched) |
      setWidth edge (← width q)
      setLink edge next
      freeNode q smallNodeSize
      return list
    setLink q list
    turn edge next q unmatched

/-- Follows the text direction through the math node `p` in the last line before a display. Returns the item to go on
after, or `none` if it is unclear how far the line extends. -/
def passDirection (p : Pointer) : TexM (Option Pointer) := do
  let kind ← subtype p
  if !(← mixesDirections) then return if kind >= lCode then none else some p
  let stack ← lrPtr.get
  if odd kind then
    if ← matchesTop stack p then lrPtr.set (← popEnd stack)
    else if kind > lCode then return none
    return some p
  lrPtr.set (← pushEnd stack (endOf kind))
  if kind / rCode == (← curDir.get) then return some p
  reverseRest p
  return some (← tempHead)

/-! ## The display -/

/-- The first and the last item of the line that box `b` has a display or an equation number in, which `b` is itself, or
has both of them in. In right-to-left text they trade places. -/
private def displayItems (b : Pointer) (isReversed : Bool) : TexM (Pointer × Pointer) := do
  if (← subtype b) == dlist then return (b, b)
  let first ← listPtr b
  freeNode b boxNodeSize
  if first == null then confusion "LR4"
  if !isReversed then return (first, ← lastInList first)
  let mut reversed := null
  let mut r := first
  while r != null do
    let next ← link r
    setLink r reversed
    reversed := r
    r := next
  return (reversed, first)

/-- Puts glue between the items `p` and `q` that takes back `margin`, which is glue for the parameter `skip`, and adds
`w`. -/
private def cancelGlue (skip : Param) (p q margin : Pointer) (w : Scaled) : Proc Unit := proc do
  let glue ← newSkipParam skip
  setLink p glue
  setLink glue q
  let old ← gluePtr margin
  let new ← gluePtr glue
  setStretchOrder new (← stretchOrder old)
  setShrinkOrder new (← shrinkOrder old)
  setWidth new (w - (← width old))
  setStretch new (-(← stretch old))
  setShrink new (-(← shrink old))

/-- Packs the box `p` with a display or an equation number into a line of width `z` that is shifted by `s`, like the
`prototype` unless that is null. The box goes `d` from the side where the text starts. -/
private def packDisplayLine (prototype p : Pointer) (d s z : Scaled) (isReversed : Bool) : Proc Pointer := proc do
  let rest := z - d - (← width p)
  let (before, after) := if isReversed then (rest, d) else (d, rest)
  let (b, before, after) ←
    if prototype == null then pure (null, before, after)
    else do
      let b ← copyNodeList prototype
      setHeight b (← height p)
      setDepth b (← depth p)
      let s := s - (← shiftAmount b)
      pure (b, before + s, after + (← width b) - z - s)
  let (first, last) ← displayItems p isReversed
  let left ← if b == null then newKern 0 else listPtr b
  let right ← if b == null then newKern 0 else link left
  let u ← newMath 0 endMCode
  if (← type right) == glueNode then
    cancelGlue rightSkip last u right after
    setLink u right
  else
    setWidth right after
    setLink right u
    setLink last right
  let u ← newMath 0 beginMCode
  if (← type left) == glueNode then
    cancelGlue leftSkip u first left before
    setLink left u
  else
    setWidth left before
    setLink left first
    setLink u left
    if b == null then
      let b ← hpack u 0 additional
      setShiftAmount b s
      return b
    setListPtr b u
  return b

/-- Appends the box `b` with a display or an equation number to the vertical list, `d` from the side where the text
before it started. The line is like the `prototype` unless that is null. -/
def appendDisplayLine (prototype b : Pointer) (d : Scaled) : Proc Unit := proc do
  let s ← displayIndent.get
  let direction ← preDisplayDirection.get
  if direction == 0 then
    setShiftAmount b (s + d)
    appendToVlist b
  else appendToVlist (← packDisplayLine prototype b d s (← displayWidth.get) (direction < 0))

end Tex.Engine
