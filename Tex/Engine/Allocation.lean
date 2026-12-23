import Tex.Engine.Display

/-!
# Allocating, copying and freeing nodes

`\tracingstats` prints how much memory is in use, and where a node lands depends on every allocation before it, so
these procedures allocate and free in the same order as `tex.web`.
-/

namespace Tex.Engine

/-! ## One-word nodes (§119–§123) -/

private def memoryOverflow : Proc Unit := proc do overflow "main memory size" ((← config (·.memMax)) + 1 - memMin)

/-- §120. Returns a one-word node whose `link` is null. It has the place of the last token. -/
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
  takePlace p
  return p

/-- §122. Does the same as `getAvail` without a call if there is a free node, but leaves the node's place to the caller. -/
@[inline] def fastGetAvail {ρ : Type} [CellValue ρ] : Body ρ Pointer := do
  let p ← avail.get
  if p == null then getAvail
  else
    avail.set (← link p)
    setLink p null
    dynUsed.incr
    return p

/-- §121 -/
def freeAvail (p : Pointer) : Proc Unit := proc do
  setLink p (← avail.get)
  avail.set p
  dynUsed.decr

/-- §123. Frees a list of one-word nodes. -/
partial def flushList (p : Pointer) : Proc Unit := proc do
  if p != null then flushFrom p 1
where
  /-- `q` is node number `count` of the list. -/
  flushFrom (q count : Int32) : Proc Unit := proc do
    let r ← link q
    if r != null then flushFrom r (count + 1)
    else
      setLink q (← avail.get)
      avail.set p
      dynUsed.modify (· - count)

/-! ## Nodes of several words (§124–§132) -/

/-- §127. Merges the free nodes that start at `q` into the one before them, and returns the first word in use. -/
private partial def absorbFree (q : Pointer) : Proc Pointer := proc do
  if !(← isEmpty q) then return q
  let t ← rlink q
  if q == (← rover.get) then rover.set t
  let s ← llink q
  setLlink t s
  setRlink s t
  absorbFree (q + (← nodeSize q))

/-- §125. Asked for this many words, `getNode` merges all neighbouring free nodes and returns `maxHalfword`. -/
private def everything : Int32 := 0x40000000

/-- §125. Returns a node of `s` words, from the first free node after `rover` that is large enough. -/
partial def getNode (s : Int32) : Proc Pointer := proc do search (← rover.get)
where
  search (p : Pointer) : Proc Pointer := proc do
    let q ← absorbFree (p + (← nodeSize p))
    let r := q - s
    if r > p + 1 then
      setNodeSize p (r - p)
      rover.set p
      return ← found r
    let next ← rlink p
    if r == p && next != p then
      let t ← llink p
      rover.set next
      setLlink next t
      setRlink t next
      return ← found p
    setNodeSize p (q - p)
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
    if ← writesSynctex.get then setNodeSource r (← curFile.get) (← line.get)
    return r
  /-- §126. Moves the boundary of the region for nodes of several words up by up to 1000 words. -/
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

/-- §130. Frees a node of `s` words. -/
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

/-- §131. Sorts the free nodes by location, so that a format is as compact as possible. -/
partial def sortAvail : Proc Unit := proc do
  discard (getNode everything)
  let first ← rover.get
  let p ← rlink first
  setRlink first maxHalfword
  insertUntil first p
  linkBack (← rover.get)
where
  /-- §132. Sorts the nodes from `p` up to `stop` into the list at `rover`. -/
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

/-- §164. Sets up memory with its static words and one free node of 1000 words. -/
def initializeMemory : Proc Unit := proc do
  for k in upTo (memBot + 1) loMemStatMax do setRight k 0
  for glue in [zeroGlue, filGlue, fillGlue, ssGlue, filNegGlue] do
    setGlueRefCount glue (null + 1)
    setKind glue normal normal
  setStretch filGlue unity
  setStretchOrder filGlue fil
  setStretch fillGlue unity
  setStretchOrder fillGlue fill
  setStretch ssGlue unity
  setStretchOrder ssGlue fil
  setShrink ssGlue unity
  setShrinkOrder ssGlue fil
  setStretch filNegGlue (-unity)
  setStretchOrder filNegGlue fil
  let free := loMemStatMax + 1
  rover.set free
  setLink free emptyFlag
  setNodeSize free 1000
  setLlink free free
  setRlink free free
  loMemMax.set (free + 1000)
  setLink (free + 1000) null
  setInfo (free + 1000) null
  let top ← config (·.memTop)
  for k in upTo (← hiMemStatMin) top do copyWord k (free + 1000)
  avail.set null
  memEnd.set top
  hiMemMin.set (← hiMemStatMin)
  varUsed.set (loMemStatMax + 1 - memBot)
  dynUsed.set hiMemStatUsage

/-! ## References (§200–§203) -/

@[inline] def addTokenRef (p : Pointer) : TexM Unit := do setTokenRefCount p ((← tokenRefCount p) + 1)
/-- §200. Drops a reference to a token list, and frees it with the last one. -/
def deleteTokenRef (p : Pointer) : Proc Unit := proc do
  let count ← tokenRefCount p
  if count == null then flushList p else setTokenRefCount p (count - 1)

@[inline] def addGlueRef (p : Pointer) : TexM Unit := do setGlueRefCount p ((← glueRefCount p) + 1)
/-- §201. Drops a reference to a glue specification, and frees it with the last one. -/
def deleteGlueRef (p : Pointer) : Proc Unit := proc do
  let count ← glueRefCount p
  if count == null then freeNode p glueSpecSize else setGlueRefCount p (count - 1)

/-- Drops a reference to the action of a link, and frees it with the last one. -/
def releaseAction (p : Pointer) : Proc Unit := proc do
  let count ← actionRefCount p
  if count != 0 then return ← setActionRefCount p (count - 1)
  if (← actionFile p) != null then deleteTokenRef (← actionFile p)
  if (← actionIsName p) == 1 then deleteTokenRef (← actionId p)
  if (← actionText p) != null then deleteTokenRef (← actionText p)
  if (← actionElementKind p) == 1 then deleteTokenRef (← actionElement p)
  freeNode p actionNodeSize

/-- Calls `tokens` and `action` for the token lists and the action that a whatsit of pdfTeX's refers to. -/
@[inline] private def forReferences (p : Pointer) (kind : Int32) (tokens action : Pointer → TexM Unit) :
    TexM Unit := do
  if kind == pdfLiteralNode || kind == pdfColorstackNode || kind == pdfSetmatrixNode then
    if (← pdfText p) != null then tokens (← pdfText p)
  else if kind == pdfAnnotNode || kind == pdfStartLinkNode then
    if (← pdfAttributes p) != null then tokens (← pdfAttributes p)
    if kind == pdfStartLinkNode then action (← linkAction p)
  else if kind == pdfDestNode then
    if (← idIsName p) == 1 then tokens (← pdfId p)
  else if kind == pdfThreadNode || kind == pdfStartThreadNode then
    if (← idIsName p) == 1 then tokens (← pdfId p)
    if (← pdfAttributes p) != null then tokens (← pdfAttributes p)

private def releasePdfWhatsit (p : Pointer) (kind : Int32) : Proc Unit := proc do
  forReferences p kind (deleteTokenRef ·) (releaseAction ·)
private def sharePdfWhatsit (p : Pointer) (kind : Int32) : Proc Unit := proc do
  forReferences p kind addTokenRef fun action => do setActionRefCount action ((← actionRefCount action) + 1)

/-! ## Making nodes (§136–§159, §686–§689) -/

/-- §136 -/
def newNullBox : Proc Pointer := proc do
  let p ← getNode boxNodeSize
  setKind p hlistNode 0
  for k in upTo 1 6 do
    setRight (p + k) 0
    setLeft (p + k) 0
  return p

/-- §139. A rule whose dimensions are all still to be supplied. -/
def newRule : Proc Pointer := proc do
  let p ← getNode ruleNodeSize
  setKind p ruleNode 0
  notePlace (p + 2)
  setWidth p nullFlag
  setDepth p nullFlag
  setHeight p nullFlag
  return p

/-- §144. A ligature of font `f` that was made from the characters in the list `q`. -/
def newLigature (f c : Int32) (q : Pointer) : Proc Pointer := proc do
  let p ← getNode smallNodeSize
  setKind p ligatureNode 0
  setKind (ligChar p) f c
  if q == null then notePlace (ligChar p) else copyPlace (ligChar p) q
  setLigPtr p q
  return p

/-- §144 -/
def newLigItem (c : Int32) : Proc Pointer := proc do
  let p ← getNode smallNodeSize
  setCharacter p c
  setLigPtr p null
  return p

/-- §145 -/
def newDisc : Proc Pointer := proc do
  let p ← getNode smallNodeSize
  setKind p discNode 0
  setPreBreak p null
  setPostBreak p null
  return p

/-- §147 -/
def newMath (w : Scaled) (s : Int32) : Proc Pointer := proc do
  let p ← getNode smallNodeSize
  setKind p mathNode s
  setWidth p w
  return p

/-- §151. A copy of the glue specification `p` with one reference. -/
def newSpec (p : Pointer) : Proc Pointer := proc do
  let q ← getNode glueSpecSize
  setInfo q (← info p)
  setGlueRefCount q null
  setWidth q (← width p)
  setStretch q (← stretch p)
  setShrink q (← shrink p)
  return q

/-- §153. A glue node that refers to the specification `q`. -/
def newGlue (q : Pointer) : Proc Pointer := proc do
  let p ← getNode smallNodeSize
  setKind p glueNode normal
  setLeaderPtr p null
  setGluePtr p q
  addGlueRef q
  return p

/-- §149. The subtype of glue that comes from a parameter. -/
@[inline] def glueSubtype (param : Param) : Int32 := param.loc - glueBase + 1

/-- §152. A glue node for a glue parameter. -/
def newParamGlue (param : Param) : Proc Pointer := proc do
  let p ← newGlue (← param.get)
  setSubtype p (glueSubtype param)
  return p

/-- §154. A glue node for a copy of a glue parameter, which is left in `tempPtr` to be changed. -/
def newSkipParam (param : Param) : Proc Pointer := proc do
  let q ← newSpec (← param.get)
  tempPtr.set q
  let p ← newGlue q
  setGlueRefCount q null
  setSubtype p (glueSubtype param)
  return p

/-- §156 -/
def newKern (w : Scaled) : Proc Pointer := proc do
  let p ← getNode smallNodeSize
  setKind p kernNode normal
  setWidth p w
  return p

/-- §158 -/
def newPenalty (m : Int32) : Proc Pointer := proc do
  let p ← getNode smallNodeSize
  setKind p penaltyNode 0
  setPenalty p m
  return p

/-- §686 -/
def newNoad : Proc Pointer := proc do
  let p ← getNode noadSize
  setKind p ordNoad normal
  for k in upTo 1 3 do
    setLink (p + k) empty
    setInfo (p + k) null
  return p

/-- §688 -/
def newStyle (s : Int32) : Proc Pointer := proc do
  let p ← getNode styleNodeSize
  setKind p styleNode s
  setWidth p 0
  setDepth p 0
  return p

/-- §689 -/
def newChoice : Proc Pointer := proc do
  let p ← getNode styleNodeSize
  setKind p choiceNode 0
  for k in upTo 1 2 do
    setLink (p + k) null
    setInfo (p + k) null
  return p

/-! ## Freeing lists of nodes (§202, §698, §1358) -/

mutual

/-- §202. Frees a list of nodes and whatever nothing else refers to in it. -/
partial def flushNodeList (p : Pointer) : Proc Unit := proc do
  if p == null then return
  let q ← link p
  if ← isCharNode p then freeAvail p else flushNode p
  flushNodeList q

private partial def flushNode (p : Pointer) : Proc Unit := proc do
  let t ← type p
  if t == glueNode then
    deleteGlueRef (← gluePtr p)
    flushNodeList (← leaderPtr p)
    freeNode p smallNodeSize
  else if t == kernNode || t == mathNode || t == penaltyNode then freeNode p smallNodeSize
  else if t == marginKernNode then freeNode p marginKernSize
  else if t == hlistNode || t == vlistNode || t == unsetNode then
    flushNodeList (← listPtr p)
    freeNode p boxNodeSize
  else if t == ruleNode then freeNode p ruleNodeSize
  else if t == insNode then
    flushNodeList (← insPtr p)
    deleteGlueRef (← splitTopPtr p)
    freeNode p insNodeSize
  else if t == whatsitNode then
    let kind ← subtype p
    if kind == writeNode || kind == specialNode then deleteTokenRef (← right (p + 1))
    else if kind == wordNode then releaseWord p
    else if kind > languageNode then releasePdfWhatsit p kind
    freeNode p (whatsitSize kind)
  else if t == ligatureNode then
    flushNodeList (← ligPtr p)
    freeNode p smallNodeSize
  else if t == markNode then
    deleteTokenRef (← markPtr p)
    freeNode p smallNodeSize
  else if t == discNode then
    flushNodeList (← preBreak p)
    flushNodeList (← postBreak p)
    freeNode p smallNodeSize
  else if t == adjustNode then
    flushNodeList (← adjustPtr p)
    freeNode p smallNodeSize
  else if t == styleNode then freeNode p styleNodeSize
  else if t == choiceNode then
    flushNodeList (← left (p + 1))
    flushNodeList (← right (p + 1))
    flushNodeList (← left (p + 2))
    flushNodeList (← right (p + 2))
    freeNode p styleNodeSize
  else if t == fractionNoad then
    flushNodeList (← info (p + 2))
    flushNodeList (← info (p + 3))
    freeNode p fractionNoadSize
  else if t == leftNoad || t == rightNoad then freeNode p noadSize
  else if t >= ordNoad && t < leftNoad then
    for k in upTo 1 3 do
      if (← link (p + k)) >= subBox then flushNodeList (← info (p + k))
    freeNode p (if t == radicalNoad then radicalNoadSize else if t == accentNoad then accentNoadSize else noadSize)
  else confusion "flushing"

end

/-! ## Copying lists of nodes (§203–§206, §1357) -/

/-- §205. Copies the first `n` words of a node. -/
def copyWords (r p n : Int32) : Proc Unit := proc do
  for k in downTo (n - 1) 0 do copyWord (r + k) (p + k)

/-- Makes the copy `r` of the node `p` come from where `p` does. SyncTeX has this for boxes, glue, kerns, formulas and
penalties. The copy of a rule comes from where it is made. -/
@[inline] private def copySource (r p : Pointer) : TexM Unit := do
  if ← writesSynctex.get then setNodeSource r (← nodeFile p) (← nodeLine p)

mutual

/-- §204. Copies a list of nodes, sharing its glue specifications and token lists. -/
partial def copyNodeList (p : Pointer) : Proc Pointer := proc do
  let h ← getAvail
  copyAfter h p
  let q ← link h
  freeAvail h
  return q

private partial def copyAfter (q p : Pointer) : Proc Unit := proc do
  if p == null then setLink q null
  else
    let r ← copyNode p
    setLink q r
    copyAfter r (← link p)

/-- §205, §206. Copies one node, with the lists in it. -/
partial def copyNode (p : Pointer) : Proc Pointer := proc do
  if ← isCharNode p then
    let r ← getAvail
    copyCharacter r p
    return r
  let t ← type p
  if t == hlistNode || t == vlistNode || t == unsetNode then
    let r ← getNode boxNodeSize
    copySource r p
    copyWord (r + 6) (p + 6)
    copyWord (r + 5) (p + 5)
    setListPtr r (← copyNodeList (← listPtr p))
    copyWords r p 5
    return r
  else if t == ruleNode then
    let r ← getNode ruleNodeSize
    copyWords r p ruleNodeSize
    copyPlace (r + 2) (p + 2)
    return r
  else if t == insNode then
    let r ← getNode insNodeSize
    copyWord (r + 4) (p + 4)
    addGlueRef (← splitTopPtr p)
    setInsPtr r (← copyNodeList (← insPtr p))
    copyWords r p (insNodeSize - 1)
    return r
  else if t == whatsitNode then
    let kind ← subtype p
    let size := whatsitSize kind
    let r ← getNode size
    if kind == writeNode || kind == specialNode then addTokenRef (← right (p + 1))
    else if kind > languageNode then sharePdfWhatsit p kind
    copyWords r p size
    copyPlace (r + 1) (p + 1)
    if kind == wordNode then setWord r (← wordFont p) (← wordAt p)
    return r
  else if t == glueNode then
    let r ← getNode smallNodeSize
    copySource r p
    addGlueRef (← gluePtr p)
    setGluePtr r (← gluePtr p)
    setLeaderPtr r (← copyNodeList (← leaderPtr p))
    copyWord r p
    return r
  else if t == kernNode || t == mathNode || t == penaltyNode then
    let r ← getNode smallNodeSize
    copySource r p
    copyWords r p smallNodeSize
    return r
  else if t == marginKernNode then
    let r ← getNode marginKernSize
    copyWords r p marginKernSize
    return r
  else if t == ligatureNode then
    let r ← getNode smallNodeSize
    copyCharacter (ligChar r) (ligChar p)
    setLigPtr r (← copyNodeList (← ligPtr p))
    copyWord r p
    return r
  else if t == discNode then
    let r ← getNode smallNodeSize
    setPreBreak r (← copyNodeList (← preBreak p))
    setPostBreak r (← copyNodeList (← postBreak p))
    copyWord r p
    return r
  else if t == markNode then
    let r ← getNode smallNodeSize
    addTokenRef (← markPtr p)
    copyWords r p smallNodeSize
    return r
  else if t == adjustNode then
    let r ← getNode smallNodeSize
    setAdjustPtr r (← copyNodeList (← adjustPtr p))
    copyWord r p
    return r
  else
    confusion "copying"
    return null

end

end Tex.Engine
