import Tex.Engine.MathMode
import Tex.Engine.Preambles

/-!
# Alignments (§785–§812)

An alignment is made in two steps. While TeX reads it, each row becomes an unset box, which holds an unset box for each
entry and the glue between them. At the end the sizes of the columns are final, and all the unset boxes are set to them.
The columns of a `\valign` have heights where those of an `\halign` have widths.
-/

namespace Tex.Engine

/-! ## Beginning rows and columns (§786–§788) -/

/-- §787. Enters the level for the next entry of a row, whose first column is `p`. -/
private def initSpan (p : Pointer) : Proc Unit := proc do
  pushNest
  if (← mode.get) == -hmode then spaceFactor.set 1000
  else
    prevDepth.set (← pdfIgnoredDimen.get)
    normalParagraph
  curSpan.set p

/-- §786. Enters the levels for a row and for its first entry. -/
private def initRow : Proc Unit := proc do
  pushNest
  mode.modify (-hmode - vmode - ·)
  if (← mode.get) == -hmode then spaceFactor.set 0 else prevDepth.set 0
  let glue ← preamble
  tailAppend (← newTabSkip (← gluePtr glue))
  let p ← link glue
  curAlign.set p
  curTail.set (← curHead.get)
  initSpan p

/-- §788. Begins a column with the first part of its template, unless the current token is `\omit`. -/
private def initCol : Proc Unit := proc do
  let p ← curAlign.get
  let cmd ← curCmd.get
  setExtraInfo p cmd
  if cmd == omitCmd then alignState.set 0
  else
    backInput
    beginTokenList (← uPart p) uTemplate

/-! ## The final sizes of the columns (§801–§804) -/

/-- §802. Makes column `q` and the glue after it 0 wide, since every entry in the column goes on beyond it. -/
private def nullifyColumn (q : Pointer) : Proc Unit := proc do
  setWidth q 0
  let r ← link q
  let s ← gluePtr r
  if s != zeroGlue then
    addGlueRef zeroGlue
    deleteGlueRef s
    setGluePtr r zeroGlue

/-- §803. Takes the width of column `q` and of the glue after it off the widths of the entries that begin in `q` and
span more columns. The rest of each is a width for entries that begin in the next column, `p`. -/
private partial def mergeSpans (q p : Pointer) : Proc Unit := proc do
  let t := (← width q) + (← width (← gluePtr (← link q)))
  let r ← info q
  setInfo (← endSpan) p
  merge t r (← endSpan) 1
where
  /-- §803. Puts span node `r` into the list of `p`, of which the nodes up to `s` come before it, and goes on with the
  node after `r`. The node after `s` spans `n - 1` columns beyond `p`. -/
  merge (t : Scaled) (r s : Pointer) (n : Int32) : Proc Unit := proc do
    let count ← link r
    let v ← info s
    if count > n then merge t r v ((← link (← info v)) + 1)
    else
      let u ← info r
      let w := (← width r) - t
      let s ←
        if count < n then do
          setWidth r w
          setInfo r v
          setInfo s r
          setLink r (count - 1)
          pure r
        else do
          if w > (← width v) then setWidth v w
          freeNode r spanNodeSize
          pure s
      if u != (← endSpan) then merge t u s n

/-- §801. Decides the widths of the columns from `q` on, and turns their alignrecords into empty unset boxes. -/
private partial def settleColumns (q : Pointer) : Proc Unit := proc do
  flushList (← uPart q)
  flushList (← vPart q)
  let p ← link (← link q)
  if (← width q) == nullFlag then nullifyColumn q
  if (← info q) != (← endSpan) then mergeSpans q p
  setKind q unsetNode 0
  setHeight q 0
  setDepth q 0
  setGlueOrder q normal
  setGlueSign q normal
  setGlueStretch q 0
  setGlueShrink q 0
  if p != null then settleColumns p

/-- §804. Exchanges the width and the height of each column from `q` on. -/
private partial def swapSizes (q : Pointer) : Proc Unit := proc do
  let w ← width q
  setWidth q (← height q)
  setHeight q w
  let p ← link (← link q)
  if p != null then swapSizes p

/-- §804. Packs the preamble into a box of the size that was asked for, which decides how its glue is set. -/
private def packPreamble : Proc Pointer := proc do
  savePtr.modify (· - 2)
  packBeginLine.set (-(← modeLine.get))
  let list ← preamble
  let p ←
    if (← mode.get) == -vmode then do
      let rule ← overfullRule.get
      overfullRule.set 0
      let p ← hpack list (← saved 1) (← saved 0)
      overfullRule.set rule
      pure p
    else do
      swapSizes (← link list)
      let p ← vpack list (← saved 1) (← saved 0)
      swapSizes (← link list)
      pure p
  packBeginLine.set 0
  return p

/-!
## Setting the rows (§805–§811)

Here `p` is the preamble as a box, and `o` is how far a displayed alignment is indented.
-/

/-- §806. Extends the rule `q`, which comes after `s`, to the boundaries of the alignment. Returns the node that is then
in its place. -/
private def extendRule (p : Pointer) (o : Scaled) (s q : Pointer) : Proc Pointer := proc do
  if isRunning (← width q) then setWidth q (← width p)
  if isRunning (← height q) then setHeight q (← height p)
  if isRunning (← depth q) then setDepth q (← depth p)
  if o == 0 then return q
  let r ← link q
  setLink q null
  let b ← hpack q 0 additional
  setShiftAmount b o
  setLink b r
  setLink s b
  return b

/-- §809. The size of glue with specification `v` in the preamble. -/
private def setSize (p v : Pointer) : Proc Scaled := proc do
  let w ← width v
  let sign ← glueSign p
  let order ← glueOrder p
  if sign == stretching && (← stretchOrder v) == order then
    return w + round ((← glueSet p) * (← stretch v).toFloat)
  if sign == shrinking && (← shrinkOrder v) == order then
    return w - round ((← glueSet p) * (← shrink v).toFloat)
  return w

/-- §808, §809. Appends glue and an empty box to the list that ends at `u` for each of the `n` columns after `s`.
Returns the last of these columns, `t` plus their size, and the new end of the list. -/
private partial def appendBlanks (p : Pointer) (n : Int32) (s : Pointer) (t : Scaled) (u : Pointer) :
    TexM (Pointer × Scaled × Pointer) := do
  if n == 0 then return (s, t, u)
  let glue ← link s
  let v ← gluePtr glue
  let r ← newTabSkip v
  setLink u r
  let t := t + (← setSize p v)
  let s ← link glue
  let b ← newNullBox
  setLink r b
  let w ← width s
  if (← mode.get) == -vmode then setWidth b w
  else
    setType b vlistNode
    setHeight b w
  appendBlanks p (n - 1) s (t + w) b

/-- §810, §811. Sets the glue in the unset box `r` so that its size changes from `x` to `t`. -/
private def setGlue (r : Pointer) (x t : Scaled) : Proc Unit := proc do
  if t == x then
    setGlueSign r normal
    setGlueOrder r normal
    setGlueSet r 0
  else if t > x then
    setGlueSign r stretching
    let available ← glueStretch r
    setGlueSet r (if available == 0 then 0 else (t - x).toFloat / available.toFloat)
  else
    let order ← glueSign r
    setGlueOrder r order
    setGlueSign r shrinking
    let available ← glueShrink r
    setGlueSet r <|
      if available == 0 then 0
      else if order == normal && x - t > available then 1
      else (x - t).toFloat / available.toFloat

/-- §808, §810, §811. Turns the unset box `r` in the row `q` into a box of size `w`, with its glue set for size `t`. -/
private def setEntry (q r : Pointer) (w t : Scaled) : Proc Unit := proc do
  if (← mode.get) == -vmode then
    setHeight r (← height q)
    setDepth r (← depth q)
    setGlue r (← width r) t
    setWidth r w
    setType r hlistNode
  else
    setWidth r (← width q)
    setGlue r (← height r) t
    setHeight r w
    setType r vlistNode
  setShiftAmount r 0

/-- §807, §808. Sets the entries of the row `q` from `r` on, the first of which begins in column `s`. An entry that
spans columns gets the size of its first, and is followed by empty boxes for the others. -/
private partial def setEntries (p q r s : Pointer) : Proc Unit := proc do
  let w ← width s
  let start ← holdHead
  let (s, t, u) ← appendBlanks p (← spanCount r) s w start
  setEntry q r w t
  setSubtype r 0
  let r ←
    if u == start then pure r
    else do
      setLink u (← link r)
      setLink r (← link start)
      pure u
  let r ← link (← link r)
  if r != null then setEntries p q r (← link (← link s))

/-- §807. Sets the row `q`. -/
private def setRow (p : Pointer) (o : Scaled) (q : Pointer) : Proc Unit := proc do
  if (← mode.get) == -vmode then
    setType q hlistNode
    setWidth q (← width p)
    if (← nest.get (8 * ((← nestPtr.get) - 1))) == mmode then setSubtype q dlist
  else
    setType q vlistNode
    setHeight q (← height p)
  setGlueOrder q (← glueOrder p)
  setGlueSign q (← glueSign p)
  setGlueSet q (← glueSet p)
  setShiftAmount q o
  setEntries p q (← link (← listPtr q)) (← link (← listPtr p))

/-- §805. Sets the rows after node `s`, and extends the rules between them. -/
private partial def setRows (p : Pointer) (o : Scaled) (s : Pointer) : Proc Unit := proc do
  let q ← link s
  if q == null then return
  if ← isCharNode q then setRows p o q
  else if (← type q) == unsetNode then
    setRow p o q
    setRows p o q
  else if (← type q) == ruleNode then setRows p o (← extendRule p o s q)
  else setRows p o q

/-! ## Beginning and finishing an alignment (§774, §785, §800, §812) -/

/-- §812. Leaves the level of the alignment, and puts its rows into the list around it. -/
private def insertRows : Proc Unit := proc do
  let auxRight' ← auxRight.get
  let auxLeft' ← auxLeft.get
  let p ← link (← head.get)
  let q ← tail.get
  popNest
  if (← mode.get) == mmode then finishDisplayedAlignment p q auxRight'
  else
    auxRight.set auxRight'
    auxLeft.set auxLeft'
    setLink (← tail.get) p
    if p != null then tail.set q
    if (← mode.get) == vmode then buildPage

/-- §800. Finishes an alignment at the right brace that ends it. -/
def finAlign : Proc Unit := proc do
  if (← curGroup.get) != alignGroup then confusion "align1"
  unsave
  if (← curGroup.get) != alignGroup then confusion "align0"
  unsave
  let o ← if (← nest.get (8 * ((← nestPtr.get) - 1))) == mmode then displayIndent.get else pure 0
  settleColumns (← link (← preamble))
  let p ← packPreamble
  setRows p o (← head.get)
  flushNodeList p
  popAlignment
  insertRows

/-- §785, §791. Reads the first token of an entry, without expanding a `\protected` macro. -/
private partial def getEntryStart : Proc Unit := proc do
  getXOrProtected
  if (← curCmd.get) == spacerCmd then getEntryStart

/-- §785. Looks at what comes after a `\cr`, and begins a row or a `\noalign`, or finishes the alignment. -/
partial def alignPeek : Proc Unit := proc do
  alignState.set 1000000
  getEntryStart
  let cmd ← curCmd.get
  if cmd == noAlignCmd then
    scanLeftBrace
    newSaveLevel noAlignGroup
    if (← mode.get) == -vmode then normalParagraph
  else if cmd == rightBraceCmd then finAlign
  else if cmd == carRetCmd && (← curChr.get) == crCrCode then alignPeek
  else
    initRow
    initCol

/-- §774, §799. Goes on after a `\cr` with `\everycr` and whatever comes then. -/
private def afterCr : Proc Unit := proc do
  if (← everyCr.get) != null then beginTokenList (← everyCr.get) everyCrText
  alignPeek

/-- §776. Complains about an `\halign` that is not all there is in a display, and throws the rest away. -/
private def improperHalign : Proc Unit := proc do
  printErr "Improper "
  printEsc "halign"
  print " inside $$'s"
  help #["Displays can use special alignments (like \\eqalignno)",
    "only if nothing but the alignment itself is between $$'s.",
    "So I've deleted the formulas that preceded this alignment."]
  error
  flushMath

/-- §774–§776. Begins an alignment at the `\halign` or `\valign` that has been read. -/
def initAlign : Proc Unit := proc do
  let cs ← curCs.get
  pushAlignment
  alignState.set (-1000000)
  if (← mode.get) == mmode then
    if (← tail.get) != (← head.get) || (← incompleatNoad.get) != null then improperHalign
  pushNest
  let m ← mode.get
  if m == mmode then
    mode.set (-vmode)
    prevDepth.set (← nest.get (8 * ((← nestPtr.get) - 2) + 5))
  else if m > 0 then mode.set (-m)
  scanSpec alignGroup false
  scanPreamble cs
  newSaveLevel alignGroup
  afterCr

/-! ## Finishing columns and rows (§791–§799) -/

/-- §792. Decides what comes after the last column of the preamble, which the glue `q` ends, when the row goes on.
Returns the next column, or null after changing the current token to `\cr`. -/
private def pastLastColumn (q : Pointer) : Proc Pointer := proc do
  if (← curLoop.get) != null then return ← lengthenPreamble q
  printErr "Extra alignment tab has been changed to "
  printEsc "cr"
  help #["You have given more \\span or & marks than there were",
    "in the preamble to the \\halign or \\valign now in progress.",
    "So I'll assume that you meant to type \\cr instead."]
  setExtraInfo (← curAlign.get) crCode
  error
  return null

/-- §798. Records the width `w` of an entry that spans the columns from `curSpan` to `curAlign`. Returns the number of
columns after the first. -/
private partial def recordSpan (w : Scaled) : Proc Int32 := proc do
  let first ← curSpan.get
  let n ← count first 0
  if n > maxQuarterword then confusion "256 spans"
  let q ← lastBelow n first
  let s ← info q
  if (← link s) > n then
    let r ← getNode spanNodeSize
    setInfo r s
    setLink r n
    setInfo q r
    setWidth r w
  else if (← width s) < w then setWidth s w
  return n
where
  /-- §798. Adds the number of columns from `q` to `curAlign` to `n`. -/
  count (q : Pointer) (n : Int32) : Proc Int32 := proc do
    let q ← link (← link q)
    if q == (← curAlign.get) then return n + 1
    count q (n + 1)
  /-- §798. The last node, from `q` on, before those for spans of `n` columns or more. -/
  lastBelow (n : Int32) (q : Pointer) : Proc Pointer := proc do
    let s ← info q
    if (← link s) < n then lastBelow n s else return q

/-- §659, §665. The highest order of infinity in `totalStretch` or `totalShrink`. -/
private def highestOrder (totals : Table) : Proc Int32 := proc do
  if (← totals.get filll) != 0 then return filll
  if (← totals.get fill) != 0 then return fill
  if (← totals.get fil) != 0 then return fil
  return normal

/-- §796. Packs an entry into an unset box and appends that to the row; records the width of the entry. -/
private def packageEntry : Proc Unit := proc do
  let list ← link (← head.get)
  let (u, w) ←
    if (← mode.get) == -hmode then do
      adjustTail.set (← curTail.get)
      let u ← hpack list 0 additional
      curTail.set (← adjustTail.get)
      adjustTail.set null
      keepNodes preAdjustRow (← preAdjust.get 0) (← preAdjust.get 1)
      preAdjust.set 0 null
      pure (u, ← width u)
    else do
      let u ← vpackage list 0 additional 0
      pure (u, ← height u)
  let column ← curAlign.get
  let n ←
    if (← curSpan.get) != column then recordSpan w
    else do
      if w > (← width column) then setWidth column w
      pure 0
  setKind u unsetNode n
  let order ← highestOrder totalStretch
  setGlueOrder u order
  setGlueStretch u (← totalStretch.get order)
  let order ← highestOrder totalShrink
  setGlueSign u order
  setGlueShrink u (← totalShrink.get order)
  popNest
  tailAppend u

/-- §791. Finishes a column at the end of its template. Returns whether that also ends the row. -/
def finCol : Proc Bool := proc do
  let column ← curAlign.get
  if column == null then confusion "endv"
  let q ← link column
  if q == null then confusion "endv"
  if (← alignState.get) < 500000 then fatalError "(interwoven alignment preambles are not allowed)"
  let next ← link q
  let next ← if next == null && (← extraInfo column) < crCode then pastLastColumn q else pure next
  if (← extraInfo column) != spanCode then
    unsave
    newSaveLevel alignGroup
    packageEntry
    tailAppend (← newTabSkip (← gluePtr q))
    if (← extraInfo column) >= crCode then return true
    initSpan next
  alignState.set 1000000
  getEntryStart
  curAlign.set next
  initCol
  return false

/-- §799. Finishes a row: packs its entries into an unset box for the list around them, and looks at what comes next. -/
def finRow : Proc Unit := proc do
  let list ← link (← head.get)
  let p ←
    if (← mode.get) == -hmode then do
      let p ← hpack list 0 additional
      popNest
      appendKept preAdjustRow
      appendToVlist p
      if (← curHead.get) != (← curTail.get) then
        setLink (← tail.get) (← link (← curHead.get))
        tail.set (← curTail.get)
      pure p
    else do
      let p ← vpack list 0 additional
      popNest
      tailAppend p
      spaceFactor.set 1000
      pure p
  setType p unsetNode
  setGlueStretch p 0
  afterCr

end Tex.Engine
