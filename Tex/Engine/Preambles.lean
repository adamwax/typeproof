import Tex.Engine.Lists

/-!
# The preambles of alignments (§768–§784, §793, §794)

The preamble of an alignment is a list with an alignrecord for each column and the glue between them. An alignrecord is
as large as a box. It holds the template of the column, the largest width of an entry so far, and a list of span nodes
with the widths of the entries that begin in the column and span more.
-/

namespace Tex.Engine

/-! ## The stack of alignments (§770–§772) -/

/-- §770. The list for the preamble of the current alignment. -/
@[inline] def preamble : TexM Pointer := do link (← alignHead)
/-- §770. Sets the list for the preamble of the current alignment. -/
@[inline] private def setPreamble (p : Pointer) : TexM Unit := do setLink (← alignHead) p

/-- §772. Saves the state of the current alignment, so that another can begin. -/
def pushAlignment : Proc Unit := proc do
  let p ← getNode alignStackNodeSize
  setLink p (← alignPtr.get)
  setInfo p (← curAlign.get)
  setLlink p (← preamble)
  setRlink p (← curSpan.get)
  setRight (p + 2) (← curLoop.get)
  setRight (p + 3) (← alignState.get)
  setInfo (p + 4) (← curHead.get)
  setLink (p + 4) (← curTail.get)
  setLeft (p + 2) (← preAdjustRow.get 0)
  setLeft (p + 3) (← preAdjustRow.get 1)
  alignPtr.set p
  curHead.set (← getAvail)
  preAdjustRow.set 0 null

/-- §772. Returns to the alignment that was saved last. -/
def popAlignment : Proc Unit := proc do
  freeAvail (← curHead.get)
  let p ← alignPtr.get
  curTail.set (← link (p + 4))
  curHead.set (← info (p + 4))
  alignState.set (← right (p + 3))
  curLoop.set (← right (p + 2))
  preAdjustRow.set 0 (← left (p + 2))
  preAdjustRow.set 1 (← left (p + 3))
  curSpan.set (← rlink p)
  setPreamble (← llink p)
  curAlign.set (← info p)
  alignPtr.set (← link p)
  freeNode p alignStackNodeSize

/-- §786, §793, §795, §809. A glue node for the `\tabskip` glue with specification `q`. -/
def newTabSkip (q : Pointer) : Proc Pointer := proc do
  let p ← newGlue q
  setSubtype p (tabSkip.loc - glueBase + 1)
  return p

/-! ## The preamble (§774–§784) -/

/-- §782. Reads a token of the preamble. Expands the token after a `\span`, and carries out `\tabskip` assignments. -/
private partial def getPreambleToken : Proc Unit := proc do
  getToken
  expandSpanned
  if (← curCmd.get) == endvCmd then fatalError "(interwoven alignment preambles are not allowed)"
  if (← curCmd.get) == assignGlueCmd && (← curChr.get) == tabSkip.loc then
    scanOptionalEquals
    scanGlue glueVal
    if (← globalDefs.get) > 0 then geqDefine tabSkip.loc glueRefCmd (← curVal.get)
    else eqDefine tabSkip.loc glueRefCmd (← curVal.get)
    getPreambleToken
where
  /-- §782. Gets rid of any `\span` that is the current token. -/
  expandSpanned : Proc Unit := proc do
    if (← curChr.get) == spanCode && (← curCmd.get) == tabMarkCmd then
      getToken
      if (← curCmd.get) > maxCommand then
        expand
        getToken
      expandSpanned

/-- §783, §784. Whether the current token ends a column of the preamble. -/
private def endsColumn : Proc Bool := proc do
  let cmd ← curCmd.get
  return cmd >= tabMarkCmd && cmd <= carRetCmd && (← alignState.get) == -1000000

/-- §783, §784. Appends the token `t` to the token list that ends at `p`, and returns its new end. -/
private def appendToken (p : Pointer) (t : Int32) : Proc Pointer := proc do
  let q ← getAvail
  setLink p q
  setInfo q t
  return q

/-- §783. Reads the part of a template that comes before the `#`, and appends it to the token list that ends at `p`.
Spaces at the beginning are left out. -/
private partial def scanUPart (p : Pointer) : Proc Unit := proc do
  getPreambleToken
  let cmd ← curCmd.get
  let isFirst := p == (← holdHead)
  if cmd == macParamCmd then return
  if ← endsColumn then
    if isFirst && (← curLoop.get) == null && cmd == tabMarkCmd then
      curLoop.set (← curAlign.get)
      scanUPart p
    else
      printErr "Missing # inserted in alignment preamble"
      help #["There should be exactly one # between &'s, when an",
        "\\halign or \\valign is being set up. In this case you had",
        "none, so I've put one in; maybe that will work."]
      backError
  else if cmd == spacerCmd && isFirst then scanUPart p
  else scanUPart (← appendToken p (← curTok.get))

/-- §784. Reads the part of a template that comes after the `#`, and appends it to the token list that ends at `p`. -/
private partial def scanVPart (p : Pointer) : Proc Unit := proc do
  getPreambleToken
  if ← endsColumn then discard (appendToken p endTemplateToken)
  else if (← curCmd.get) == macParamCmd then
    printErr "Only one # is allowed per tab"
    help #["There should be exactly one # between &'s, when an",
      "\\halign or \\valign is being set up. In this case you had",
      "more than one, so I'm ignoring all but the first."]
    error
    scanVPart p
  else scanVPart (← appendToken p (← curTok.get))

/-- §783, §784. Reads a part of a template with the given procedure, and returns it as a token list. -/
private def scanTemplate (scanPart : Pointer → Proc Unit) : Proc Pointer := proc do
  let p ← holdHead
  setLink p null
  scanPart p
  link p

/-- §779. Makes an alignrecord with no template yet. -/
private def newAlignRecord : Proc Pointer := proc do
  let p ← newNullBox
  setInfo p (← endSpan)
  setWidth p nullFlag
  return p

/-- §777–§779. Appends the glue before a column to the preamble and then the column, until a `\cr` ends the preamble. -/
private partial def scanColumns : Proc Unit := proc do
  let glue ← newParamGlue tabSkip
  setLink (← curAlign.get) glue
  curAlign.set glue
  if (← curCmd.get) == carRetCmd then return
  let u ← scanTemplate scanUPart
  let p ← newAlignRecord
  setLink glue p
  curAlign.set p
  setUPart p u
  setVPart p (← scanTemplate scanVPart)
  scanColumns

/-- §777. Reads the preamble of the alignment that the control sequence `cs` began. -/
def scanPreamble (cs : Pointer) : Proc Unit := proc do
  setPreamble null
  curAlign.set (← alignHead)
  curLoop.set null
  scannerStatus.set aligning
  warningIndex.set cs
  alignState.set (-1000000)
  scanColumns
  scannerStatus.set normal

/-- §794. Copies a token list. -/
private partial def copyTemplate (r : Pointer) : Proc Pointer := proc do
  let start ← holdHead
  copyAfter start r
  link start
where
  /-- §794. Appends a copy of the tokens from `r` on to the list that ends at `q`. -/
  copyAfter (q r : Pointer) : Proc Unit := proc do
    if r == null then setLink q null
    else copyAfter (← appendToken q (← info r)) (← link r)

/-- §793. Appends the next column of a periodic preamble after the glue `q` that ends it. Returns its alignrecord. -/
def lengthenPreamble (q : Pointer) : Proc Pointer := proc do
  let p ← newAlignRecord
  setLink q p
  let column ← link (← curLoop.get)
  setUPart p (← copyTemplate (← uPart column))
  setVPart p (← copyTemplate (← vPart column))
  let glue ← link column
  curLoop.set glue
  setLink p (← newTabSkip (← gluePtr glue))
  return p

end Tex.Engine
