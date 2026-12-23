import Tex.Dvipdfmx.Specials
import Tex.Engine.Packaging
import Tex.Engine.PageNotes
import Tex.PdfTeX.FontNames
import Tex.PdfTeX.Shipping

/-!
# Shipping pages out (§592, §616–§643)

`hlistOut` and `vlistOut` go through the boxes of a page. They are at (`curH`, `curV`), while a program that reads the
DVI file is at (`dviH`, `dviV`); the difference is made up only when something has to be typeset.
-/

namespace Tex.Engine

/-! ## Movements

In XeTeX, links can cover the way from one thing on the page to the next. -/

/-- §616. Makes sure that the DVI file is at `curH`. -/
@[inline] private def reachH : TexM Unit := do
  let start ← dviH.get
  synchH
  if ← isXeTeX.get then Dvipdfmx.coverWay start (← dviH.get)

/-- Notes that the DVI file has gone to `h` by typesetting something. -/
@[inline] private def passTo (h : Scaled) : TexM Unit := do
  if ← isXeTeX.get then Dvipdfmx.coverWay (← dviH.get) h
  dviH.set h

/-! ## Characters and rules -/

/-- §621. Makes `f` the current font of the DVI file, and defines it there if it is new. -/
private def changeFont (f : Int32) : Proc Unit := proc do
  if (← fontUsed.get f) == 0 then
    if ← isPdfOutput.get then nameFont f
    dviFontDef f
    fontUsed.set f 1
  if f <= 64 then dviOut (f - 1 + fntNum0) else dviFontNumber fnt1 f
  dviF.set f

/-- §620. Outputs the characters from node `p` on and returns the node after them. The first one is at `h`, and `v` is the
height of their baseline on the paper. -/
private partial def outCharacters (p : Pointer) (h : Scaled) (v : Tex.Scaled) : Proc Pointer := proc do
  let f ← font p
  let c ← character p
  if f != (← dviF.get) then changeFont f
  if c >= 128 then dviOut set1
  dviOut c
  if ← marksSources.get then markSource p
  let unspaced ← if ← isPdfOutput.get then unspacedFont f else spacedFont.get f
  if unspaced == nullFont then addMark (.glyph f.toNatClampNeg c.toUInt32.toUInt8 (← onPaperH h) v)
  else addMark (.glyph unspaced.toNatClampNeg c.toUInt32.toUInt8 (← onPaperH (h + (← letterShift.get f))) v)
  let h := h + (← charWidth f (← charInfo f c))
  let p ← link p
  if ← isCharNode p then outCharacters p h v
  else
    curH.set h
    passTo h
    return p

/-- The position of OpenType font `f` in `Document.wordFonts`. -/
private def wordFontIndex (f : Int32) : Proc Int32 := proc do
  let known ← fontUsed.get f
  if known != 0 then return known - 1
  let count := Int32.ofNat (← xeTeXState).usedFonts.size
  changeXeTeXState fun state => { state with usedFonts := state.usedFonts.push f }
  fontUsed.set f (count + 1)
  return count

/-- Outputs the word or glyph `p`, which starts at (`curH`, `curV`). -/
private def outWord (p : Pointer) : Proc Unit := proc do
  reachH
  synchV
  let f ← wordFont p
  dviF.set f
  let index ← wordFontIndex f
  let x ← onPaperH (← curH.get)
  let y ← onPaperV (← curV.get)
  let word ← if (← subtype p) == wordNode then wordAt p else do
    let c ← glyphChar p
    pure {
      text := if c == 0 then #[] else #[c.toUInt32], glyphs := #[{ id := (← glyphNumber p).toUInt32, x := 0, y := 0, cluster := 0 }]
      width := (← width p).toInt, height := (← height p).toInt, depth := (← depth p).toInt }
  let mark := .word index.toNatClampNeg x y word
  if ← marksSources.get then
    markSource (p + 1)
    if (← nextPlace.get) != 0 then nextPlace.modify (· - 1 + Int32.ofNat mark.sourceSize)
  addMark mark

/-- §624, §633. Outputs the rule `p`, whose lower left corner is where the DVI file is. -/
private def outRule (p : Pointer) (command height width : Int32) : Proc Unit := proc do
  dviOut command
  dviFour height
  dviFour width
  if ← marksSources.get then markSource (p + 2)
  addMark (.rule (← onPaperH (← dviH.get)) (← onPaperV (← dviV.get)) width.toInt height.toInt)

/-! ## Boxes (§618–§637) -/

/-- §619, §629. The box that `hlistOut` or `vlistOut` is working on. -/
private structure Frame extends Enclosure where
  sign : Int32
  order : Int32
  ratio : Float

/-- §619, §629. Starts on the box at `tempPtr`, whose `line` is at `curV`. -/
private def currentFrame (isVertical : Bool) : TexM Frame := do
  let box ← tempPtr.get
  return { box, isVertical, leftEdge := ← curH.get, line := ← curV.get, sign := ← glueSign box,
           order := ← glueOrder box, ratio := ← glueSet box }

/-- §619, §629. Saves the position in the DVI file, and returns the number of the byte after that. -/
private def saveDviPosition : Proc Int32 := proc do
  curS.incr
  let depth ← curS.get
  if depth > 0 then dviOut push
  if depth > (← maxPush.get) then maxPush.set depth
  if ← isXeTeX.get then Dvipdfmx.enterBox
  dviLocation

/-- §619, §629. Goes back to the position that was saved just before byte `saveLoc`. -/
private def restoreDviPosition (saveLoc : Int32) : Proc Unit := proc do
  pruneMovements saveLoc
  if (← curS.get) > 0 then dviPop saveLoc
  if ← isXeTeX.get then Dvipdfmx.leaveBox
  curS.decr

/-- §625, §634. Adds to `curGlue` what `g` contributes to the glue that the box stretches or shrinks. -/
@[inline] private def Frame.addGlue (frame : Frame) (curGlue : Float) (g : Pointer) : TexM Float := do
  if frame.sign == stretching then
    if (← stretchOrder g) == frame.order then return curGlue + (← stretch g).toFloat
  else if frame.sign == shrinking then
    if (← shrinkOrder g) == frame.order then return curGlue - (← shrink g).toFloat
  return curGlue

/-- §625. Whether the box stretches or shrinks the glue with the specification `g`. -/
private def Frame.setsGlue (frame : Frame) (g : Pointer) : Proc Bool := proc do
  if frame.sign == stretching then return (← stretchOrder g) == frame.order
  else return frame.sign == shrinking && (← shrinkOrder g) == frame.order

/-- §625. How far the glue so far, `curGlue`, was stretched or shrunk altogether. -/
@[inline] private def Frame.setGlue (frame : Frame) (curGlue : Float) : Scaled :=
  let size := frame.ratio * curGlue
  round (if size > 1e9 then 1e9 else if size < -1e9 then -1e9 else size)

/--
§627, §636. Returns where the first of a row of leader boxes goes, and the extra space between them. The boxes have the
given `size`, and are to fill `room` from `start` on, in a box that starts at `edge`.
-/
private def placeLeaders (kind start edge size room : Int32) : Scaled × Scaled :=
  if kind == aLeaders then
    let first := edge + size * ((start - edge) / size)
    (if first < start then first + size else first, 0)
  else
    let copies := room / size
    let rest := room % size
    if kind == cLeaders then (start + rest / 2, 0)
    else
      let extra := rest / (copies + 1)
      (start + (rest - (copies - 1) * extra) / 2, extra)

/-- §624. Outputs the rule `p` in an hbox, and moves past it. -/
private def hlistRule (frame : Frame) (p : Pointer) : Proc Unit := proc do
  if isRunning (← ruleHt.get) then ruleHt.set (← height frame.box)
  if isRunning (← ruleDp.get) then ruleDp.set (← depth frame.box)
  let depth ← ruleDp.get
  let width ← ruleWd.get
  let thickness := (← ruleHt.get) + depth
  if thickness > 0 && width > 0 then
    reachH
    curV.set (frame.line + depth)
    synchV
    outRule p setRule thickness width
    curV.set frame.line
    passTo ((← dviH.get) + width)
  curH.modify (· + width)

/-- §632, §637. Where something in a vbox goes that is shifted by `amount` from the edge where text starts. -/
private def Frame.shifted (frame : Frame) (amount : Scaled) : TexM Scaled := do
  return if (← curDir.get) == rightToLeft then frame.leftEdge - amount else frame.leftEdge + amount

/-- §633. Outputs the rule `p` in a vbox, and moves past it. -/
private def vlistRule (frame : Frame) (p : Pointer) : Proc Unit := proc do
  if isRunning (← ruleWd.get) then ruleWd.set (← width frame.box)
  let width ← ruleWd.get
  let thickness := (← ruleHt.get) + (← ruleDp.get)
  curV.modify (· + thickness)
  if thickness > 0 && width > 0 then
    if (← curDir.get) == rightToLeft then curH.set (frame.leftEdge - width)
    reachH
    synchV
    outRule p putRule thickness width
    curH.set frame.leftEdge

/-- Carries out a `\special` at (`curH`, `curV`) as XeTeX does, for which it's a command for the PDF. -/
private def outSpecial (text : ByteArray) : Proc Unit := proc do
  reachH
  synchV
  Dvipdfmx.carryOut text (← onPaperH (← curH.get)) (← onPaperV (← curV.get))

/-- Carries out one of TeX's own whatsits. -/
private def outOwnWhatsit (p : Pointer) : Proc Unit := proc do
  if (← subtype p) == specialNode && (← isXeTeX.get) then outSpecial (← specialText p) else outWhat p

/-- Carries out one of the whatsits that TeX doesn't have. -/
private def outNewWhatsit (frame : Frame) (p : Pointer) (kind : Int32) : Proc Unit := proc do
  if kind <= parTokenNameCode then outPdfWhatsit frame.toEnclosure p
  else if ← hasGlyphs p then outWord p
  else
    let saveH ← dviH.get
    let saveV ← dviV.get
    outSpecial (← stringBytes (← pictureSpecial p))
    dviH.set saveH
    dviV.set saveV

/-- §622. Carries out a whatsit in an hbox, and moves past it if it takes up room. -/
private def hlistWhatsit (frame : Frame) (p : Pointer) : Proc Unit := proc do
  let kind ← subtype p
  if kind <= languageNode then outOwnWhatsit p
  else
    outNewWhatsit frame p kind
    if hasSize kind then curH.set ((← curH.get) + (← width p))
    if ← hasGlyphs p then passTo (← curH.get)

/-- §631. Carries out a whatsit in a vbox, and moves past it if it takes up room. -/
private def vlistWhatsit (frame : Frame) (p : Pointer) : Proc Unit := proc do
  let kind ← subtype p
  if kind <= languageNode then outOwnWhatsit p
  else if !hasSize kind then outNewWhatsit frame p kind
  else
    curV.set ((← curV.get) + (← height p))
    outNewWhatsit frame p kind
    curV.set ((← curV.get) + (← depth p))

/-! ## Text from right to left

A list has the words of such text in the order in which they are read. Shipping it out turns it around, so that it can go
on the page from left to right like any other. The boxes in it start at their right edges. -/

/-- A list that is being reversed. -/
private structure Reversal where
  /-- The items so far, the last one first. -/
  list : Pointer
  unmatched : Unmatched := {}
  /-- The glue so far, as in `hlistNodes`. -/
  curG : Scaled
  curGlue : Float

/-- Gives the glue `p` the width `w` for good, so that it does not matter any more what glue comes before it. -/
private def fixGlue (p : Pointer) (w : Scaled) : Proc Unit := proc do
  deleteGlueRef (← gluePtr p)
  if (← subtype p) < aLeaders then
    setType p kernNode
    setWidth p w
  else
    let g ← newSpec zeroGlue
    setWidth g w
    setGluePtr p g

/-- Turns the ligature `p` into a character node. -/
private def dissolveLigature (p : Pointer) : TexM Pointer := do
  let q ← getAvail
  copyCharacter q (ligChar p)
  flushNodeList (← ligPtr p)
  freeNode p smallNodeSize
  return q

/-- Puts the items from `p` on in front of those that are reversed already, and adds their widths to `curH`. If `edge` is
not null, that is only the text up to the end of a direction, and what comes after it stays as it is behind the edge node
`edge`. As in pdfTeX, the widths of forms, images and margin kerns are left out, which moves the text of a box with any. -/
private def Frame.reverse (frame : Frame) (edge p : Pointer) (reversal : Reversal) : TexM Reversal := do
  let mut { list, unmatched, curG, curGlue } := reversal
  let mut p := p
  while p != null || edge != null || unmatched.along + unmatched.against > 0 do
    if p == null then
      lrProblems.modify (· + 10000)
      p ← newMath 0 (← info (← lrPtr.get))
    let next ← link p
    let mut w := 0
    if (← characterOf p) != null then
      if !(← isCharNode p) then p ← dissolveLigature p
      let f ← font p
      w ← charWidth f (← charInfo f (← character p))
    else
      let t ← type p
      if t == glueNode then
        let g ← gluePtr p
        curGlue ← frame.addGlue curGlue g
        let newG := frame.setGlue curGlue
        w := (← width g) - curG + newG
        curG := newG
        if ← frame.setsGlue g then fixGlue p w
      else if t == mathNode then
        w ← width p
        if let some after ← turnMathNode p unmatched then unmatched := after
        else
          setWidth edge w
          setEdgeDist edge (-(← curH.get) - w)
          setLink edge next
          freeNode p smallNodeSize
          break
      else if t <= ruleNode || t == kernNode || t == whatsitNode && (← subtype p) > parTokenNameCode then w ← width p
    curH.modify (· + w)
    if (w == 0 || list == null) && !(← isCharNode p) && (← type p) == kernNode then freeNode p smallNodeSize
    else
      setLink p list
      list := p
    p := next
  return { list, unmatched, curG, curGlue }

/-- Reverses all that is in an hbox. -/
private def Frame.reverseAll (frame : Frame) : TexM Reversal := do
  let start ← curH.get
  curH.set 0
  let reversal ← frame.reverse null (← listPtr frame.box) { list := null, curG := 0, curGlue := 0 }
  let toLeftEdge ← newKern (-(← curH.get))
  if ← writesSynctex.get then setNodeSource toLeftEdge 0 0
  setLink toLeftEdge reversal.list
  setListPtr frame.box toLeftEdge
  setSubtype frame.box reversed
  curH.set start
  return { reversal with list := toLeftEdge }

/-- Reverses what follows the item `p` up to the end of the direction that starts there, and puts edge nodes around it. -/
private def Frame.reverseAfter (frame : Frame) (p : Pointer) (curG : Scaled) (curGlue : Float) : TexM Reversal := do
  let start ← curH.get
  let outer ← curDir.get
  let inner ← reflected
  let first ← newEdge inner 0
  let last ← newEdge outer 0
  curDir.set inner
  curH.set (start - frame.leftEdge)
  let reversal ← frame.reverse last (← link p) { list := last, curG, curGlue }
  setLink p first
  setLink first reversal.list
  setEdgeDist first (← curH.get)
  curDir.set outer
  curH.set start
  return { reversal with list := first }

/-- Goes past the math node `p`, which becomes a kern. Returns whether text in the other direction starts there. -/
private def passMathNode (p : Pointer) : Proc Bool := proc do
  if ← writesSynctex.get then recordMath p
  curH.set ((← curH.get) + (← width p))
  if !(← eTeXMode.get) then return false
  let kind ← subtype p
  let stack ← lrPtr.get
  setType p kernNode
  if !odd kind then
    lrPtr.set (← pushEnd stack (endOf kind))
    return kind / rCode != (← curDir.get)
  if ← matchesTop stack p then lrPtr.set (← popEnd stack)
  else if kind > lCode then lrProblems.incr
  return false

/-- Takes everything off the stack of directions that started in the box that ends here. -/
private partial def dropDirections : Proc Unit := proc do
  let stack ← lrPtr.get
  let code ← info stack
  lrPtr.set (← popEnd stack)
  if code != before then
    if code > lCode then lrProblems.modify (· + 10000)
    dropDirections

mutual

/-- §618. Outputs the box `p`, whose reference point is at (`curH`, `curV`). -/
private partial def outBox (p : Pointer) : Proc Unit := proc do
  tempPtr.set p
  if (← type p) == vlistNode then vlistOut else hlistOut

/-- §628, §637. Outputs a leader box. -/
private partial def outLeaderBox (p : Pointer) : Proc Unit := proc do
  let outerDoingLeaders ← doingLeaders.get
  doingLeaders.set true
  outBox p
  doingLeaders.set outerDoingLeaders

/-- §619. Outputs the hbox at `tempPtr`. In text from right to left, `curH` is at its right edge, but a display still goes
from left to right. -/
partial def hlistOut : Proc Unit := proc do
  let box ← tempPtr.get
  let isDisplay := (← curDir.get) == rightToLeft && (← subtype box) == dlist
  if isDisplay then
    curDir.set leftToRight
    curH.set ((← curH.get) - (← width box))
  let frame ← currentFrame false
  let saveLoc ← saveDviPosition
  continueLinks frame.toEnclosure
  if ← writesSynctex.get then recordBoxStart box false
  if ← eTeXMode.get then
    lrPtr.set (← pushEnd (← lrPtr.get) before)
    if (← curDir.get) == rightToLeft && (← subtype box) != reversed then
      let { list, curG, curGlue, .. } ← frame.reverseAll
      hlistNodes frame list curG curGlue
    else hlistNodes frame (← listPtr box) 0 0.0
    dropDirections
  else hlistNodes frame (← listPtr box) 0 0.0
  if ← writesSynctex.get then recordBoxEnd box false
  restoreDviPosition saveLoc
  if isDisplay then curDir.set rightToLeft

/-- §620, §622, §625. Outputs an hbox from node `p` on, where the glue so far is `curGlue` and was set to `curG`. -/
private partial def hlistNodes (frame : Frame) (p : Pointer) (curG : Scaled) (curGlue : Float) : Proc Unit := proc do
  if p == null then return
  else if ← isCharNode p then
    reachH
    synchV
    let next ← outCharacters p (← curH.get) (← onPaperV (← curV.get))
    if ← writesSynctex.get then recordCharacters
    hlistNodes frame next curG curGlue
  else
    let t ← type p
    if t == ligatureNode then hlistNodes frame (← ligatureAsCharacter p) curG curGlue
    else if t == glueNode then
      let g ← gluePtr p
      let curGlue ← frame.addGlue curGlue g
      let newG := frame.setGlue curGlue
      ruleWd.set ((← width g) - curG + newG)
      if (← subtype p) >= aLeaders then hlistLeaders frame p
      else
        curH.set ((← curH.get) + (← ruleWd.get))
        if ← writesSynctex.get then recordGlue p (← frame.setsGlue g)
      hlistNodes frame (← link p) newG curGlue
    else if t == mathNode then
      if ← passMathNode p then
        let { list, curG, curGlue, .. } ← frame.reverseAfter p curG curGlue
        hlistNodes frame list curG curGlue
      else hlistNodes frame (← link p) curG curGlue
    else if t == edgeNode then
      let h := (← curH.get) + (← width p)
      curH.set h
      curDir.set (← subtype p)
      hlistNodes { frame with leftEdge := h + (← edgeDist p) } (← link p) curG curGlue
    else
      if t == hlistNode || t == vlistNode then hlistBox frame p
      else if t == ruleNode then
        ruleHt.set (← height p)
        ruleDp.set (← depth p)
        ruleWd.set (← width p)
        hlistRule frame p
        if ← writesSynctex.get then recordRule p
      else if t == whatsitNode then hlistWhatsit frame p
      else if t == kernNode then
        if ← writesSynctex.get then recordKern p frame.box
        curH.set ((← curH.get) + (← width p))
      else if t == marginKernNode then curH.set ((← curH.get) + (← width p))
      hlistNodes frame (← link p) curG curGlue

/-- §623. Outputs a box in an hbox, and moves past it. -/
private partial def hlistBox (frame : Frame) (p : Pointer) : Proc Unit := proc do
  let edge := (← curH.get) + (← width p)
  if (← listPtr p) != null then
    let saveH ← dviH.get
    let saveV ← dviV.get
    curV.set (frame.line + (← shiftAmount p))
    if (← curDir.get) == rightToLeft then curH.set edge
    outBox p
    dviH.set saveH
    dviV.set saveV
    curV.set frame.line
  else if ← writesSynctex.get then recordVoidBox p
  curH.set edge

/-- §626. Outputs leaders of width `ruleWd` in an hbox, and moves past them. -/
private partial def hlistLeaders (frame : Frame) (p : Pointer) : Proc Unit := proc do
  let leaderBox ← leaderPtr p
  if (← type leaderBox) == ruleNode then
    ruleHt.set (← height leaderBox)
    ruleDp.set (← depth leaderBox)
    hlistRule frame leaderBox
    if ← writesSynctex.get then recordGlue p false
  else
    let leaderWd ← width leaderBox
    let start ← curH.get
    let room ← ruleWd.get
    if leaderWd > 0 && room > 0 then
      let left := if (← curDir.get) == rightToLeft then start - 10 else start
      let (first, lx) := placeLeaders (← subtype p) left frame.leftEdge leaderWd (room + 10)
      curH.set first
      hlistLeaderBoxes frame leaderBox (left + room + 10) leaderWd lx
    curH.set (start + room)
    if !(leaderWd > 0 && room > 0) && (← writesSynctex.get) then recordGlue p false

/-- §626, §628. Outputs a leader box at `curH`, and more after it as long as they do not extend past `edge`. -/
private partial def hlistLeaderBoxes (frame : Frame) (leaderBox : Pointer) (edge leaderWd lx : Scaled) :
    Proc Unit := proc do
  if (← curH.get) + leaderWd <= edge then
    curV.set (frame.line + (← shiftAmount leaderBox))
    synchV
    let saveV ← dviV.get
    reachH
    let saveH ← dviH.get
    if (← curDir.get) == rightToLeft then curH.set ((← curH.get) + leaderWd)
    outLeaderBox leaderBox
    dviV.set saveV
    dviH.set saveH
    curV.set frame.line
    curH.set (saveH + leaderWd + lx)
    hlistLeaderBoxes frame leaderBox edge leaderWd lx

/-- §629. Outputs the vbox at `tempPtr`. -/
partial def vlistOut : Proc Unit := proc do
  if ← writesSynctex.get then recordBoxStart (← tempPtr.get) true
  curV.set ((← curV.get) - (← height (← tempPtr.get)))
  let frame ← currentFrame true
  let saveLoc ← saveDviPosition
  vlistNodes frame (← listPtr frame.box) 0 0.0
  if ← writesSynctex.get then recordBoxEnd frame.box true
  restoreDviPosition saveLoc

/-- §630, §631, §634. Outputs a vbox from node `p` on, where the glue so far is `curGlue` and was set to `curG`. -/
private partial def vlistNodes (frame : Frame) (p : Pointer) (curG : Scaled) (curGlue : Float) : Proc Unit := proc do
  if p == null then return
  else if ← isCharNode p then confusion "vlistout"
  else
    let t ← type p
    if t == glueNode then
      let g ← gluePtr p
      let curGlue ← frame.addGlue curGlue g
      let newG := frame.setGlue curGlue
      ruleHt.set ((← width g) - curG + newG)
      if (← subtype p) >= aLeaders then vlistLeaders frame p else curV.set ((← curV.get) + (← ruleHt.get))
      vlistNodes frame (← link p) newG curGlue
    else
      if t == hlistNode || t == vlistNode then vlistBox frame p
      else if t == ruleNode then
        ruleHt.set (← height p)
        ruleDp.set (← depth p)
        ruleWd.set (← width p)
        vlistRule frame p
      else if t == whatsitNode then vlistWhatsit frame p
      else if t == kernNode then curV.set ((← curV.get) + (← width p))
      vlistNodes frame (← link p) curG curGlue

/-- §632. Outputs a box in a vbox, and moves past it. -/
private partial def vlistBox (frame : Frame) (p : Pointer) : Proc Unit := proc do
  curV.set ((← curV.get) + (← height p))
  if (← listPtr p) == null then
    if ← writesSynctex.get then recordVoidBox p
    curV.set ((← curV.get) + (← depth p))
  else
    synchV
    let saveH ← dviH.get
    let saveV ← dviV.get
    curH.set (← frame.shifted (← shiftAmount p))
    outBox p
    dviH.set saveH
    dviV.set saveV
    curV.set (saveV + (← depth p))
    curH.set frame.leftEdge

/-- §635. Outputs leaders of height `ruleHt` in a vbox, and moves past them. -/
private partial def vlistLeaders (frame : Frame) (p : Pointer) : Proc Unit := proc do
  let leaderBox ← leaderPtr p
  if (← type leaderBox) == ruleNode then
    ruleWd.set (← width leaderBox)
    ruleDp.set 0
    vlistRule frame leaderBox
  else
    let leaderHt := (← height leaderBox) + (← depth leaderBox)
    let start ← curV.get
    let room ← ruleHt.get
    if leaderHt > 0 && room > 0 then
      let room := room + 10
      let (first, lx) := placeLeaders (← subtype p) start frame.line leaderHt room
      curV.set first
      vlistLeaderBoxes frame leaderBox (start + room) leaderHt lx
    curV.set (start + room)

/-- §635, §637. Outputs a leader box with its top at `curV`, and more below it as long as they do not pass `edge`. -/
private partial def vlistLeaderBoxes (frame : Frame) (leaderBox : Pointer) (edge leaderHt lx : Scaled) :
    Proc Unit := proc do
  if (← curV.get) + leaderHt <= edge then
    curH.set (← frame.shifted (← shiftAmount leaderBox))
    reachH
    let saveH ← dviH.get
    curV.set ((← curV.get) + (← height leaderBox))
    synchV
    let saveV ← dviV.get
    outLeaderBox leaderBox
    dviV.set saveV
    dviH.set saveH
    curH.set frame.leftEdge
    curV.set (saveV - (← height leaderBox) + leaderHt + lx)
    vlistLeaderBoxes frame leaderBox edge leaderHt lx

end

/-! ## Pages (§617, §638–§643) -/

/-- §617, §642. Outputs the size of TeX's units, as a fraction of 10⁻⁷ m, and the magnification. -/
private def outUnits : Proc Unit := proc do
  dviFour 25400000
  dviFour 473628672
  prepareMag
  dviFour (← mag.get)

/-- §617. Outputs the preamble, with the time of the job as its comment. -/
private def outPreamble : Proc Unit := proc do
  dviOut pre
  dviOut idByte
  outUnits
  let setting ← selector.get
  selector.set newString
  print " TeX output "
  printInt (← year.get)
  printChar '.'
  printTwo (← month.get)
  printChar '.'
  printTwo (← day.get)
  printChar ':'
  printTwo ((← time.get) / 60)
  printTwo ((← time.get) % 60)
  selector.set setting
  dviOut (← curLength)
  discard dviCurrentString

/-- §640. Outputs the end of a page, and gives the page for the PDF writer what was made for it. -/
private def endPage : Proc Unit := proc do
  dviOut eop
  totalPages.incr
  let origin := if ← hasPdfOrigin then 0 else pageOrigin.toInt
  let isXeTeX ← isXeTeX.get
  if isXeTeX then Dvipdfmx.endPage
  let marks ← takeMarks origin
  let (annotations, destinations) ← takeAnnotations origin
  (← env).pages.modify fun pages => pages.modify (pages.size - 1) ({ · with marks, annotations, destinations })
  if isXeTeX then Dvipdfmx.completePage

/-- A4, in scaled points. -/
private def a4 : Tex.Scaled × Tex.Scaled := (39158276, 55380996)

/-- Starts a page for the PDF writer with the box `p` on it. If macros don't say how large it is, it's an A4 page in XeTeX, and
otherwise its margins on the right and at the bottom are like those on the left and at the top. -/
private def startPage (p : Pointer) : Proc Unit := proc do
  let isPdf ← hasPdfOrigin
  let mag ← magSet.get
  nextPlace.set (-1)
  paperH.set (← if isPdf then pdfHOrigin.get else pure pageOrigin)
  paperV.set (← if isPdf then pdfVOrigin.get else pure pageOrigin)
  let size (given content margin : Scaled) : Tex.Scaled :=
    if given != 0 then given.toInt else content.toInt + 2 * margin.toInt
  let magnified (given : Scaled) (length : Tex.Scaled) : Tex.Scaled :=
    let fixed := if isPdf || given != 0 then 0 else 2 * pageOrigin.toInt
    fixed + magnify mag (length - fixed)
  let givenWidth ← pdfPageWidth.get
  let givenHeight ← pdfPageHeight.get
  let width := size givenWidth (← width p) ((← hOffset.get) + (← paperH.get))
  let height := size givenHeight ((← height p) + (← depth p)) ((← vOffset.get) + (← paperV.get))
  changePdfState ({ · with pageHeight := height, awaitsGroup := false })
  let attributes ← parameterText (← pdfPageAttr.get)
  let resources ← parameterText (← pdfPageResources.get)
  let isUsual := (← isXeTeX.get) && (givenWidth <= 0 || givenHeight <= 0)
  let (width, height) := if isUsual then a4 else (magnified givenWidth width, magnified givenHeight height)
  (← env).pages.modify (·.push {
    width, height, marks := #[], attributes, resources
    compress := (← pdfCompressLevel.get) > 0 })

/-- Outputs the box of a `\pdfxform`, and gives the PDF writer what is on it. -/
private def outForm (form : PdfTex.WaitingForm) : Proc Unit := proc do
  let { object, box, attributes, resources, pagesBefore? } := form
  checkVersion
  prepareMag
  let mag ← magSet.get
  let height ← height box
  let depth ← depth box
  for position in [paperH, paperV, dviH, dviV, curH] do position.set 0
  curV.set height
  dviF.set nullFont
  nextPlace.set (-1)
  let pageHeight := (height + depth).toInt
  changePdfState ({ · with isInForm := true, pageHeight, awaitsGroup := false })
  startHiddenSpaces
  if ← writesSynctex.get then recordFormStart
  outBox box
  if ← writesSynctex.get then recordFormEnd
  curS.set (-1)
  let page : Page := {
    width := magnify mag (← width box).toInt, height := magnify mag pageHeight, marks := ← takeMarks 0
    attributes, resources, compress := (← pdfCompressLevel.get) > 0 }
  let form : PdfTex.Form := { object, page, depth := magnify mag depth.toInt, pagesBefore? }
  changePdfState fun state => { state with isInForm := false, extras.forms := state.extras.forms.push form }
  nameFiles
  flushNodeList box

/-- Outputs the forms that something in the PDF refers to, each before those that it refers to itself. -/
partial def shipForms : Proc Unit := proc do
  let { neededForms, .. } ← pdfState
  changePdfState ({ · with neededForms := [] })
  for form in neededForms do
    outForm form
    shipForms

/-- §640. Outputs the box `p` as a page. -/
private def outPage (p : Pointer) : Proc Unit := proc do
  dviH.set 0
  dviV.set 0
  curH.set (← hOffset.get)
  dviF.set nullFont
  checkVersion
  if (← totalPages.get) == 0 then
    if (← jobName.get) == 0 then openLogFile
    if !(← isPdfOutput.get) then openDviFile
    outPreamble
  let pageLoc ← dviLocation
  dviOut bop
  for k in upTo 0 9 do dviFour (← count k)
  dviFour (← lastBop.get)
  lastBop.set pageLoc
  startPage p
  curV.set ((← height p) + (← vOffset.get))
  startColors
  startHiddenSpaces
  if ← isXeTeX.get then Dvipdfmx.startPage (← paperH.get).toInt (← paperV.get).toInt
  outBox p
  endPage
  curS.set (-1)
  nameFiles
  shipForms

/-- §640, §641. Outputs the box `p` as a page, unless it is too large. -/
private def shipBox (p : Pointer) : Proc Unit := proc do
  if ← writesSynctex.get then recordPageStart
  let height ← height p
  let depth ← depth p
  let pageHeight := height + depth + (← vOffset.get)
  let pageWidth := (← width p) + (← hOffset.get)
  if height > maxDimen || depth > maxDimen || pageHeight > maxDimen || pageWidth > maxDimen then
    printErr "Huge page cannot be shipped out"
    help #["The page just created is more than 18 feet tall or",
      "more than 18 feet wide, so I suspect something went wrong."]
    error
    if (← tracingOutput.get) <= 0 then
      beginDiagnostic
      printNl "The following box has been deleted:"
      showBox p
      endDiagnostic true
  else
    if pageHeight > (← maxV.get) then maxV.set pageHeight
    if pageWidth > (← maxH.get) then maxH.set pageWidth
    outPage p
  if ← writesSynctex.get then recordPageEnd

/-- §639. Prints how much memory is in use. -/
private def printMemoryUsage : Proc Unit := proc do
  printInt (← varUsed.get)
  printChar '&'
  printInt (← dynUsed.get)

/-- §639. Frees the box `p` that was shipped out, and shows what that does to memory if `\tracingstats` asks for it. -/
private def flushShippedBox (p : Pointer) : Proc Unit := proc do
  let isTracing := (← tracingStats.get) > 1
  if isTracing then
    printNl "Memory usage before: "
    printMemoryUsage
    printChar ';'
  flushNodeList p
  if isTracing then
    print " after: "
    printMemoryUsage
    print "; still untouched: "
    printInt ((← hiMemMin.get) - (← loMemMax.get) - 1)
    printLn

/-- §638. The last of the first ten `\count` registers that is not zero, looking down from `j`. -/
private partial def lastPageCount (j : Int32) : Proc Int32 := proc do
  if (← count j) == 0 && j > 0 then lastPageCount (j - 1) else return j

/-- §638. Ships out the box `p`. -/
def shipOut (p : Pointer) : Proc Unit := proc do
  checkOutput
  if (← tracingOutput.get) > 0 then
    printNl ""
    printLn
    print "Completed box being shipped out"
  if (← termOffset.get) > (← config (·.maxPrintLine)) - 9 then printLn
  else if (← termOffset.get) > 0 || (← fileOffset.get) > 0 then printChar ' '
  printChar '['
  let j ← lastPageCount 9
  for k in upTo 0 j do
    printInt (← count k)
    if k < j then printChar '.'
  updateTerminal
  if (← tracingOutput.get) > 0 then
    printChar ']'
    beginDiagnostic
    showBox p
    endDiagnostic true
  shipBox p
  if (← lrProblems.get) > 0 then
    reportDirections
    printChar ')'
    printLn
  if (← lrPtr.get) != null || (← curDir.get) != leftToRight then confusion "LR3"
  if (← tracingOutput.get) <= 0 then printChar ']'
  deadCycles.set 0
  updateTerminal
  flushShippedBox p
  notePage
  (← env).terminal.shipped (← totalPages.get).toNatClampNeg

/-- §642. Completes the page that was being output when the job was given up, if there was one. -/
private partial def finishPage : Proc Unit := proc do
  let depth ← curS.get
  if depth > -1 && !(← pdfState).isInForm then
    if depth > 0 then dviOut pop else endPage
    curS.decr
    finishPage

/-- §643. Outputs the definitions of the fonts that were used, the newest first. -/
private partial def outUsedFonts : Proc Unit := proc do
  let f ← fontPtr.get
  if f > nullFont then
    if (← fontUsed.get f) != 0 then dviFontDef f
    fontPtr.decr
    outUsedFonts

/-- §642. Completes and writes the DVI file, if the pages go to one, and reports how long it is. -/
def finishDviFile : Proc Unit := proc do
  finishPage
  let pages ← totalPages.get
  if pages == 0 then printNl "No pages of output."
  else if !(← isPdfOutput.get) then
    dviOut post
    dviFour (← lastBop.get)
    lastBop.set ((← dviLocation) - 5)
    outUnits
    dviFour (← maxV.get)
    dviFour (← maxH.get)
    dviOut ((← maxPush.get) / 256)
    dviOut ((← maxPush.get) % 256)
    dviOut (pages / 256 % 256)
    dviOut (pages % 256)
    outUsedFonts
    dviOut postPost
    dviFour (← lastBop.get)
    dviOut idByte
    for _ in upTo 1 (4 + ((← config (·.dviBufSize)) - (← dviPtr.get)) % 4) do dviOut 223
    emptyDviBuf
    let name ← outputFileName.get
    printNl "Output written on "
    slowPrint name
    print " ("
    printInt pages
    print " page"
    if pages != 1 then printChar 's'
    print ", "
    printInt (← dviLocation)
    print " bytes)."
    discard (writeBytes (decode (← stringBytes name)) (← (← env).dviFile.get))

end Tex.Engine
