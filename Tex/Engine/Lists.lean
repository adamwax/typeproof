import Tex.Engine.Assignments
import Tex.Engine.Characters

/-!
# Building paragraphs and other lists (§1054, §1091–§1135)
-/

namespace Tex.Engine

/-! ## Starting and ending paragraphs (§1091–§1096) -/

/-- §1091. Starts a paragraph. -/
def newGraf (isIndented : Bool) : Proc Unit := proc do
  prevGraf.set 0
  if (← mode.get) == vmode || (← head.get) != (← tail.get) then tailAppend (← newParamGlue parSkip)
  pushNest
  mode.set hmode
  spaceFactor.set 1000
  setCurLang
  let lang ← curLang.get
  clang.set lang
  prevGraf.set ((normMin (← leftHyphenMin.get) * 64 + normMin (← rightHyphenMin.get)) * 0x10000 + lang)
  if isIndented then
    let b ← newNullBox
    setLink (← head.get) b
    tail.set b
    setWidth b (← parIndent.get)
  if (← everyPar.get) != null then beginTokenList (← everyPar.get) everyParText
  if (← nestPtr.get) == 1 then buildPage

/-- §1093. Carries out `\indent` where no paragraph can start. -/
def indentInHmode : Proc Unit := proc do
  if (← curChr.get) == 1 then
    let b ← newNullBox
    setWidth b (← parIndent.get)
    if abs (← mode.get) == hmode then
      spaceFactor.set 1000
      tailAppend b
    else
      let q ← newNoad
      setLink (q + 1) subBox
      setInfo (q + 1) b
      tailAppend q

/-- §1095. Puts the current token back, and the one that ends a paragraph before it. -/
def insertPar : Proc Unit := proc do
  backInput
  curTok.set (← parToken.get)
  backInput
  index.set inserted

/-- §1095. Ends the paragraph before a command that needs vertical mode. -/
def headForVmode : Proc Unit := proc do
  if (← mode.get) >= 0 then insertPar
  else if (← curCmd.get) != hruleCmd then offSave
  else
    printErr "You can't use `"
    printEsc "hrule"
    print "' here except with leaders"
    help #["To put a horizontal rule in an hbox or an alignment,",
      "you should use \\leaders or \\hrulefill (see The TeXbook)."]
    error

/-! ## Insertions, marks and penalties (§1099–§1113) -/

/-- §1099. Starts the vertical list of `\insert`, `\vadjust` or `\vadjust pre`, which get 255 and 256 in place of the
number of an insertion. -/
def beginInsertOrAdjust : Proc Unit := proc do
  if (← curCmd.get) == vadjustCmd then
    curVal.set (if ← if ← eTeXMode.get then scanKeyword "pre" else pure false then 256 else 255)
  else
    scanEightBitInt
    if (← curVal.get) == 255 then
      printErr "You can't "
      printEsc "insert"
      printInt 255
      help #["I'm changing to \\insert0; box 255 is special."]
      error
      curVal.set 0
  setSaved 0 (← curVal.get)
  savePtr.incr
  newSaveLevel insertGroup
  scanLeftBrace
  normalParagraph
  pushNest
  mode.set (-vmode)
  prevDepth.set (← pdfIgnoredDimen.get)

/-- §1100. Ends the vertical list of `\insert` or `\vadjust`. -/
def finishInsertOrAdjust : Proc Unit := proc do
  endGraf
  let q ← splitTopSkip.get
  addGlueRef q
  let d ← splitMaxDepth.get
  let f ← floatingPenalty.get
  unsave
  savePtr.decr
  let p ← vpack (← link (← head.get)) 0 additional
  popNest
  let n ← saved 0
  if n < 255 then
    let r ← getNode insNodeSize
    tailAppend r
    setKind r insNode n
    setHeight r ((← height p) + (← depth p))
    setInsPtr r (← listPtr p)
    setSplitTopPtr r q
    setDepth r d
    setFloatCost r f
  else
    let r ← getNode smallNodeSize
    tailAppend r
    setKind r adjustNode (n - 255)
    setAdjustPtr r (← listPtr p)
    deleteGlueRef q
  freeNode p boxNodeSize
  if (← nestPtr.get) == 0 then buildPage

/-- §1101. Appends a mark, whose class is 0 for `\mark`. -/
def makeMark : Proc Unit := proc do
  let hasClass := (← curChr.get) != 0
  if hasClass then scanRegisterNum
  let c ← if hasClass then curVal.get else pure 0
  discard (scanToks false true)
  let p ← getNode smallNodeSize
  setMarkClass p c
  setKind p markNode 0
  setMarkPtr p (← defRef.get)
  tailAppend p

/-- §1103 -/
def appendPenalty : Proc Unit := proc do
  scanInt
  tailAppend (← newPenalty (← curVal.get))
  if (← mode.get) == vmode then buildPage

/-- §1105, §1106. Carries out `\unpenalty`, `\unkern` and `\unskip`. -/
def deleteLast : Proc Unit := proc do
  let chr ← curChr.get
  let last ← effectiveTail
  if (← mode.get) == vmode && last == (← head.get) then
    if chr != glueNode || (← lastGlue.get) != maxHalfword then
      youCant
      help #["Sorry...I usually can't take things from the current page.",
        if chr == kernNode then "Try `I\\kern-\\lastkern' instead."
        else if chr != glueNode then "Perhaps you can make the output routine do it."
        else "Try `I\\vskip-\\lastskip' instead."]
      error
  else if !(← isCharNode last) then
    if (← type last) == chr then
      if ← detachTail last then flushNodeList last

/-- The last node of the list after `p`, from which it removes the kerns that put characters into the margin. -/
private partial def removeMarginKerns (p : Pointer) : Proc Pointer := proc do
  let next ← link p
  if next == null then return p
  let isMarginKern ← if ← isCharNode next then pure false else pure ((← type next) == marginKernNode)
  if !isMarginKern then return ← removeMarginKerns next
  setLink p (← link next)
  freeNode next marginKernSize
  removeMarginKerns p

/-- §1110. Appends the contents of a box, or what `\savingvdiscards` has kept, to the current list. -/
def unpackage : Proc Unit := proc do
  let c ← curChr.get
  let last ← tail.get
  if c > copyCode then
    setLink last (← discPtr.get c)
    discPtr.set c null
    return ← tail.set (← lastNode last)
  scanRegisterNum
  let n ← curVal.get
  let p ← fetchBox n
  if p == null then return
  let m := abs (← mode.get)
  if m == mmode || (← type p) != if m == vmode then vlistNode else hlistNode then
    printErr "Incompatible list can't be unboxed"
    help #["Sorry, Pandora. (You sneaky devil.)",
      "I refuse to unbox an \\hbox in vertical mode or vice versa.",
      "And I can't open any boxes in math mode."]
    return ← error
  if c == copyCode then setLink last (← copyNodeList (← listPtr p))
  else
    setLink last (← listPtr p)
    changeBox n null
    freeNode p boxNodeSize
  tail.set (← removeMarginKerns last)

/-- §1113. The italic correction of node `p`, or `none` if that is not a character. -/
private def italicCorrection? (p : Pointer) : TexM (Option Scaled) := do
  let c ← characterOf p
  if c != null then
    let f ← font c
    return some (← charItalic f (← charInfo f (← character c)))
  if !(← hasGlyphs p) then return none
  let some { font, .. } ← openedFont? (← wordFont p) | return none
  if (← subtype p) == glyphNode then return some (.ofInt (font.italicCorrection (← glyphNumber p).toUInt32))
  let some { id, .. } := (← wordAt p).glyphs.back? | return some 0
  return some (.ofInt (font.italicCorrection id + font.letterspace))

/-- §1113. Carries out `\/`. -/
def appendItalicCorrection : Proc Unit := proc do
  let last ← tail.get
  if last != (← head.get) then
    if let some correction ← italicCorrection? last then
      let q ← newKern correction
      setSubtype q explicit
      tailAppend q

/-! ## Discretionary breaks (§1117–§1121) -/

/-- §1117. Starts one of the lists of `\discretionary`. -/
private def startDiscretionaryList : Proc Unit := proc do
  newSaveLevel discGroup
  scanLeftBrace
  pushNest
  mode.set (-hmode)
  spaceFactor.set 1000

/-- §1117 -/
def appendDiscretionary : Proc Unit := proc do
  let p ← newDisc
  tailAppend p
  if (← curChr.get) == 1 then
    let f ← curFont.get
    let c ← hyphenChar.get f
    if c >= 0 && c <= (← maxShortChar) then setPreBreak p (← newCharacter f c (isWritten := false))
  else
    savePtr.incr
    setSaved (-1) 0
    startDiscretionaryList

/-- §1121. Deletes what cannot be in a discretionary from the list after `q` on; returns its last node and its length,
which is `n` up to `q`. -/
private partial def pruneDiscretionary (q : Pointer) (n : Int32) : TexM (Pointer × Int32) := do
  let p ← link q
  if p == null then return (q, n)
  if !(← isCharNode p) then
    let type ← type p
    if type > ruleNode && type != kernNode && type != ligatureNode && !(← hasGlyphs p) then
      printErr "Improper discretionary list"
      help #["Discretionary lists must contain only boxes and kerns."]
      error
      beginDiagnostic
      printNl "The following discretionary sublist has been deleted:"
      showBox p
      endDiagnostic true
      flushNodeList p
      setLink q null
      return (q, n)
  pruneDiscretionary p (n + 1)

/-- §1120. Completes a discretionary with the `n` nodes from `p` to `q`, which it replaces. -/
private def finishDiscretionary (p q : Pointer) (n : Int32) : Proc Unit := proc do
  let disc ← tail.get
  let isIllegal := n > 0 && abs (← mode.get) == mmode
  if isIllegal then
    printErr "Illegal math "
    printEsc "discretionary"
    help #["Sorry: The third part of a discretionary break must be",
      "empty, in math formulas. I had to delete your third part."]
    flushNodeList p
    error
  else setLink disc p
  let n := if isIllegal then 0 else n
  if n <= maxQuarterword then setReplaceCount disc n
  else
    printErr "Discretionary list is too long"
    help #["Wow---I never thought anybody would tweak me here.",
      "You can't seriously need such a huge discretionary list?"]
    error
  if n > 0 then tail.set q
  savePtr.decr

/-- §1119. Ends one of the lists of `\discretionary`. -/
def buildDiscretionary : Proc Unit := proc do
  unsave
  let list ← head.get
  let (q, n) ← pruneDiscretionary list 0
  let p ← link list
  popNest
  let part ← saved (-1)
  if part == 2 then finishDiscretionary p q n
  else
    if part == 0 then setPreBreak (← tail.get) p else setPostBreak (← tail.get) p
    setSaved (-1) (part + 1)
    startDiscretionaryList

/-! ## Accents (§1123–§1125) -/

/-- What `\accent` needs to know of a character. -/
private structure Shape where
  font : Int32
  width : Scaled
  height : Scaled
  /-- The width that counts for the place of an accent of an OpenType font over another of its characters. A combining accent has
  none, but sticks out to the left of its place. -/
  inFont : Scaled

/-- Measures the character `c`, whose node is `p`. -/
private def measureCharacter (p : Pointer) (c : Int32) : TexM Shape := do
  if ← isWord p then
    let f ← wordFont p
    let w ← width p
    let height ← openTypeDimen fontCharHtCode f c
    let some { font, .. } ← openedFont? f | return { font := f, width := w, height, inFont := w }
    let { left, right, .. } := font.box (font.glyph c.toUInt32)
    return { font := f, width := w, height, inFont := if w == 0 then .ofInt (left - right) else w }
  let f ← font p
  let i ← charInfo f (← character p)
  let w ← charWidth f i
  return { font := f, width := w, height := ← charHeight f (heightDepth i), inFont := w }

/-- §1124. Reads the character that the accent goes over, and returns null if there is none. -/
private def accentedCharacter : Proc Pointer := proc do
  let f ← curFont.get
  let cmd ← curCmd.get
  if isCharacter cmd then
    curVal.set (← curChr.get)
    newCharacter f (← curVal.get)
  else if cmd == charNumCmd then
    scanCharNum
    newCharacter f (← curVal.get)
  else
    backInput
    return null

/-- §1123, §1125. Carries out `\accent`. -/
def makeAccent : Proc Unit := proc do
  scanCharNum
  let f ← curFont.get
  let mut p ← newCharacter f (← curVal.get)
  if p == null then return
  let x ← xHeight f
  let s := (← slant f).toFloat / 65536.0
  let { width := a, inFont, .. } ← measureCharacter p (← curVal.get)
  doAssignments
  let q ← accentedCharacter
  if q != null then
    let { font := f, width := w, height := h, .. } ← measureCharacter q (← curVal.get)
    let t := (← slant f).toFloat / 65536.0
    if h != x then
      p := ← hpack p 0 additional
      setShiftAmount p (x - h)
    let accent := if ← isOpenType f then inFont else a
    let delta := round ((w - accent).toFloat / 2.0 + h.toFloat * t - x.toFloat * s)
    let r ← newKern delta
    setSubtype r accKern
    setLink (← tail.get) r
    setLink r p
    let last ← newKern (-a - delta)
    setSubtype last accKern
    setLink p last
    tail.set last
    p := q
  tailAppend p
  spaceFactor.set 1000

/-! ## Alignment commands out of place (§1127–§1135) -/

/-- §1127, §1128. Reports a tab mark or `\cr` that does not belong to an alignment. -/
def alignError : Proc Unit := proc do
  let depth ← alignState.get
  if abs depth > 2 then
    printErr "Misplaced "
    printCmdChr (← curCmd.get) (← curChr.get)
    help <| (if (← curTok.get) == tabToken + '&' then
        #["I can't figure out why you would want to use a tab mark",
          "here. If you just want an ampersand, the remedy is",
          "simple: Just type `I\\&' now. But if some right brace"]
      else
        #["I can't figure out why you would want to use a tab mark",
          "or \\cr or \\span just now. If something like a right brace"]) ++
      #["up above has ended a previous alignment prematurely,",
        "you're probably due for more error messages, and you",
        "might try typing `S' now just to see what is salvageable."]
    error
  else
    backInput
    if depth < 0 then
      printErr "Missing { inserted"
      alignState.incr
      curTok.set (leftBraceToken + '{')
    else
      printErr "Missing } inserted"
      alignState.decr
      curTok.set (rightBraceToken + '}')
    help #["I've put in what seems to be necessary to fix",
      "the current column of the current alignment.",
      "Try to go on, since this might almost work."]
    insError

/-- §1129 -/
def noAlignError : Proc Unit := proc do
  printErr "Misplaced "
  printEsc "noalign"
  help #["I expect to see \\noalign only after the \\cr of", "an alignment. Proceed, and I'll ignore this case."]
  error

/-- §1129 -/
def omitError : Proc Unit := proc do
  printErr "Misplaced "
  printEsc "omit"
  help #["I expect to see \\omit only after tab marks or the \\cr of", "an alignment. Proceed, and I'll ignore this case."]
  error

/-- §1132. Ends the entry of an alignment that a right brace interrupts. -/
def insertCr : Proc Unit := proc do
  backInput
  curTok.set (csTokenFlag + frozenCr)
  printErr "Missing "
  printEsc "cr"
  print " inserted"
  help #["I'm guessing that you meant to end an alignment here."]
  insError

/-- §1135 -/
def csError : Proc Unit := proc do
  printErr "Extra "
  printEsc "endcsname"
  help #["I'm ignoring this, since I wasn't doing a \\csname."]
  error

/-! ## The end (§1054) -/

/-- §1054. Whether the job can end now; if not, gets the last page out and arranges to be asked again. -/
def itsAllOver : Proc Bool := proc do
  if ← privileged then
    if (← pageHead) == (← pageTail.get) && (← head.get) == (← tail.get) && (← deadCycles.get) == 0 then return true
    backInput
    let b ← newNullBox
    tailAppend b
    setWidth b (← hsize.get)
    tailAppend (← newGlue fillGlue)
    tailAppend (← newPenalty (-0x40000000))
    buildPage
  return false

end Tex.Engine
