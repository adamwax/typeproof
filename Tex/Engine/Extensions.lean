import Tex.Engine.Lists
import Tex.Engine.ShipOut
import Tex.PdfTeX.Commands
import Tex.XeTeX.Extensions

/-!
# Whatsits (§1341–§1354, §1375–§1377)

`Whatsits.lean` has the fields of a whatsit, and says what happens to one when its page is shipped out.
-/

namespace Tex.Engine

/-- §1349. Appends a whatsit of `w` words, and returns it. -/
private def newWhatsit (kind w : Int32) : Proc Pointer := proc do
  let p ← getNode w
  setKind p whatsitNode kind
  tailAppend p
  return p

/-- §1350. Appends a whatsit of `w` words that names a `\write` stream, and returns it. -/
private def newWriteWhatsit (w : Int32) : Proc Pointer := proc do
  let p ← newWhatsit (← curChr.get) w
  if w != writeNodeSize then scanFourBitInt
  else
    scanInt
    let n ← curVal.get
    if n < 0 then curVal.set 17
    else if n > 15 && !(n == systemStream && (← eTeXMode.get)) then curVal.set 16
  setWriteStream p (← curVal.get)
  return p

/-- §1376, §1377. Notes in a whatsit that the text after it is in language `l`. -/
private def setLanguageNode (p : Pointer) (l : Int32) : Proc Unit := proc do
  clang.set l
  setRight (p + 1) l
  setKind (p + 1) (normMin (← leftHyphenMin.get)) (normMin (← rightHyphenMin.get))

/-- §1376. Appends a whatsit if `\language` has changed since the last character. -/
def fixLanguage : Proc Unit := proc do
  let l ← language.get
  let l := if l <= 0 || l > 255 then 0 else l
  if l != (← clang.get) then setLanguageNode (← newWhatsit languageNode smallNodeSize) l

/-- §1348. Carries out a command that is an extension of TeX. -/
partial def doExtension : Proc Unit := proc do
  let chr ← curChr.get
  if chr == openNode then
    let p ← newWriteWhatsit openNodeSize
    scanOptionalEquals
    scanFileName
    setOpenName p (← curName.get)
    setOpenArea p (← curArea.get)
    setOpenExt p (← curExt.get)
  else if chr == writeNode then
    let cs ← curCs.get
    let p ← newWriteWhatsit writeNodeSize
    curCs.set cs
    discard (scanToks false false)
    setWriteTokens p (← defRef.get)
    noteEnd (p + 1)
  else if chr == closeNode then
    let p ← newWriteWhatsit writeNodeSize
    setWriteTokens p null
  else if chr == specialNode then
    let p ← newWhatsit specialNode writeNodeSize
    notePlace (p + 1)
    let isLate ← if ← eTeXMode.get then scanKeyword "shipout" else pure false
    setWriteStream p (if isLate then 1 else null)
    discard (scanToks false !isLate)
    setWriteTokens p (← defRef.get)
  else if chr == immediateCode then immediate
  else if chr == setLanguageCode then
    if abs (← mode.get) != hmode then reportIllegalCase
    else
      let p ← newWhatsit languageNode smallNodeSize
      scanInt
      let l ← curVal.get
      setLanguageNode p (if l <= 0 || l > 255 then 0 else l)
  else if chr >= picFileCode then doXeTeXExtension chr
  else doPdfExtension chr
where
  /-- §1375. Carries out the next command at once instead of when its page is shipped out. -/
  immediate : Proc Unit := proc do
    getXToken
    if (← curCmd.get) != extensionCmd then backInput
    else if (← curChr.get) <= closeNode then
      let p ← tail.get
      doExtension
      let whatsit ← tail.get
      outWhat whatsit
      flushNodeList whatsit
      tail.set p
      setLink p null
    else if ← doImmediatePdfExtension (← curChr.get) then shipForms
    else backInput

end Tex.Engine
