import Tex.PdfTeX.FontCodes
import Tex.XeTeX.Runs

/-!
# The inner loop (§1034–§1044)

A run of characters is set here. There is a cursor between `curL`, on its left, and `curR`, on its right. The characters
from `curQ` on have been typeset already, and will become a ligature if `ligaturePresent`. The node of `curR` is
`ligStack`; it is a character, or a ligature that waits to be moved past, followed by the character that it was made from.

Of the labels in `tex.web`, `main_loop_move` is `moveCursor`, `main_loop_move+1` is `moveLeft`, `main_loop_move+2` is
`typeset`, `main_loop_move_lig` is `moveLigature`, `main_loop_lookahead` is `lookAhead`, `main_loop_lookahead+1` is
`nextCharacter`, `main_lig_loop` is `startProgram`, and `main_lig_loop+1` and `main_lig_loop+2` are `runProgram`.
Each returns whether a token has been read that still has to be carried out.
-/

namespace Tex.Engine

/-- §1035. Makes a ligature of the characters after `q`; `atEnd` is whether it may have swallowed the right boundary. -/
private def packLigature (f q : Int32) (atEnd : Bool) : Proc Unit := proc do
  let p ← newLigature f (← curL.get) (← link q)
  if ← lftHit.get then
    setSubtype p 2
    lftHit.set false
  if atEnd && (← ligStack.get) == null then
    setSubtype p ((← subtype p) + 1)
    rtHit.set false
  tail.set q
  let kern ← if ← hasCharacterKerns.get then characterKernWidth f nonChar (← curL.get) else pure 0
  if kern != 0 then tailAppend (← newCharacterKern kern)
  tailAppend p
  ligaturePresent.set false

/-- §1035. Finishes a character or a ligature, and allows a break after it if it is a hyphen. The break comes after a kern
from `\pdfappendkern`. -/
private def wrapUp (f : Int32) (useRtHit : Bool) (kern : Scaled := 0) : Proc Unit := proc do
  if (← curL.get) < nonChar then
    let q ← curQ.get
    if (← link q) > null then
      if (← character (← tail.get)) == (← hyphenChar.get f) then insDisc.set true
    if ← ligaturePresent.get then packLigature f q (useRtHit && (← rtHit.get))
    if kern != 0 then tailAppend (← newCharacterKern kern)
    if ← insDisc.get then
      insDisc.set false
      if (← mode.get) > 0 then tailAppend (← newDisc)

mutual

/-- §1036. Moves the cursor one step to the right, unless it is at the end. -/
private partial def moveCursor (f : Int32) : Proc Bool := proc do
  let p ← ligStack.get
  if p == null then return true
  curQ.set (← tail.get)
  curL.set (← character p)
  moveLeft f p

/-- §1036. Goes on with `ligStack`, which is `p`, on the left of the cursor. -/
private partial def moveLeft (f p : Int32) : Proc Bool := proc do
  if ← isCharNode p then typeset f p else moveLigature f p

/-- §1036. Appends the character `p` to the current list, if its font has it. -/
private partial def typeset (f p : Int32) : Proc Bool := proc do
  let c ← curChr.get
  if c >= (← fontBc.get f) && c <= (← fontEc.get f) then
    let i ← charInfo f (← curL.get)
    if charExists i then
      tailAppend p
      return ← lookAhead f i
  charWarning f c (← places.get p)
  freeAvail p
  return false

/-- §1037. Moves the cursor past the ligature `p`. -/
private partial def moveLigature (f p : Int32) : Proc Bool := proc do
  let c ← ligPtr p
  if c > null then tailAppend c
  let next ← link p
  ligStack.set next
  freeNode p smallNodeSize
  let i ← charInfo f (← curL.get)
  ligaturePresent.set true
  if next != null then
    curR.set (← character next)
    startProgram f i
  else if c > null then lookAhead f i
  else
    curR.set (← bchar.get)
    startProgram f i

/-- §1038. Reads the token after the character with the information word `i`. -/
private partial def lookAhead (f i : Int32) : Proc Bool := proc do
  getNext
  if isCharacter (← curCmd.get) then return ← nextCharacter f i
  xToken
  let cmd ← curCmd.get
  if isCharacter cmd then nextCharacter f i
  else if cmd == charNumCmd then
    scanCharNum
    curChr.set (← curVal.get)
    nextCharacter f i
  else
    if cmd == noBoundaryCmd then bchar.set nonChar
    curR.set (← bchar.get)
    ligStack.set null
    startProgram f i

/-- §1038. Puts the current character on the right of the cursor. -/
private partial def nextCharacter (f i : Int32) : Proc Bool := proc do
  let c ← curChr.get
  adjustSpaceFactor c
  if ← checksClasses.get then if ← readBeforeCharacter then return false
  let p ← getAvail
  setKind p f c
  notePlace p
  ligStack.set p
  curR.set (if c == (← falseBchar.get) then nonChar else c)
  startProgram f i

/-- §1039. Looks for the ligature or kern that the character with the information word `i` makes with the next one. A kern
that pdfTeX adds by itself goes before both. -/
private partial def startProgram (f i : Int32) : Proc Bool := proc do
  if ← hasCharacterKerns.get then
    let p ← ligStack.get
    let kern ← characterKernWidth f (← curL.get) (← if p == null then pure nonChar else character p)
    if kern != 0 then
      wrapUp f true kern
      return ← moveCursor f
  let r ← curR.get
  if charTag i != ligTag || r == nonChar then
    wrapUp f true
    moveCursor f
  else
    let k ← ligKernStart f i
    let j ← fontInfo.get k
    if skipByte j <= stopFlag then runProgram f i r k j
    else
      let k ← ligKernRestart f j
      runProgram f i r k (← fontInfo.get k)

/-- §1039. Goes on with the instruction `j`, which is at `k`. -/
private partial def runProgram (f i r k j : Int32) : Proc Bool := proc do
  if nextChar j == r && skipByte j <= stopFlag then doInstruction f i j
  else if skipByte j >= stopFlag then
    wrapUp f true
    moveCursor f
  else
    let k := k + skipByte j + 1
    runProgram f i r k (← fontInfo.get k)

/-- §1040. Carries out an instruction of a ligature and kerning program. -/
private partial def doInstruction (f i j : Int32) : Proc Bool := proc do
  let op := opByte j
  if op >= kernFlag then
    wrapUp f true
    tailAppend (← newKern (← charKern f j))
    return ← moveCursor f
  let stack ← ligStack.get
  if (← curL.get) == nonChar then lftHit.set true
  else if stack == null then rtHit.set true
  let c := remByte j
  if op == 1 || op == 5 then
    curL.set c
    ligaturePresent.set true
    afterLigature f (← charInfo f c) op
  else if op == 2 || op == 6 then
    curR.set c
    if stack == null then
      ligStack.set (← newLigItem c)
      bchar.set nonChar
    else if ← isCharNode stack then
      let p ← newLigItem c
      setLigPtr p stack
      ligStack.set p
    else setCharacter stack c
    afterLigature f i op
  else if op == 3 then
    curR.set c
    let p ← newLigItem c
    setLink p stack
    ligStack.set p
    afterLigature f i op
  else if op == 7 || op == 11 then
    wrapUp f false
    curQ.set (← tail.get)
    curL.set c
    ligaturePresent.set true
    afterLigature f (← charInfo f c) op
  else
    curL.set c
    ligaturePresent.set true
    if stack == null then
      wrapUp f true
      moveCursor f
    else moveLeft f stack

/-- §1040. Goes on after an instruction that left the cursor where it is or, if `op` is above 4, moves it. -/
private partial def afterLigature (f i op : Int32) : Proc Bool := proc do
  if op > 4 && op != 7 then
    wrapUp f true
    moveCursor f
  else if (← curL.get) < nonChar then startProgram f i
  else
    let k ← bcharLabel.get f
    runProgram f i (← curR.get) k (← fontInfo.get k)

end

/-- §1034. Appends the current character and those that follow it to the current list. -/
def mainLoop : Proc Bool := proc do
  let checksClasses_ := (← xeTeXInterCharTokens.get) > 0
  checksClasses.set checksClasses_
  if checksClasses_ then prevClass.set charClassBoundary
  let f ← curFont.get
  if ← isOpenType f then return ← appendWords f
  let c ← curChr.get
  adjustSpaceFactor c
  if checksClasses_ then if ← readBeforeCharacter then return false
  bchar.set (← fontBchar.get f)
  falseBchar.set (← fontFalseBchar.get f)
  if (← mode.get) > 0 then
    if (← language.get) != (← clang.get) then fixLanguage
  let p ← getAvail
  setKind p f c
  notePlace p
  ligStack.set p
  hasCharacterKerns.set ((← pdfPrependKern.get) > 0 || (← pdfAppendKern.get) > 0)
  let kern ← if ← hasCharacterKerns.get then characterKernWidth f nonChar c else pure 0
  if kern != 0 then tailAppend (← newCharacterKern kern)
  curQ.set (← tail.get)
  let isCancelled ← cancelBoundary.get
  cancelBoundary.set false
  let k ← if isCancelled || kern != 0 then pure nonAddress else bcharLabel.get f
  if k == nonAddress then
    curL.set c
    typeset f p
  else
    curL.set nonChar
    curR.set c
    runProgram f 0 c k (← fontInfo.get k)

/-! ## Spaces (§1041–§1044) -/

/-- §1042. The glue between words in the current font. -/
private def fontSpace : Proc Pointer := proc do
  let f ← curFont.get
  let spec ← fontGlue.get f
  if spec != null then return spec
  let spec ← newSpec zeroGlue
  setWidth spec (← space f)
  setStretch spec (← spaceStretch f)
  setShrink spec (← spaceShrink f)
  fontGlue.set f spec
  return spec

/-- §1041. Appends a space between words that ignores the space factor. -/
def appendNormalSpace : Proc Unit := proc do
  let p ← if (← spaceSkip.get) == zeroGlue then do newGlue (← fontSpace) else newParamGlue spaceSkip
  if (← pdfAdjustInterwordGlue.get) > 0 then adjustSpace p
  tailAppend p

/-- §1043. Appends a space between words when the space factor is not 1000. It does not count if codes for the character
before a space say how wide that is. -/
def appSpace : Proc Unit := proc do
  if (← pdfAdjustInterwordGlue.get) > 0 then return ← appendNormalSpace
  let factor ← spaceFactor.get
  if factor >= 2000 && (← xspaceSkip.get) != zeroGlue then tailAppend (← newParamGlue xspaceSkip)
  else
    let spec ← newSpec (← if (← spaceSkip.get) != zeroGlue then spaceSkip.get else fontSpace)
    if factor >= 2000 then setWidth spec ((← width spec) + (← extraSpace (← curFont.get)))
    setStretch spec (← xnOverD (← stretch spec) factor 1000)
    setShrink spec (← xnOverD (← shrink spec) 1000 factor)
    let p ← newGlue spec
    setGlueRefCount spec null
    tailAppend p

end Tex.Engine
