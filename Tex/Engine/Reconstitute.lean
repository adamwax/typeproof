import Tex.Engine.ShipOut

/-!
# Reconstituting a word (§905–§911)

Hyphenation replaces the nodes of a word by new ones that it makes from the characters in `hu`. `reconstitute` does
this for the shortest prefix of a word that ligatures and kerns do not tie to the rest.
-/

namespace Tex.Engine

/-- §906. The local variables of `reconstitute`, which is translating the characters `hu[j..n]`. -/
private structure Cursor where
  /-- The last character before the cursor. -/
  j : Int32
  n : Int32
  /-- The boundary character that follows the word, or `nonChar`. -/
  bchar : Int32
  /-- The hyphen to try at each place where one may go, or `nonChar` when that is over. -/
  hchar : Int32
  /-- The hyphen to try at the cursor before `curR`, or `nonChar`. -/
  curRh : Int32 := nonChar
  /-- The last node of the translation. -/
  t : Pointer

/-- §908. Appends a character to the translation. -/
private def appendCharNode (x : Cursor) (c : Int32) : TexM Cursor := do
  let p ← getAvail
  setLink x.t p
  setKind p (← hf.get) c
  return { x with t := p }

/-- Notes that word `p` has the character `hu[k]`. -/
private def notePlaceInWord (p : Pointer) (k : Int32) : TexM Unit := do
  if ← marksSources.get then places.set p (← huPlaces.get k)

/-- §908. Sets `curR` to the character after the cursor. -/
private def setCurR (x : Cursor) : TexM Cursor := do
  curR.set (← if x.j < x.n then hu.get (x.j + 1) else pure x.bchar)
  return { x with curRh := if odd (← hyf.get x.j) then x.hchar else nonChar }

/-- §908. Appends the characters of `initList` from `p` on. -/
private partial def appendInitList (x : Cursor) (p : Pointer) : TexM Cursor := do
  if p == null then return x
  let x ← appendCharNode x (← character p)
  copyPlace x.t p
  appendInitList x (← link p)

/-- §910. Turns the characters after `curQ` into a ligature, if one is present. It ends the word if `endsWord` holds
and nothing is left on the stack. -/
private def wrapLig (x : Cursor) (endsWord : Bool) : TexM Cursor := do
  if !(← ligaturePresent.get) then return x
  let q ← curQ.get
  let p ← newLigature (← hf.get) (← curL.get) (← link q)
  if ← lftHit.get then
    setSubtype p 2
    lftHit.set false
  if endsWord && (← ligStack.get) == null then
    setSubtype p ((← subtype p) + 1)
    rtHit.set false
  setLink q p
  ligaturePresent.set false
  return { x with t := p }

/-- §910. Takes an item off the ligature stack, and appends the character that came with it, if any. -/
private def popLigStack (x : Cursor) : TexM Cursor := do
  let p ← ligStack.get
  let original ← ligPtr p
  let x ← if original != null then do
      setLink x.t original
      pure { x with t := original, j := x.j + 1 }
    else pure x
  let next ← link p
  ligStack.set next
  freeNode p smallNodeSize
  if next == null then setCurR x
  else
    curR.set (← character next)
    return x

mutual

/-- §909. Looks for a ligature or a kern at the cursor, and returns `j` when the cursor has moved past everything that
is tied together. -/
private partial def translate (x : Cursor) : Proc Int32 := proc do
  let f ← hf.get
  let c ← curL.get
  if c == nonChar then
    let k ← bcharLabel.get f
    if k == nonAddress then moveOn x 0 else runProgram x k (← fontInfo.get k)
  else
    let i ← charInfo f c
    if charTag i != ligTag then moveOn x 0
    else
      let k ← ligKernStart f i
      let q ← fontInfo.get k
      if skipByte q > stopFlag then
        let k ← ligKernRestart f q
        runProgram x k (← fontInfo.get k)
      else runProgram x k q

/-- §909. Carries out the ligature and kerning program from the instruction `q` at `k` on. -/
private partial def runProgram (x : Cursor) (k q : Int32) : Proc Int32 := proc do
  let triesHyphen := x.curRh < nonChar
  let testChar ← if triesHyphen then pure x.curRh else curR.get
  if nextChar q == testChar && skipByte q <= stopFlag then
    if triesHyphen then
      hyphenPassed.set x.j
      translate { x with hchar := nonChar, curRh := nonChar }
    else
      let x ← if x.hchar < nonChar && odd (← hyf.get x.j) then do
          hyphenPassed.set x.j
          pure { x with hchar := nonChar }
        else pure x
      if opByte q < kernFlag then replaceByLigature x q else moveOn x (← charKern (← hf.get) q)
  else if skipByte q >= stopFlag then
    if x.curRh == nonChar then moveOn x 0 else translate { x with curRh := nonChar }
  else
    let k := k + skipByte q + 1
    runProgram x k (← fontInfo.get k)

/-- §911. Carries out the ligature instruction `q`. -/
private partial def replaceByLigature (x : Cursor) (q : Int32) : Proc Int32 := proc do
  if (← curL.get) == nonChar then lftHit.set true
  if x.j == x.n && (← ligStack.get) == null then rtHit.set true
  let op := opByte q
  let c := remByte q
  if op == 1 || op == 5 then
    curL.set c
    ligaturePresent.set true
    goOn x op
  else if op == 2 || op == 6 then
    curR.set c
    let stack ← ligStack.get
    if stack != null then
      setCharacter stack c
      goOn x op
    else
      let item ← newLigItem c
      ligStack.set item
      if x.j == x.n then goOn { x with bchar := nonChar } op
      else
        let p ← getAvail
        setLigPtr item p
        setKind p (← hf.get) (← hu.get (x.j + 1))
        notePlaceInWord p (x.j + 1)
        goOn x op
  else if op == 3 then
    curR.set c
    let stack ← ligStack.get
    let item ← newLigItem c
    ligStack.set item
    setLink item stack
    goOn x op
  else if op == 7 || op == 11 then
    let x ← wrapLig x false
    curQ.set x.t
    curL.set c
    ligaturePresent.set true
    goOn x op
  else
    curL.set c
    ligaturePresent.set true
    if (← ligStack.get) != null then goOn (← popLigStack x) op
    else if x.j == x.n then moveOn x 0
    else
      let x ← appendCharNode x (← curR.get)
      notePlaceInWord x.t (x.j + 1)
      goOn (← setCurR { x with j := x.j + 1 }) op

/-- §911. Goes on after a ligature instruction, which may say that the cursor has to move. -/
private partial def goOn (x : Cursor) (op : Int32) : Proc Int32 := proc do
  if op > 4 && op != 7 then moveOn x 0 else translate x

/-- §910. Finishes what is before the cursor, with a kern of width `w` after it, and stops if the stack is empty. -/
private partial def moveOn (x : Cursor) (w : Scaled) : Proc Int32 := proc do
  let x ← wrapLig x (← rtHit.get)
  let x ← if w != 0 then do
      let p ← newKern w
      if ← writesSynctex.get then setNodeSource p 0 0
      setLink x.t p
      pure { x with t := p }
    else pure x
  let stack ← ligStack.get
  if stack == null then return x.j
  curQ.set x.t
  curL.set (← character stack)
  ligaturePresent.set true
  translate (← popLigStack x)

end

/-- §906. Puts the translation of the characters `hu[j..m]` into a list at `holdHead`, for the smallest `m` such that
the rest does not depend on them, and returns `m`. `bchar` is the boundary character after `hu[n]`. If a hyphen `hchar`
after some character would have changed the result, `hyphenPassed` is the position of the first. -/
def reconstitute (j n bchar hchar : Int32) : Proc Int32 := proc do
  hyphenPassed.set 0
  let start ← holdHead
  setLink start null
  let c ← hu.get j
  curL.set c
  curQ.set start
  let mut x : Cursor := { j, n, bchar, hchar, t := start }
  if j == 0 then
    let isLigature ← initLig.get
    ligaturePresent.set isLigature
    if isLigature then lftHit.set (← initLft.get)
    x := ← appendInitList x (← initList.get)
  else if c < nonChar then
    x := ← appendCharNode x c
    notePlaceInWord x.t j
  ligStack.set null
  translate (← setCurR x)

end Tex.Engine
