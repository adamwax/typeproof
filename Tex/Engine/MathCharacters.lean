import Tex.XeTeX.MathGlyphs

/-!
# Characters in formulas (§722–§724, §740, §741, §752, §753, §755)

A field of a noad names a character by its family. Which font that means depends on the size, so TeX looks the character
up only when it typesets the formula, with `fetch`.
-/

namespace Tex.Engine

/-- §555. The information word of a character that does not exist. -/
private abbrev nullCharacter : Int32 := 0

/-- §723. Complains that the family of the character in field `a` has no font of the current size. -/
private def undefinedFamily (a : Pointer) : Proc Unit := proc do
  printErr ""
  printSize (← curSize.get)
  printChar ' '
  printInt (← fam a)
  print " is undefined (character "
  printCharacter (← curC.get)
  printChar ')'
  help #["Somewhere in the math formula just ended, you used the",
    "stated character from an undefined font family. For example,",
    "plain TeX doesn't allow \\it or \\sl in subscripts. Proceed,",
    "and I'll try to forget that I needed that character."]
  error
  curI.set nullCharacter
  setMathType a empty

/-- §722. Unpacks the character in field `a` into `curF`, `curC` and `curI`, or complains and empties the field if there
is no such character. OpenType fonts have something for every character, but nothing that `curI` could hold. -/
def fetch (a : Pointer) : Proc Unit := proc do
  let c ← chrIn a
  let f ← famFnt ((← fam a) + (← curSize.get))
  curC.set c
  curF.set f
  if f == nullFont then undefinedFamily a
  else if ← isOpenType f then curI.set nullCharacter
  else
    curI.set (← if c >= (← fontBc.get f) && c <= (← fontEc.get f) then charInfo f c else pure nullCharacter)
    if !charExists (← curI.get) then
      charWarning f c (← places.get a) (isMath := true)
      setMathType a empty
      curI.set nullCharacter

/-! ## Ligatures and kerns (§741, §752, §753, §755) -/

/-- §753. Does what the ligature instruction `j` says to the characters in noad `q` and in noad `p` after it. -/
private def makeLigature (q p : Pointer) (j : Int32) : Proc Unit := proc do
  let op := opByte j
  if op == 1 || op == 5 then setChrIn (nucleus q) (remByte j)
  else if op == 2 || op == 6 then setChrIn (nucleus p) (remByte j)
  else if op == 3 || op == 7 || op == 11 then
    let r ← newNoad
    setMathCodeIn (nucleus r) (packMathCode 0 (← fam (nucleus q)) (remByte j))
    copyPlace (nucleus r) (nucleus q)
    setLink q r
    setLink r p
    setMathType (nucleus r) (if op < 11 then mathChar else mathTextChar)
  else
    setLink q (← link p)
    setChrIn (nucleus q) (remByte j)
    copyCharacter (subscr q) (subscr p)
    copyCharacter (supscr q) (supscr p)
    freeNode p noadSize

/-- §752. Puts in the ligature or kern that the font has for the character in noad `q` and the one after it. -/
partial def makeOrd (q : Pointer) : Proc Unit := proc do
  if (← mathType (subscr q)) != empty || (← mathType (supscr q)) != empty then return
  if (← mathType (nucleus q)) != mathChar then return
  let p ← link q
  if p == null then return
  let t ← type p
  if t < ordNoad || t > punctNoad then return
  if (← mathType (nucleus p)) != mathChar || (← fam (nucleus p)) != (← fam (nucleus q)) then return
  setMathType (nucleus q) mathTextChar
  fetch (nucleus q)
  let i ← curI.get
  if charTag i == ligTag then
    let f ← curF.get
    curC.set (← chrIn (nucleus p))
    obey p f (← ligKernProgram f i)
where
  /-- §752, §753. Obeys the program of font `f` from the instruction at `a` on. -/
  obey (p : Pointer) (f a : Int32) : Proc Unit := proc do
    let j ← fontInfo.get a
    curI.set j
    if nextChar j == (← curC.get) && skipByte j <= stopFlag then
      if opByte j >= kernFlag then
        let r ← newKern (← charKern f j)
        setLink r (← link q)
        setLink q r
      else
        makeLigature q p j
        if opByte j <= 3 then
          setMathType (nucleus q) mathChar
          makeOrd q
    else if skipByte j < stopFlag then obey p f (a + skipByte j + 1)

/-- §755. Translates the character in the nucleus of noad `q` into `newHlist q`. Returns its italic correction if the
noad has a subscript, which must not be moved by it. -/
def makeCharacter (q : Pointer) : Proc Scaled := proc do
  fetch (nucleus q)
  let f ← curF.get
  let inWord := (← mathType (nucleus q)) == mathTextChar
  if ← isOpenType f then
    let p ← newMathCharacter f (← curC.get) (nucleus q)
    if inWord && !(← isMathFont f) then finish p 0
    else
      let glyph := (← glyphNumber p).toUInt32
      finish p ((← openedFont? f).elim 0 (Int32.ofInt <| ·.font.mathItalicCorrection glyph))
  else
    let i ← curI.get
    if !charExists i then
      setNewHlist q null
      return 0
    let p ← newCharacter f (← curC.get)
    copyPlace p (nucleus q)
    finish p (← if inWord && (← space f) != 0 then pure 0 else charItalic f i)
where
  /-- §755. Adds the italic correction `delta` to the character `p`, unless there is a subscript. -/
  finish (p : Pointer) (delta : Scaled) : Proc Scaled := proc do
    setNewHlist q p
    if delta == 0 || (← mathType (subscr q)) != empty then return delta
    setLink p (← newKern delta)
    return 0

/-! ## Accents (§740, §741) -/

/-- §741. How far to the right an accent goes over the character in field `a`: its kern with the `\skewchar`. -/
def skew (a : Pointer) : Proc Scaled := proc do
  if (← mathType a) != mathChar then return 0
  fetch a
  if !charExists (← curI.get) then return 0
  let f ← curF.get
  kernBetween f (← curC.get) (← skewChar.get f)

/-- Where the middle of an accent goes over the nucleus of noad `q`, if its font can say that: that takes a character of an
OpenType font there, which can have other accents already. -/
partial def accentPlace? (q : Pointer) : TexM (Option Scaled) := do
  let a := nucleus q
  let kind ← mathType a
  if kind == mathChar then
    fetch a
    let f ← curF.get
    let some { font, .. } ← openedFont? f | return none
    return some (Int32.ofInt (font.accentPosition (← glyphByItself f (← curC.get)).toUInt32))
  if kind != subMlist then return none
  let first ← info a
  if first == null then return none
  if (← type first) != accentNoad then return none
  accentPlace? first

/-- §740. The largest variant of the accent `c` in font `f` that is not wider than `w`, where `i` is the information
word of `c`. -/
partial def largestAccent (f c i : Int32) (w : Scaled) : Proc Int32 := proc do
  if charTag i != listTag then return c
  let y := remByte i
  let i ← charInfo f y
  if !charExists i then return c
  if (← charWidth f i) > w then return c
  largestAccent f y i w

end Tex.Engine
