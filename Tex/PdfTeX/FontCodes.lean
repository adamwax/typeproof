import Tex.Engine.FontMetrics
import Tex.Engine.Nest
import Tex.PdfTeX.Codes

/-!
# Integers for the characters of a font

Most of them are about microtypography, such as how far a character may go into the margin. A font has a table for such a
code only once one of its values has been set.
-/

namespace Tex.Engine

/-- Where a font has the number of its table for a code from `lpCode` to `knAcCode`. -/
@[inline] private def tableOf (code : Int32) : FontField := ⟨lpTable.offset + (code - lpCode).toUInt32⟩

/-- The value that a code has until it is set. -/
@[inline] private def firstValue (code : Int32) : Int32 := if code == efCode then 1000 else 0

/-- What a code from `lpCode` to `knAcCode` is for character `c` of font `f`. -/
@[inline] def fontCode (code f c : Int32) : TexM Int32 := do
  let table ← (tableOf code).get f
  if table != 0 then return ← fontCodes.get (256 * table + c)
  if ← isXeTeX.get then return (← (← env).xeTeX.get).marginCodes.getD (code, f, c) 0
  return firstValue code

/-- Sets such a code, to the nearest value that it can have. XeTeX has no limits for them. -/
private def setFontCode (code f c value : Int32) : Proc Unit := proc do
  if ← isXeTeX.get then
    return ← (← env).xeTeX.modify fun state => { state with marginCodes := state.marginCodes.insert (code, f, c) value }
  if (← (tableOf code).get f) == 0 then
    let table := (← codeTables.get) + 1
    let last := Int32.ofNat fontCodes.size / 256 - 1
    if table > last then overflow "font codes" last
    for k in upTo 0 255 do fontCodes.set (256 * table + k) (firstValue code)
    codeTables.set table
    (tableOf code).set f table
  let least := if code == efCode then 0 else -1000
  fontCodes.set (256 * (← (tableOf code).get f) + c) (max least (min 1000 value))

/-- Such a code, which is in thousandths of the font's quad, as a dimension. A font of wider or narrower characters has the
codes and the quad of the original. -/
def codeWidth (code f c : Int32) : Proc Scaled := proc do
  let original ← originalFont.get f
  let f := if original == nullFont then f else original
  return roundXnOverD (← quad f) (← fontCode code f c) 1000

/-- The kern that `\pdfappendkern` and `\pdfprependkern` ask for between two characters. One of them can be `nonChar`. -/
def characterKernWidth (f l r : Int32) : Proc Scaled := proc do
  let after ← if l != nonChar && (← pdfAppendKern.get) > 0 then codeWidth knAcCode f l else pure 0
  let before ← if r != nonChar && (← pdfPrependKern.get) > 0 then codeWidth knBcCode f r else pure 0
  return after + before

def newCharacterKern (w : Scaled) : Proc Pointer := proc do
  let p ← newKern w
  setSubtype p characterKern
  return p

/-- The node before `q` in the list that starts with `p`. -/
private partial def nodeBefore (q p : Pointer) : Proc Pointer := proc do
  let next ← link p
  if next == q then return p else nodeBefore q next

/-- Where the character is that the current list has at `q`, itself or as a ligature or before a kern from
`\pdfappendkern`. The result is null if there is something else. -/
private partial def characterAt (q : Pointer) : Proc Pointer := proc do
  if q == (← head.get) then return null
  if ← isCharNode q then return q
  let t ← type q
  if t == ligatureNode then return ligChar q
  if t == kernNode && (← subtype q) == characterKern then characterAt (← nodeBefore q (← head.get)) else return null

/-- Changes the space `p` by what the codes of the character before it say. -/
def adjustSpace (p : Pointer) : Proc Unit := proc do
  let q ← characterAt (← tail.get)
  if q == null then return
  let f ← font q
  let c ← character q
  let wider ← codeWidth knBsCode f c
  let stretchier ← codeWidth stBsCode f c
  let tighter ← codeWidth shBsCode f c
  if wider == 0 && stretchier == 0 && tighter == 0 then return
  let old ← gluePtr p
  let spec ← newSpec old
  setWidth spec ((← width spec) + wider)
  setStretch spec ((← stretch spec) + stretchier)
  setShrink spec ((← shrink spec) + tighter)
  setGluePtr p spec
  deleteGlueRef old

/-- The information word of a character, or 0 if the font does not have it. -/
private def wordOf (f c : Int32) : Proc Int32 := proc do
  if c < (← fontBc.get f) || c > (← fontEc.get f) then return 0
  let i ← charInfo f c
  return if charExists i then i else 0

/-- A tag as `\tagcode` shows it: a power of 2, or 0 if there is none. -/
private def tagValue (tag : Int32) : Int32 := if tag == extTag then 4 else tag

/-- Takes away the tag of a character if `values` is a sum that contains its `tagValue`. -/
private def removeTag (f c values : Int32) : Proc Unit := proc do
  let i ← wordOf f c
  if tagValue (charTag i) &&& values != 0 then fontInfo.set ((← charBase.get f) + c) (i - 256 * charTag i)

/-- `\pdfnoligatures`. The font's kerns go as well. -/
def removeLigatures (f : Int32) : Proc Unit := proc do
  for c in upTo (← fontBc.get f) (← fontEc.get f) do removeTag f c (tagValue ligTag)

/-- Whether an operand of `assignFontIntCmd` is about one character of a font. -/
@[inline] def isForCharacter (code : Int32) : Bool := code >= lpCode && code != noLigaturesCode

/-- What an operand of `assignFontIntCmd` is for font `f`, and for its character `c` if it is about one. -/
def fontInteger (code f c : Int32) : Proc Int32 := proc do
  if code == 0 then hyphenChar.get f
  else if code == 1 then skewChar.get f
  else if code == tagCode then
    let i ← wordOf f c
    return if i == 0 then -1 else tagValue (charTag i)
  else if code == noLigaturesCode then
    for c in upTo (← fontBc.get f) (← fontEc.get f) do
      if odd (charTag (← wordOf f c)) then return 0
    return 1
  else fontCode code f c

/-- Sets an operand of `assignFontIntCmd`. Tags can only be taken away. -/
def setFontInteger (code f c value : Int32) : Proc Unit := proc do
  if code == 0 then hyphenChar.set f value
  else if code == 1 then skewChar.set f value
  else if code == tagCode then removeTag f c (max 0 (min 7 (-value)))
  else setFontCode code f c value

end Tex.Engine
