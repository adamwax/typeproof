import Tex.XeTeX.MathGlyphs

/-!
# Delimiters (§706–§714)

A delimiter names a small character and a large one. Each can be the first of a list of ever larger characters, and the
last character of such a list can stand for a recipe by which TeX builds a delimiter of any size from pieces.
-/

namespace Tex.Engine

/-- §709. A box with the character `c` of font `f`, which field `a` of a noad asks for. Its width includes the italic
correction. -/
def charBox (f c : Int32) (a : Pointer) : Proc Pointer := proc do
  let q ← charInfo f c
  let hd := heightDepth q
  let b ← newNullBox
  setWidth b ((← charWidth f q) + (← charItalic f q))
  setHeight b (← charHeight f hd)
  setDepth b (← charDepth f hd)
  let p ← getAvail
  setKind p f c
  copyPlace p a
  setListPtr b p
  return b

/-- §711. Puts the character `c` of font `f` on top of what is in the box `b`, for the delimiter `d`. -/
private def stackIntoBox (b : Pointer) (f c : Int32) (d : Pointer) : Proc Unit := proc do
  let p ← charBox f c d
  setLink p (← listPtr b)
  setListPtr b p
  setHeight b (← height p)

/-- §712. The height plus depth of the character `c` of font `f`. -/
private def heightPlusDepth (f c : Int32) : Proc Scaled := proc do
  let hd := heightDepth (← charInfo f c)
  return (← charHeight f hd) + (← charDepth f hd)

/-- §714. Adds `step` to `w` until that is at least `v`, and returns how often it did with the sum. -/
private partial def extend (w v step n : Int32) : Int32 × Scaled :=
  if w < v then extend (w + step) v step (n + 1) else (n, w)

/-- §713, §714. A box for the delimiter `d` whose height plus depth is at least `v`, built from the pieces that the recipe
`r` names in font `f`. -/
private def extensible (d : Pointer) (f r : Int32) (v : Scaled) : Proc Pointer := proc do
  let b ← newNullBox
  setType b vlistNode
  let top := byte0 r
  let mid := byte1 r
  let bot := byte2 r
  let rep := byte3 r
  let u ← heightPlusDepth f rep
  let q ← charInfo f rep
  setWidth b ((← charWidth f q) + (← charItalic f q))
  let mut size := 0
  for c in [bot, mid, top] do
    if c != 0 then size := size + (← heightPlusDepth f c)
  let (n, w) := if u > 0 then extend size v (if mid != 0 then u + u else u) 0 else (0, size)
  if bot != 0 then stackIntoBox b f bot d
  for _ in upTo 1 n do stackIntoBox b f rep d
  if mid != 0 then
    stackIntoBox b f mid d
    for _ in upTo 1 n do stackIntoBox b f rep d
  if top != 0 then stackIntoBox b f top d
  setDepth b (w - (← height b))
  return b

/-- §706. How far the search for a delimiter has got. -/
private structure Search where
  /-- The font of the largest character so far, or `nullFont` if there is none. -/
  f : Int32 := nullFont
  /-- The largest character so far, or the number of its glyph if `f` is an OpenType font. -/
  c : Int32 := 0
  /-- The height plus depth of the largest character so far. -/
  w : Scaled := 0
  /-- The information word of the last character looked at. -/
  q : Int32 := 0
  /-- Whether the last character looked at is large enough, or can be. -/
  found : Bool := false
  /-- The pieces from which an OpenType font builds the character. -/
  parts : Array Font.OpenType.GlyphPart := #[]

/-- §708. Looks at the list of characters that starts with `y` in font `g`. -/
private partial def searchList (g y : Int32) (v : Scaled) (best : Search) : TexM Search := do
  let q ← charInfo g y
  if !charExists q then return { best with q }
  if charTag q == extTag then return { best with f := g, c := y, q, found := true }
  let hd := heightDepth q
  let u := (← charHeight g hd) + (← charDepth g hd)
  let best := if u > best.w then { f := g, c := y, w := u, q, found := u >= v } else { best with q }
  if best.found || charTag q != listTag then return best
  searchList g (remByte q) v best

/-- What OpenType font `g` has for the character `x`: the smallest glyph that is high enough, pieces for one, or the largest
glyph. -/
private def searchGlyphs (g x : Int32) (v : Scaled) : TexM Search := do
  let some { font, .. } ← openedFont? g | return {}
  let glyph := font.glyph x.toUInt32
  let larger := font.largerGlyphs glyph false
  if let some { glyph, length } := larger.find? (·.length ≥ v.toInt) then
    return { f := g, c := glyph.toInt32, w := Int32.ofInt length, found := true }
  let parts := font.parts glyph false
  let largest := larger.foldl (init := { glyph, length := 0 }) fun largest next =>
    if next.length > largest.length then next else largest
  return { f := g, c := largest.glyph.toInt32, w := Int32.ofInt largest.length, parts, found := !parts.isEmpty }

/-- §707. Looks at the lists that start with `x` in font `z` of the table of families and in the fonts of the same
family for larger sizes. -/
private partial def searchFamily (z x : Int32) (v : Scaled) (best : Search) : TexM Search := do
  let g ← famFnt z
  let best ←
    if ← isOpenType g then searchGlyphs g x v
    else if g != nullFont && x >= (← fontBc.get g) && x <= (← fontEc.get g) then searchList g x v best else pure best
  if best.found || z < scriptSize then return best
  searchFamily (z - scriptSize) x v best

/-- §706. A box with the smallest variant of the delimiter `d` whose height plus depth is at least `v`, or with the
largest one there is. It is centered on the axis for size `s`. -/
def varDelimiter (d : Pointer) (s : Int32) (v : Scaled) : Proc Pointer := proc do
  let search (variant : Int32) (best : Search) : TexM Search :=
    if variant != 0 then searchFamily (mathFamily variant + s) (mathChr variant) v best else pure best
  let best ← search (← smallVariant d) {}
  let best ← if best.found then pure best else search (← largeVariant d) best
  let b ←
    if best.f == nullFont then do
      let b ← newNullBox
      setWidth b (← nullDelimiterSpace.get)
      pure b
    else if ← isOpenType best.f then do
      let small ← smallVariant d
      let c := mathChr (← if small == 0 then largeVariant d else pure small)
      if best.parts.isEmpty then glyphBox best.f best.c c d else buildGlyph best.f best.parts v false d
    else if charTag best.q == extTag then do
      extensible d best.f (← fontInfo.get ((← extenBase.get best.f) + remByte best.q)) v
    else charBox best.f best.c d
  setShiftAmount b (half ((← height b) - (← depth b)) - (← axisHeight s))
  return b

end Tex.Engine
