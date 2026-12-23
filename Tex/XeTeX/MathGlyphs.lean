import Tex.Engine.Characters
import Tex.Engine.Noads

/-!
# Glyphs in formulas

In a formula, XeTeX sets each character of an OpenType font by itself, as a node for its glyph. A font for mathematics leads from
there to larger glyphs, such as those for a bracket or a sum, and to pieces from which one of any size can be built.
-/

namespace Tex.Engine

open Font.OpenType (GlyphPart PlacedPart)

/-- Makes the box `b` as large as the glyph or box `p`. -/
private def takeSize (b p : Pointer) : TexM Unit := do
  setWidth b (← width p)
  setHeight b (← height p)
  setDepth b (← depth p)

/-- A node for a glyph of OpenType font `f` that stands for the character `c`, which field `a` of a noad asks for. -/
private def newMathGlyph (f glyph c : Int32) (a : Pointer) : Proc Pointer := proc do
  let p ← newGlyph f glyph c
  copyPlace (p + 1) a
  return p

/-- A node for the character `c` of OpenType font `f`, which field `a` of a noad asks for. -/
def newMathCharacter (f c : Int32) (a : Pointer) : Proc Pointer := proc do newMathGlyph f (← glyphByItself f c) c a

/-- A box with a glyph of OpenType font `f` for the delimiter in field `a`, whose character is `c`. -/
def glyphBox (f glyph c : Int32) (a : Pointer) : Proc Pointer := proc do
  let b ← newNullBox
  setType b vlistNode
  let p ← newMathGlyph f glyph c a
  setListPtr b p
  takeSize b p
  return b

/-- A box with a glyph of OpenType font `f` that is built from pieces for field `a` of a noad. It is as wide as `size` if
`isHorizontal`, and else as high, unless the pieces are too long or too short for that. -/
def buildGlyph (f : Int32) (parts : Array GlyphPart) (size : Scaled) (isHorizontal : Bool) (a : Pointer) :
    Proc Pointer := proc do
  let b ← newNullBox
  if !isHorizontal then setType b vlistNode
  let some { font, .. } ← openedFont? f | return b
  let mut nodes := #[]
  let mut natural := 0
  let mut flexible := 0
  for { glyph, mostOverlap, leastOverlap } in font.assemble parts size.toInt do
    if mostOverlap > 0 then
      let spec ← newSpec zeroGlue
      setWidth spec (Int32.ofInt (-mostOverlap))
      setStretch spec (Int32.ofInt (mostOverlap - leastOverlap))
      let glue ← newGlue spec
      setGlueRefCount spec null
      nodes := nodes.push glue
      natural := natural - Int32.ofInt mostOverlap
      flexible := flexible + Int32.ofInt (mostOverlap - leastOverlap)
      /- With each overlap, XeTeX forgets how wide the pieces below are. -/
      setWidth b 0
    let p ← newMathGlyph f glyph.toInt32 0 a
    /- XeTeX counts the first piece of a wide glyph neither for its height nor for its depth. -/
    if !isHorizontal then setWidth b (max (← width b) (← width p))
    else if !nodes.isEmpty then
      setHeight b (max (← height b) (← height p))
      setDepth b (max (← depth b) (← depth p))
    nodes := nodes.push p
    natural := natural + (← if isHorizontal then width p else pure ((← height p) + (← depth p)))
  let mut list := null
  for p in if isHorizontal then nodes.reverse else nodes do
    setLink p list
    list := p
  setListPtr b list
  let missing := min (size - natural) flexible
  if missing > 0 then
    setGlueSign b stretching
    setGlueSet b (missing.toFloat / flexible.toFloat)
    natural := natural + missing
  if isHorizontal then setWidth b natural else setHeight b natural
  return b

/-! ## Operators (§749) -/

/-- Takes a larger glyph for the operator in the box `x` if `isLarge`, for the noad whose nucleus is `a`. The box becomes as large
as the glyph alone, without the italic correction, which is returned. -/
def growOperator (x : Pointer) (isLarge : Bool) (a : Pointer) : Proc Scaled := proc do
  let p ← listPtr x
  if !(← isGlyph p) then return 0
  let f ← wordFont p
  let some { font, .. } ← openedFont? f | return 0
  if isLarge then
    let least := max (font.mathConstant .displayOperatorMinHeight) (((← height p) + (← depth p)).toInt * 5 / 4)
    let glyph := (← glyphNumber p).toUInt32
    let larger := font.largerGlyphs glyph false
    let enough? := larger.find? (·.length ≥ least)
    let parts := if enough?.isSome then #[] else font.parts glyph false
    if !parts.isEmpty then
      let built ← buildGlyph f parts (Int32.ofInt least) false a
      flushNodeList p
      setListPtr x built
      takeSize x built
      return 0
    if let some { glyph, .. } := enough?.or larger.back? then setGlyph p glyph.toInt32
  takeSize x p
  return Int32.ofInt (font.mathItalicCorrection (← glyphNumber p).toUInt32)

/-! ## Accents (§738) -/

/-- Makes the glyph `p` the widest one of its kind that isn't wider than `w`. If all of these are narrower and the font has pieces
for one, a box with those takes its place. The accent is in field `a`. -/
private def widen (p : Pointer) (w : Scaled) (a : Pointer) : Proc Pointer := proc do
  let f ← wordFont p
  let some { font, .. } ← openedFont? f | return p
  let glyph := (← glyphNumber p).toUInt32
  let wider := font.largerGlyphs glyph true
  let fitting := wider.takeWhile (·.length ≤ w.toInt)
  if let some { glyph, .. } := fitting.back? then setGlyph p glyph.toInt32
  if fitting.size < wider.size || fitting.back?.any (·.length == w.toInt) then return p
  let parts := font.parts glyph true
  if parts.isEmpty then return p
  freeNode p (whatsitSize glyphNode)
  buildGlyph f parts w true a

/-- A box with the character `c` of OpenType font `f` as the accent of noad `q`, for a nucleus of width `w`, and the place in it that
goes over the middle of the nucleus. -/
def accentBox (q : Pointer) (f c : Int32) (w : Scaled) : TexM (Pointer × Scaled) := do
  let a := accentChr q
  let kind ← subtype q
  let p ← newMathCharacter f c a
  let p ← if odd kind then pure p else widen p w a
  let y ← newNullBox
  setListPtr y p
  takeSize y p
  if kind >= bottomAccent then setHeight y (max 0 (← height y)) else setDepth y (max 0 (← depth y))
  if !(← isGlyph p) then return (y, half (← width y))
  let place := (← openedFont? f).elim 0 (·.font.accentPosition (← glyphNumber p).toUInt32)
  return (y, Int32.ofInt place)

/-! ## Scripts (§756) -/

/-- Moves the script of noad `q` whose first glyph is `script?` closer to the glyph that the nucleus has become, or away from it, as
their fonts say. Returns how far. The script is raised by `shift` if `isSuperscript`, and else lowered by that. -/
def kernScript (q : Pointer) (script? : Option (Int32 × Int32)) (isSuperscript : Bool) (shift : Scaled) :
    Proc Scaled := proc do
  let some (scriptFont, script) := script? | return 0
  let p ← newHlist q
  if !(← isMathFont (← curF.get)) || !(← isGlyph p) then return 0
  let some { font, .. } ← openedFont? (← wordFont p) | return 0
  let some { font := scriptFont, .. } ← openedFont? scriptFont | return 0
  let kern := font.scriptKern (← glyphNumber p).toUInt32 scriptFont script.toUInt32 isSuperscript shift.toInt
  if kern != 0 then setLink (← lastInList p) (← newKern (Int32.ofInt kern))
  return Int32.ofInt kern

end Tex.Engine
