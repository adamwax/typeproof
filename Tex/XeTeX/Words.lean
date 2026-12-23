import Font.OpenType.Math
import Tex.XeTeX.Codes

/-!
# Words in OpenType fonts

XeTeX sets a run of characters in an OpenType font as a whole. In TeX's lists such a word is a whatsit, which takes up room
like a box. Its text and its glyphs are in `XeTex.State`.
-/

namespace Tex.Engine

open Font.OpenType (GlyphId MathConstant OpenedFont Word)

/-- What XeTeX's primitives have done so far. -/
def xeTeXState : TexM XeTex.State := do (← env).xeTeX.get

def changeXeTeXState (change : XeTex.State → XeTex.State) : TexM Unit := do (← env).xeTeX.modify change

/-- Font `f` if it is an OpenType font. -/
def openedFont? (f : Int32) : TexM (Option OpenedFont) := return (← xeTeXState).fonts[f.toNatClampNeg]?.join

/-- The glyph that OpenType font `f` has for a character, or 0 if it has none. -/
def glyphOf (f c : Int32) : TexM GlyphId := return ((← openedFont? f).map (·.font.glyph c.toUInt32)).getD 0

/-- What `f`, an OpenType font for mathematics, says of all formulas. -/
def mathConstant (f : Int32) (constant : MathConstant) : TexM Int32 :=
  return (← openedFont? f).elim 0 (Int32.ofInt <| ·.font.mathConstant constant)

/-- Whether node `p`, which can be null, is a word. -/
@[inline] def isWord (p : Pointer) : TexM Bool := do
  if p == null then return false
  if ← isCharNode p then return false
  return (← type p) == whatsitNode && (← subtype p) == wordNode

/-- Whether node `p`, which can be null, is a glyph. -/
@[inline] def isGlyph (p : Pointer) : TexM Bool := do
  if p == null then return false
  if ← isCharNode p then return false
  return (← type p) == whatsitNode && (← subtype p) == glyphNode

/-- Whether node `p`, which is not a character node, has glyphs of an OpenType font. -/
@[inline] def hasGlyphs (p : Pointer) : TexM Bool := do
  if (← type p) != whatsitNode then return false
  let kind ← subtype p
  return kind == wordNode || kind == glyphNode

/-- The word that node `p` is. -/
def wordAt (p : Pointer) : TexM Word := return (← xeTeXState).words[(← wordNumber p).toNatClampNeg]!

/-- Makes node `p` a word in font `f`. -/
def setWord (p : Pointer) (f : Int32) (word : Word) : TexM Unit := do
  let number ← (← env).xeTeX.modifyGet fun state =>
    let { words, freeWords, .. } := state
    match freeWords.back? with
    | some number => (number, { state with words := words.set! number word, freeWords := freeWords.pop })
    | none => (words.size, { state with words := words.push word })
  setWordNumber p (Int32.ofNat number)
  let numberOf (glyph? : Option Font.OpenType.PlacedGlyph) : Int32 := (glyph?.elim 0 (·.id)).toInt32
  setKind (firstGlyph p) f (numberOf word.glyphs[0]?)
  setKind (lastGlyph p) f (numberOf word.glyphs.back?)
  setWidth p (Int32.ofInt word.width)
  setHeight p (Int32.ofInt word.height)
  setDepth p (Int32.ofInt word.depth)

/-- Forgets the word of node `p`, which is about to be freed. -/
def releaseWord (p : Pointer) : TexM Unit := do
  let number := (← wordNumber p).toNatClampNeg
  changeXeTeXState fun state => { state with
    words := state.words.set! number default, freeWords := state.freeWords.push number }

end Tex.Engine
