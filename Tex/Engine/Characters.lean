import Tex.Engine.FontMetrics
import Tex.XeTeX.Words

/-!
# Nodes for characters (§582)

TeX has a node for each character. XeTeX has one for each word in an OpenType font, so a single character there is a word, too.
-/

namespace Tex.Engine

open Font.OpenType (OpenedFont Word)

/-- Whether a command stands for a character. -/
@[inline] def isCharacter (cmd : Int32) : Bool := cmd == letterCmd || cmd == otherCharCmd || cmd == charGivenCmd

/-- What OpenType font `f` makes of a text. -/
private def shape (f : Int32) (text : Array UInt32) : TexM Word := do
  let usesBoxes : Bool := (← xeTeXUseGlyphMetrics.get) > 0
  if let some word := (← xeTeXState).shaped[(f, usesBoxes, text)]? then return word
  let some { font, .. } ← openedFont? f | return { text, glyphs := #[], width := 0, height := 0, depth := 0 }
  let word := font.word text usesBoxes
  changeXeTeXState fun state => { state with shaped := state.shaped.insert (f, usesBoxes, text) word }
  return word

/-- A node for a word in OpenType font `f`, which starts at a place in the source. -/
def newWord (f : Int32) (text : Array UInt32) (place : SourcePlace) : Proc Pointer := proc do
  let p ← getNode (whatsitSize wordNode)
  setKind p whatsitNode wordNode
  if ← marksSources.get then places.set (p + 1) place
  setWord p f (← shape f text)
  return p

/-- Makes the node `p` a glyph of its font, by the number that the glyph has there. It is as high and as deep as its outline if
`usesBox`, and else like all words of the font. -/
def setGlyph (p : Pointer) (glyph : Int32) (usesBox : Bool := true) : TexM Unit := do
  setGlyphNumber p glyph
  let some { font, .. } ← openedFont? (← wordFont p) | return
  let box := font.box glyph.toUInt32
  setWidth p (Int32.ofInt (font.length (font.face.advance glyph.toUInt32).toInt))
  setHeight p (Int32.ofInt (if usesBox then box.height else font.height))
  setDepth p (Int32.ofInt (if usesBox then box.depth else font.depth))

/-- A node for a glyph of OpenType font `f`. It stands for the character `c`, or for none if that is 0. -/
def newGlyph (f glyph c : Int32) (usesBox : Bool := true) : Proc Pointer := proc do
  let p ← getNode (whatsitSize glyphNode)
  setKind p whatsitNode glyphNode
  setWordFont p f
  setGlyphChar p c
  setGlyph p glyph usesBox
  return p

/-- The place of what follows a text that starts at `place`. -/
def placeAfter (place : SourcePlace) (text : Array UInt32) : SourcePlace :=
  if place == 0 then 0 else text.foldl (init := place) fun place char => place + Int32.ofNat (utf8Bytes ⟨char⟩).length

/-- Makes a part of the word at `p` a word of its own. -/
def partOfWord (p : Pointer) (start stop : Nat) : Proc Pointer := proc do
  let { text, .. } ← wordAt p
  newWord (← wordFont p) (text.extract start stop) (placeAfter (← places.get (p + 1)) (text.extract 0 start))

/-- Splits the word at `p` in two after its first `n` characters, and returns the second. -/
def splitWord (p : Pointer) (n : Nat) : Proc Pointer := proc do
  let { text, .. } ← wordAt p
  let q ← partOfWord p n text.size
  setLink q (← link p)
  setLink p q
  let f ← wordFont p
  releaseWord p
  setWord p f (← shape f (text.extract 0 n))
  return q

/-- Reports the characters of a text that OpenType font `f` does not have. -/
def warnMissing (f : Int32) (opened : OpenedFont) (text : Array UInt32) : Proc Unit := proc do
  if (← tracingLostChars.get) > 0 then
    for char in text do
      if opened.font.glyph char == 0 then charWarning f ⟨char⟩

/-- What OpenType font `f` gets for a character. The mapping of the font can make several of it. -/
private def mapped (f c : Int32) : TexM (Array UInt32) := do
  let text := #[c.toUInt32]
  let some opened ← openedFont? f | return text
  let text := opened.mapping?.elim text fun mapping => (mapping.apply text).text
  warnMissing f opened text
  return text

/-- The glyph that OpenType font `f` has for a character by itself. That can depend on the options of the font. -/
def glyphByItself (f c : Int32) : Proc Int32 := proc do
  let { glyphs, .. } ← shape f (← mapped f c)
  return (glyphs[0]?.elim (0 : UInt32) (·.id)).toInt32

/-- §582. A node for a character, or null if the font does not have it. TeX adds a hyphen that nobody has written. -/
def newCharacter (f c : Int32) (isWritten : Bool := true) : Proc Pointer := proc do
  if ← isOpenType f then return ← newWord f (← mapped f c) (← placeOnPage)
  if (← fontBc.get f) <= c && (← fontEc.get f) >= c then
    if charExists (← charInfo f c) then
      let p ← getAvail
      setKind p f c
      notePlace p
      return p
  charWarning f c (← if isWritten then currentPlace else pure 0)
  return null

end Tex.Engine
