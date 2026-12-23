import Font.OpenType.LineEnds
import Tex.Engine.Extensions

/-!
# Runs of characters in XeTeX

`\XeTeXinterchartoks` can put something between two characters of different classes. This and the words of OpenType fonts are
what XeTeX adds to TeX's inner loop.
-/

namespace Tex.Engine

/-! ## Tokens between characters -/

/-- Puts the current character back if `\XeTeXinterchartoks` has tokens for its class and that of the character before it, and
reads them first. Returns whether there are any. -/
def readBeforeCharacter : Proc Bool := proc do
  let c ← curChr.get
  let class_ ← charClass c
  spaceClass.set class_
  if class_ == charClassIgnored then return false
  let last ← prevClass.get
  prevClass.set class_
  if last == charClassBoundary && (← state.get) == tokenList && (← index.get) == backedUpChar then return false
  let tokens ← interCharToks (last * charClassIgnored + class_)
  if tokens == null then return false
  prevClass.set charClassBoundary
  curTok.set (charLimit * (if (← curCmd.get) == letterCmd then letterCmd else otherCharCmd) + c)
  backInput
  index.set backedUpChar
  beginTokenList tokens interCharText
  return true

/-- Puts the current token back, which is not a character, if `\XeTeXinterchartoks` has tokens for the end of a run of characters
with the class of the last one, and reads them first. Returns whether there are any. -/
def readAfterCharacter : Proc Bool := proc do
  let class_ ← spaceClass.get
  if class_ == charClassIgnored || (← prevClass.get) == charClassBoundary then return false
  prevClass.set charClassBoundary
  let tokens ← interCharToks (class_ * charClassIgnored + charClassBoundary)
  if tokens == null then return false
  packToken
  backInput
  beginTokenList tokens interCharText
  return true

/-! ## Words in OpenType fonts -/

/-- Characters that follow each other. -/
private structure Run where
  text : Array UInt32 := #[]
  /-- Where each of them was read, if the job wants to know. -/
  places : Array SourcePlace := #[]
  /-- Whether the last one that was read is a hyphen. -/
  endsInHyphen : Bool := false

/-- What tells whether a line can end after a character of font `f`. -/
private def hyphenTest (f : Int32) : TexM (UInt32 → Bool) := do
  let hyphen := (← hyphenChar.get f).toUInt32
  if (← xeTeXDashBreak.get) > 0 then return fun char => char == hyphen || char == 0x2014 || char == 0x2013
  return (· == hyphen)

/-- Reads characters from the current one on, as long as they follow each other. Returns also whether a token has been read that
still has to be carried out. -/
private partial def readRun (isHyphen : UInt32 → Bool) (run : Run) : TexM (Run × Bool) := do
  let c ← curChr.get
  adjustSpaceFactor c
  if ← checksClasses.get then if ← readBeforeCharacter then return (run, false)
  let { text, places, .. } := run
  let places ← if ← marksSources.get then do pure (places.push (← placeOnPage)) else pure places
  let run := { text := text.push c.toUInt32, places, endsInHyphen := isHyphen c.toUInt32 }
  getNext
  if isCharacter (← curCmd.get) then return ← readRun isHyphen run
  xToken
  if isCharacter (← curCmd.get) then return ← readRun isHyphen run
  if (← curCmd.get) == charNumCmd then
    scanUsvNum
    curChr.set (← curVal.get)
    return ← readRun isHyphen run
  if ← checksClasses.get then if ← readAfterCharacter then return (run, false)
  return (run, true)

/-- The node before the last one of the current list, from `p` on. If a discretionary replaces the last one, it is that. -/
private partial def beforeTail (p : Pointer) : Proc Pointer := proc do
  let last ← tail.get
  let mut p := p
  if p == last || (← link p) == last then return p
  if !(← isCharNode p) then
    if (← type p) == discNode then
      for _ in upTo 1 (← replaceCount p) do p := ← link p
  if p == last then return p
  beforeTail (← link p)

/-- Takes the last node off the current list if it is a word in font `f` that the next characters go on with, and returns that. -/
private def takeWord (f : Int32) : TexM Run := do
  let p ← tail.get
  if !(← isWord p) then return {}
  if (← wordFont p) != f then return {}
  let q ← beforeTail (← head.get)
  if q == p || (← isCharNode q) then return {}
  if (← type q) == discNode then return {}
  let { text, .. } ← wordAt p
  let place ← places.get (p + 1)
  setLink q null
  tail.set q
  flushNodeList p
  let places := if place == 0 then .replicate text.size 0 else
    (text.foldl (init := (#[], place)) fun (places, place) char => (places.push place, placeAfter place #[char])).1
  return { text, places }

/-- Appends a part of a run to the current list, as a word in font `f`. A page has only the place of the word. That is not enough to tell the author
which command brings a character that the font does not have, so this notes where that was read. -/
private def appendWord (f : Int32) (run : Run) (start stop : Nat) : TexM Unit := do
  let { text, places, .. } := run
  let word := places.getD start 0
  let p ← newWord f (text.extract start stop) word
  tailAppend p
  if word == 0 || !(← wordAt p).glyphs.any (·.id == 0) then return
  let mut next := word
  for i in [start:stop] do
    let place := places.getD i 0
    if place != 0 && place != next then
      (← env).letterPlaces.modify (·.insert (text[i]!, word, (next - word).toNatClampNeg) place)
    next := placeAfter next #[text[i]!]

/-- Appends a run to the current list as words in font `f`. If `\XeTeXlinebreaklocale` names a language, there is one for each
part of the text that has to stay on a line. -/
private def appendText (f : Int32) (run : Run) : TexM Unit := do
  let locale ← xeTeXLinebreakLocale.get
  let ends ← if locale == 0 then pure [] else do
    pure ((Font.OpenType.LineRules.ofLocale (decode (← stringBytes locale))).lineEnds run.text)
  let start ← ends.foldlM (init := 0) fun start stop => do
    appendWord f run start stop
    let usesSkip := (← xeTeXLinebreakSkip.get) != zeroGlue
    let penalty ← xeTeXLinebreakPenalty.get
    if penalty != 0 || !usesSkip then tailAppend (← newPenalty penalty)
    if usesSkip then tailAppend (← newParamGlue xeTeXLinebreakSkip)
    return stop
  appendWord f run start run.text.size

/-- Appends the words of a run from a position on, and lets a line end after each hyphen. -/
private partial def appendPieces (f : Int32) (isHyphen : UInt32 → Bool) (run : Run) (start : Nat) : TexM Unit := do
  let { text, places, endsInHyphen } := run
  let stop := pieceEnd text start
  let before ← if start == 0 then takeWord f else pure {}
  appendText f { text := before.text ++ text.extract start stop, places := before.places ++ places.extract start stop }
  if stop < text.size || endsInHyphen then tailAppend (← newDisc)
  if stop < text.size then appendPieces f isHyphen run stop
where
  pieceEnd (text : Array UInt32) (i : Nat) : Nat :=
    if h : i < text.size then if isHyphen text[i] then i + 1 else pieceEnd text (i + 1) else i

/-- The last word of the current list before its last node, or null. -/
private partial def lastWordFrom (p found : Pointer) : Proc Pointer := proc do
  if p == (← tail.get) then return found
  lastWordFrom (← link p) (if ← isWord p then p else found)

/-- Goes past nodes that make no difference to the space between two words. -/
partial def skipInvisible (p : Pointer) : Proc Pointer := proc do
  if p == null then return p
  if ← isCharNode p then return p
  let t ← type p
  if t == penaltyNode || t == insNode || t == markNode || t == adjustNode || t == whatsitNode && (← subtype p) < languageNode then
    skipInvisible (← link p)
  else return p

/-- For `\XeTeXinterwordspaceshaping`: if there's a space of font `f` between the last word and the one before, it gets as wide as
when both are one text. A kern after it makes up for the difference. -/
private def shapeSpace (f : Int32) : Proc Unit := proc do
  let last ← tail.get
  let first ← lastWordFrom (← head.get) null
  if first == null then return
  if (← wordFont first) != f then return
  let space ← skipInvisible (← link first)
  if ← isCharNode space then return
  if (← type space) != glueNode || (← fontGlue.get f) == null then return
  if (← skipInvisible (← link space)) != last then return
  let both ← newWord f ((← wordAt first).text.push 0x20 ++ (← wordAt last).text) 0
  let change := (← width both) - (← width first) - (← width last) - (← width (← fontGlue.get f))
  flushNodeList both
  if change != 0 then
    let kern ← newKern change
    setSubtype kern spaceAdjustment
    setLink kern (← link space)
    setLink space kern

/-- Appends the current character and those that follow it to the current list, in OpenType font `f`. Returns whether a token has
been read that still has to be carried out. -/
def appendWords (f : Int32) : Proc Bool := proc do
  if (← mode.get) > 0 then
    if (← language.get) != (← clang.get) then fixLanguage
  let isHyphen ← hyphenTest f
  let (run, hasToken) ← readRun isHyphen {}
  let some opened ← openedFont? f | return hasToken
  let run := match opened.mapping? with
    | none => run
    | some mapping =>
      let { text, origins } := mapping.apply run.text
      { run with text, places := if run.places.isEmpty then #[] else origins.map (run.places.getD · 0) }
  if run.text.isEmpty then return hasToken
  warnMissing f opened run.text
  if (← mode.get) == hmode then appendPieces f isHyphen run 0
  else
    let before ← takeWord f
    let text := before.text ++ run.text
    appendWord f { text, places := before.places ++ run.places } 0 text.size
  if (← xeTeXInterwordSpaceShaping.get) > 0 then shapeSpace f
  return hasToken

end Tex.Engine
