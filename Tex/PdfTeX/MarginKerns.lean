import Tex.Engine.BreakNodes
import Tex.PdfTeX.FontCodes
import Tex.XeTeX.Words

/-!
# Characters in the margin

With `\pdfprotrudechars` the first and the last character of a line can go into the margin a little, as far as their
`\lpcode` and `\rpcode` say. A kern of its own type beside such a character makes up for that. In the word of an OpenType font,
it's the first and the last glyph.
-/

namespace Tex.Engine

/-- Whether node `p`, which is not a character, is an hbox with something in it. -/
@[inline] private def isFullBox (p : Pointer) : TexM Bool := return (← type p) == hlistNode && (← listPtr p) != null

/-- The first character in the list `p`, or null if something else comes before it. After the end of the list, the search
goes on with the lists in `rest`. -/
partial def firstCharacter (p : Pointer) (rest : List Pointer := []) : Proc Pointer := proc do
  if p == null then
    match rest with
    | [] => return null
    | next :: rest => return ← firstCharacter next rest
  let c ← characterOf p
  if c != null then return c
  if ← isFullBox p then return ← firstCharacter (← listPtr p) ((← link p) :: rest)
  if ← isInvisible p then return ← firstCharacter (← link p) rest
  return if ← hasGlyphs p then firstGlyph p else null

/-- The last glyph of node `p`, which is not a character node, or null if it has none. -/
private def lastGlyphAt (p : Pointer) : TexM Pointer := do
  if !(← hasGlyphs p) then return null
  return if (← subtype p) == wordNode then lastGlyph p else firstGlyph p

/-- The last character up to the end of node `p`, or null if something else comes after it. `found` is what this is for
the nodes before `p`. -/
partial def lastCharacterAt (p found : Pointer) : Proc Pointer := proc do
  let c ← characterOf p
  if c != null then return c
  if ← isFullBox p then return ← ofList (← listPtr p) found
  if ← isInvisible p then return found else lastGlyphAt p
where
  ofList (p found : Pointer) : Proc Pointer := proc do
    if p == null then return found
    ofList (← link p) (← lastCharacterAt p found)

/-- How far the character at `p` goes into the margin according to `code`, which is `lpCode` or `rpCode`. There may be no
character. -/
def protrusion (code : Int32) (p : Pointer) : Proc Scaled := proc do
  if p == null then return 0 else codeWidth code (← font p) (← character p)

/-- A kern that puts the character `c` into the margin by `w`. -/
private def newMarginKern (w : Scaled) (side : Int32) (c : Pointer) : Proc Pointer := proc do
  let p ← getNode marginKernSize
  setKind p marginKernNode side
  setWidth p (-w)
  copyWord (marginChar p) c
  return p

/-- Lets the first character of the line `p` go into the margin, and returns the line. -/
def protrudeLeft (p : Pointer) : Proc Pointer := proc do
  let c ← firstCharacter p
  let w ← protrusion lpCode c
  if w == 0 then return p
  let kern ← newMarginKern w leftSide c
  setLink kern p
  return kern

/-- Puts a kern after node `p` that lets the character `c` go into the margin. -/
private def protrudeAfter (p c : Pointer) : Proc Unit := proc do
  let w ← protrusion rpCode c
  if w != 0 then
    let kern ← newMarginKern w rightSide c
    setLink kern (← link p)
    setLink p kern

/-- Lets the last character between the nodes `p` and `stop` go into the margin. If nothing is left of the last line,
`stop` is missing. -/
partial def protrudeRight (p stop : Pointer) (found : Pointer := null) : Proc Unit := proc do
  let next ← link p
  if next == null then return
  if next == stop then protrudeAfter p found else protrudeRight next stop (← lastCharacterAt next found)

/-- The last character of the text before the break in a discretionary, whose last node is `p`, or null if that is something
else. -/
private def hyphenAt (p : Pointer) : Proc Pointer := proc do
  let c ← characterOf p
  if c != null then return c else lastGlyphAt p

/-- Lets node `p`, the last of the text before the break in a discretionary, go into the margin if it is a character. -/
def protrudeHyphen (p : Pointer) : Proc Unit := proc do protrudeAfter p (← hyphenAt p)

/-! ## Allowing for that when the breaks are chosen -/

/-- Whether there is a discretionary at `p`, which can be null. -/
private def isDiscretionary (p : Pointer) : Proc Bool := proc do
  if p == null then return false
  if ← isCharNode p then return false
  return (← type p) == discNode

/-- The first character of a line after a break at the passive node `start`, or at the beginning of the paragraph if
`start` is null. Of the text that a discretionary puts there only the first node counts. pdfTeX treats a discretionary at
the beginning of the paragraph as if the line before had ended at it. -/
partial def firstOfLine (start : Pointer) : Proc Pointer := proc do
  let mut p ← if start == null then link (← tempHead) else curBreak start
  if ← isDiscretionary p then
    let post ← postBreak p
    if post != null then
      let c ← characterOf post
      return if c == null && (← hasGlyphs post) then firstGlyph post else c
    for _ in upTo 0 (← replaceCount p) do p := ← link p
  firstCharacter (← skipDiscarded p)
where
  skipDiscarded (p : Pointer) : Proc Pointer := proc do
    if p == null then return p
    if ← staysAfterBreak p then return p
    skipDiscarded (← link p)

/-- Goes past node `p` of the paragraph in the search for the last character before `curP`. -/
def noteLastCharacter (p : Pointer) : Proc Unit := proc do
  let found ← lastCharacter.get
  let q ← lastCharacterAt p found
  if q != found then
    lastCharacter.set q
    breaksBefore.set (← passNumber.get)

/-- Gets ready to find out about lines that end at `curP`. -/
def noteLineEnd : Proc Unit := proc do
  let p ← curP.get
  let pre ← if ← isDiscretionary p then preBreak p else pure null
  if pre == null then
    endCharacter.set (← lastCharacter.get)
    endSerial.set (← breaksBefore.get)
  else
    endCharacter.set (← hyphenAt (← lastNode pre))
    endSerial.set maxHalfword

/-- The last character of a line from the passive node `start` to `curP`. -/
def lastOfLine (start : Pointer) : Proc Pointer := proc do
  if start != null then
    if (← serial start) > (← endSerial.get) then return null
  endCharacter.get

end Tex.Engine
