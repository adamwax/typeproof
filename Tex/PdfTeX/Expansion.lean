import Tex.Engine.FontLoading
import Tex.PdfTeX.FontCodes

/-!
# Wider and narrower characters

With `\pdfadjustspacing`, the characters in the lines of a paragraph become a little wider or narrower, so that the spaces
between words have to change less. `\pdffontexpand` says how far that can go for a font. The characters of each width
belong to a font of their own, which is made when it is needed. From 2 on, TeX also allows for this when it chooses the
breaks.
-/

namespace Tex.Engine

/-- Makes a font with the characters of font `f`, but wider by `change` thousandths, and returns its number. -/
private def widenedCopy (f change : Int32) : Proc Int32 := proc do
  let copy ← copyFont f
  let widen (first stop : Int32) : Proc Unit := proc do
    for k in upTo first (stop - 1) do fontInfo.modify k (roundXnOverD · (1000 + change) 1000)
  widen (← widthBase.get copy) (← heightBase.get copy)
  widen (← italicBase.get copy) (← ligKernBase.get copy)
  widen ((← kernBase.get copy) + kernBaseOffset) (← extenBase.get copy)
  let name := decode (← stringBytes (← fontName.get f))
  fontName.set copy (← stringNumber s!"{name}{if change > 0 then "+" else ""}{change}")
  fontCheck.set copy 0
  expansion.set copy change
  return copy

/-- The font with characters that are wider by `change` thousandths that pdfTeX takes for one made from font `f`, because it
has the right name and size, or `nullFont`. Those that were made from a copy of a font don't count. -/
private def findByName (f change : Int32) : Proc Int32 := proc do
  let size ← fontSize.get f
  for g in upTo (nullFont + 1) (← fontPtr.get) do
    if (← expansion.get g) == change && (← fontSize.get g) == size then
      if ← strEqStr (← fontName.get (← originalFont.get g)) (← fontName.get f) then
        if (← stringBytes (← fontArea.get g)) != copyArea.toUTF8 then return g
  return nullFont

/-- Font `f` with characters that are wider by `change` thousandths. Fonts of the same name and size share it, which is what
happens to a font and its copies. Then it belongs to the one that asked for it last, and has the codes of that font. -/
partial def expandedFont (f change : Int32) : Proc Int32 := proc do
  if change == 0 then return f
  let key := 2048 * f + change
  let place := 2 * (lower (61 * f + change) % 512)
  if (← knownFonts.get place) == key then return ← knownFonts.get (place + 1)
  let g ← findOrMake
  knownFonts.set place key
  knownFonts.set (place + 1) g
  return g
where
  findOrMake : Proc Int32 := proc do
    let known ← find (← nextExpanded.get f)
    if known != nullFont then return known
    let shared ← findByName f change
    let g ← if shared != nullFont then pure shared else widenedCopy f change
    originalFont.set g f
    nextExpanded.set g (← nextExpanded.get f)
    nextExpanded.set f g
    for place in upTo 0 1023 do knownFonts.set place 0
    return g
  find (g : Int32) : Proc Int32 := proc do
    if g == nullFont || (← expansion.get g) == change then return g
    find (← nextExpanded.get g)

/-- The font that the characters of font `f` are from, or `nullFont` if `f` is not letterspaced. -/
def unspacedFont (f : Int32) : Proc Int32 := proc do
  let unspaced ← spacedFont.get f
  let change ← expansion.get f
  if unspaced == nullFont || (← expansion.get unspaced) == change then return unspaced
  let unspaced ← expandedFont unspaced change
  spacedFont.set f unspaced
  return unspaced

/-- Lets the characters of font `f` become wider by up to `stretch` thousandths and narrower by up to `shrink`, in steps of
`step`. For a letterspaced font, this also goes for the font that its characters are from, unless that has limits. -/
partial def allowExpansion (f stretch shrink step : Int32) : Proc Unit := proc do
  expandStep.set f step
  if stretch > 0 then widestFont.set f (← expandedFont f stretch)
  if shrink > 0 then narrowestFont.set f (← expandedFont f (-shrink))
  let unspaced ← spacedFont.get f
  if unspaced != nullFont && (← expandStep.get unspaced) == 0 then allowExpansion unspaced stretch shrink step

/-! ## How much can change

In what follows, `limit` is `widestFont` or `narrowestFont`.
-/

/-- The font that the character `c` gets if characters change by `part` thousandths of what `limit` allows. -/
private def changedFont (limit : FontField) (part : Int32) (c : Pointer) : Proc Int32 := proc do
  let f ← font c
  let most ← expansion.get (← limit.get f)
  if most == 0 then return f
  let wanted := abs (roundXnOverD (part * most) (← fontCode efCode f (← character c)) 1000000)
  let step ← expandStep.get f
  let rest := wanted % step
  let change := if 2 * rest >= step then wanted - rest + step else wanted - rest
  expandedFont f (if most < 0 then -change else change)

/-- How much width node `p`, which comes after node `before`, gains if its characters go to `limit`. The kerns of a font
count as well, although they keep their width. -/
def possibleGain (limit : FontField) (before p : Pointer) : Proc Scaled := proc do
  let c ← characterOf p
  if c != null then
    let f ← font c
    let g ← limit.get f
    if g == nullFont then return 0
    let i ← charInfo f (← character c)
    return ← gainOf c ((← charWidth g i) - (← charWidth f i))
  if (← type p) != kernNode then return 0
  if (← subtype p) != normal || before == null then return 0
  let left ← characterOf before
  let next ← link p
  if left == null || next == null then return 0
  let right ← characterOf next
  if right == null then return 0
  let f ← font left
  let g ← limit.get f
  if g == nullFont || (← font right) != f then return 0
  gainOf left ((← kernBetween g (← character left) (← character right)) - (← width p))
where
  /-- The part of a gain that `\efcode` leaves to the character `c`. -/
  gainOf (c : Pointer) (gain : Scaled) : Proc Scaled := proc do
    return roundXnOverD gain (← fontCode efCode (← font c) (← character c)) 1000

/-! ## Lines -/

/-- Changes the character `c` by `part` thousandths of what `limit` allows, and returns how much wider it becomes. -/
private def changeCharacter (limit : FontField) (part : Int32) (c : Pointer) : Proc Scaled := proc do
  let f ← font c
  let g ← changedFont limit part c
  setFont c g
  let i ← charInfo f (← character c)
  return (← charWidth g i) - (← charWidth f i)

/-- The width that the kern `p` beside a character in the margin has if that character is in font `f`. -/
private def marginKernWidth (p : Pointer) (f : Int32) : Proc Scaled := proc do
  return -(← codeWidth (if (← subtype p) == leftSide then lpCode else rpCode) f (← character (marginChar p)))

/-- Lets the kern `p` beside a character in the margin follow such a change, and returns how much wider it becomes. -/
private def changeMarginKern (limit : FontField) (part : Int32) (p : Pointer) : Proc Scaled := proc do
  let g ← changedFont limit part (marginChar p)
  setFont (marginChar p) g
  let before ← width p
  setWidth p (← marginKernWidth p g)
  return (← width p) - before

/-- Gives the characters in the list `p`, from which a ligature was made, the font `f`. -/
private partial def setFonts (f : Int32) (p : Pointer) : Proc Unit := proc do
  if p != null then
    setFont p f
    setFonts f (← link p)

/-- Changes all characters in the list `p` like that, and returns how much this and `gain` are together. Characters in a
discretionary change as well, but don't count. -/
private partial def changeCharacters (limit : FontField) (part : Int32) (p : Pointer) (gain : Scaled := 0) :
    Proc Scaled := proc do
  if p == null then return gain
  let next ← link p
  let c ← characterOf p
  if c != null then
    let gain := gain + (← changeCharacter limit part c)
    if c != p then setFonts (← font c) (← ligPtr p)
    return ← changeCharacters limit part next gain
  let t ← type p
  if t == marginKernNode then return ← changeCharacters limit part next (gain + (← changeMarginKern limit part p))
  if t == discNode then
    discard (changeCharacters limit part (← preBreak p))
    discard (changeCharacters limit part (← postBreak p))
  changeCharacters limit part next gain

/-- How much the list that goes on with node `p` after node `before` can gain and lose, with `gain` and `loss` before that.
When a kern beside a character in the margin becomes wider, pdfTeX adds that to both. -/
private partial def possibleChanges (before p : Pointer) (gain loss : Scaled) : TexM (Scaled × Scaled) := do
  if p == null then return (gain, loss)
  let next ← link p
  let isMarginKern ← if ← isCharNode p then pure false else pure ((← type p) == marginKernNode)
  if isMarginKern then
    let w ← width p
    let widest ← marginKernWidth p (← changedFont widestFont 1000 (marginChar p))
    let narrowest ← marginKernWidth p (← changedFont narrowestFont 1000 (marginChar p))
    possibleChanges p next (gain + (widest - w)) (loss - (narrowest - w))
  else possibleChanges p next (gain + (← possibleGain widestFont before p)) (loss + (← possibleGain narrowestFont before p))

/-- How much of the width `wanted` the line with the list `p` can gain if its characters become wider or narrower. A line
with infinitely stretchable glue in it does not need them to be wider. -/
def possibleExpansion (p : Pointer) (wanted : Scaled) : Proc Scaled := proc do
  let (gain, loss) ← possibleChanges null p 0 0
  if wanted < 0 then return min 0 loss
  for order in upTo fil filll do
    if (← totalStretch.get order) != 0 then return 0
  return if wanted == 0 then 0 else max 0 gain

/-- Makes the characters in the list `p` of a line wider or narrower, as far as the line needs that to gain the width
`wanted`, and returns how much it gains. At most, that is `possible`. If the characters would have to change by less than
half a thousandth of what they can, pdfTeX takes the line as it is. -/
def expandLine (p : Pointer) (wanted possible : Scaled) : Proc Scaled := proc do
  let part := if abs wanted >= abs possible then 1000 else roundXnOverD (abs wanted) 1000 (abs possible)
  if part == 0 then return wanted
  changeCharacters (if wanted > 0 then widestFont else narrowestFont) part p

/-! ## Allowing for that when the breaks are chosen -/

/-- Makes sure that the characters of font `f` change in the same steps and up to the same limits as others in the
paragraph. -/
private def checkLimits (f : Int32) : Proc Unit := proc do
  let step ← expandStep.get f
  if step == 0 then return
  check paragraphStep "step" step
  check paragraphStretch "limit" (← expansion.get (← widestFont.get f))
  check paragraphShrink "limit" (-(← expansion.get (← narrowestFont.get f)))
where
  check (known : Global) (what : String) (value : Int32) : Proc Unit := proc do
    if value == 0 then return
    let usual ← known.get
    if usual == 0 then known.set value
    else if value != usual then
      pdfError "font expansion" s!"using fonts with different {what} of expansion in one paragraph is not allowed"

/-- Adds how much node `p`, which comes after node `before`, can gain and lose to `sizes`, a table like `activeWidth`, or
takes it out if `sign` is -1. -/
def countExpansion (sizes : Table) (before p : Pointer) (sign : Int32 := 1) : Proc Unit := proc do
  let c ← characterOf p
  if c != null then checkLimits (← font c)
  let gain ← possibleGain widestFont before p
  let loss ← possibleGain narrowestFont before p
  sizes.modify 7 (· + sign * gain)
  sizes.modify 8 (· + sign * loss)

/-- How much a line gains if the character `c` at one of its ends goes to `limit`, because its new font can have another
`\lpcode`. That is what counts for pdfTeX even if `c` is the last character. If `c` is a ligature, pdfTeX supposes that it
did not go into the margin before. -/
private def gainInMargin (limit : FontField) (c : Pointer) : Proc Scaled := proc do
  if c == null then return 0
  let f ← font c
  let g ← changedFont limit 1000 c
  if g == f then return 0
  let before ← if ← isCharNode c then codeWidth lpCode f (← character c) else pure 0
  return before - (← codeWidth lpCode g (← character c))

/-- What is still missing in a line that is `shortfall` too short, or too long, after its characters have changed; those
that can go into the margins are `first` and `last`, which can be null. As long as the change can make up for all of it,
pdfTeX supposes that half a step is missing. -/
def shortfallAfterExpansion (shortfall : Scaled) (first last : Pointer) : Proc Scaled := proc do
  let gain := (← curActiveWidth.get 7) + (← gainInMargin widestFont first)
  let loss := (← curActiveWidth.get 8) + (← gainInMargin narrowestFont first)
  let gain := gain + (← gainInMargin widestFont last)
  let loss := loss + (← gainInMargin narrowestFont last)
  let isShort := shortfall > 0
  let possible := if isShort then max 0 gain else min 0 loss
  if shortfall == 0 || possible == 0 then return shortfall
  if abs possible <= abs shortfall then return shortfall - possible
  let most ← if isShort then paragraphStretch.get else paragraphShrink.get
  return possible / (most / (← paragraphStep.get)) / 2

end Tex.Engine
