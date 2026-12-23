import Tex.Engine.ShipOut

/-!
# What breaking a list needs (§148, §817–§826)

Breaking a paragraph uses three kinds of node that nothing else sees. An active node stands for a breakpoint from
which a line may still start; a passive node remembers how that breakpoint was reached; and a delta node between two
active nodes holds the differences in width, stretch and shrink between the lines that start at them.
-/

namespace Tex.Engine

/-- §148. Whether glue after node `p` is a legal breakpoint, and also whether `p` survives a break before it. -/
@[inline] def precedesBreak (p : Pointer) : TexM Bool := return (← type p) < mathNode
@[inline] def nonDiscardable (p : Pointer) : TexM Bool := return (← type p) < mathNode

/-- §879. Whether node `p` stays at the beginning of a line. -/
def staysAfterBreak (p : Pointer) : Proc Bool := proc do
  if ← isCharNode p then return true
  if ← nonDiscardable p then return true
  if (← type p) != kernNode then return false
  let kind ← subtype p
  return kind != explicit && kind != spaceAdjustment

/-- The last node of the list that starts at `p`. -/
partial def lastNode (p : Pointer) : Proc Pointer := proc do
  let next ← link p
  if next == null then return p
  lastNode next

/-- §817. Fitness classes, from lines that stretch most to lines that shrink. -/
codes 0 veryLooseFit looseFit decentFit tightFit

/-- §819. Types of active nodes: the break is not, or is, at a discretionary. -/
codes 0 unhyphenated hyphenated
/-- §822 -/
abbrev deltaNode : Int32 := 2

/-- §819 -/
field fitness := b1 0
field breakNode := right 1
field lineNumber := left 1
field totalDemerits := right 2
/-- §819. For `\lastlinefit`: how much the line that ends at the breakpoint is too short, and how much it can stretch, or
shrink if it is too long. Both are 0 for a last line that is not adjusted, and otherwise the second is the adjustment. -/
field activeShort := right 3
field activeGlue := right 4

/-- §821 -/
field curBreak := right 1
field prevBreak := left 1
field serial := left 0

/-- §866. The width of the character in a character node, or in the word of a ligature node that looks like one. -/
@[inline] def characterWidth (p : Pointer) : TexM Scaled := do
  let f ← font p
  charWidth f (← charInfo f (← character p))

/-- §823. Does something for the width, the four orders of stretch and the shrink. -/
@[always_inline, inline] def doAllSix (f : Int32 → TexM Unit) : TexM Unit := do
  f 1
  f 2
  f 3
  f 4
  f 5
  f 6

/-- §826. Reports infinitely shrinkable glue once per paragraph, and returns a finite copy of the specification `p`. -/
def finiteShrink (p : Pointer) : Proc Pointer := proc do
  if ← noShrinkErrorYet.get then
    noShrinkErrorYet.set false
    if (← tracingParagraphs.get) > 0 then endDiagnostic true
    printErr "Infinite glue shrinkage found in a paragraph"
    help #["The paragraph just ended includes some glue that has",
      "infinite shrinkability, e.g., `\\hskip 0pt minus 1fil'.",
      "Such glue doesn't belong there---it allows a paragraph",
      "of any length to fit on one line. But it's safe to proceed,",
      "since the offensive shrinkability has been made finite."]
    error
    if (← tracingParagraphs.get) > 0 then beginDiagnostic
  let q ← newSpec p
  setShrinkOrder q normal
  deleteGlueRef p
  return q

/-- §825. Whether the glue specification `p` can shrink without limit. -/
@[inline] def shrinksInfinitely (p : Pointer) : TexM Bool := do
  return (← shrinkOrder p) != normal && (← shrink p) != 0

end Tex.Engine
