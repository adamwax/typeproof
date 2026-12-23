import Tex.Engine.Memory

/-!
# The numbers e-TeX gives things

Names follow `etex.ch`, which does not number its own sections; a section number is that of the part of `tex.web` that
it changes.
-/

namespace Tex.Engine

/-! ## Nodes -/

/-- §135. The subtype of an hbox: its list has been reversed for right-to-left text, or it comes from a display and
never is. -/
codes 1 reversed dlist
/-- §147. Subtypes of math nodes that are not `before` or `after` a formula. The first two stand for one of those that
was discarded at a line break, the others for `\beginL`, `\endL`, `\beginR` and `\endR`. -/
codes 2 beginMCode endMCode
codes 6 beginLCode endLCode
codes 10 beginRCode endRCode
/-- §147. Subtypes from here on are about the direction of text, and those from `rCode` on about right-to-left text. -/
abbrev lCode : Int32 := 4
abbrev rCode : Int32 := 8
/-- §687. The subtype of a right noad that stands for `\middle`. -/
abbrev middleNoad : Int32 := 1

/-! ## Operands of commands -/

/-- §382. What `\topmarks` and its relatives add to the operand of `\topmark` and its relatives. -/
abbrev marksCode : Int32 := 5
/-- §487. What `\unless` adds to the operand of a conditional. -/
abbrev unlessCode : Int32 := 32
/-- §487 -/
codes 17 ifDefCode ifCsCode ifFontCharCode
/-- §416. Integers that `lastItemCmd` fetches. -/
codes 6
  eTeXVersionCode currentGroupLevelCode currentGroupTypeCode currentIfLevelCode currentIfTypeCode currentIfBranchCode
  glueStretchOrderCode glueShrinkOrderCode
/-- §416. Dimensions that `lastItemCmd` fetches. -/
codes 14
  fontCharWdCode fontCharHtCode fontCharDpCode fontCharIcCode parShapeLengthCode parShapeIndentCode parShapeDimenCode
  glueStretchCode glueShrinkCode
/-- §416. The other values that `lastItemCmd` fetches; an expression of type `t` is `eTeXExpr + t`. -/
codes 23 muToGlueCode glueToMuCode eTeXExpr
/-- §1291 -/
codes 4 showGroups showTokens showIfs

/-! ## Sparse arrays

Registers above 255 and mark classes above 0 are the leaves of trees with 16 branches at each node. -/

/-- The types of the elements that `identVal` and `tokVal` leave out. -/
abbrev boxVal : Int32 := 4
abbrev markVal : Int32 := 6

/-- Four bits of the number of an element, plus 16 times its type if this is the element itself. -/
field saIndex := b0 0
/-- How many of the 16 pointers of an index node are not null. -/
field saUsed := b1 0
/-- The level of the group that an element got its value in, like `eqLevel`. -/
field saLev := b1 0
/-- How many references there are to an element, or what element a saved value belongs to. -/
field saRef := left 1
/-- The value of an element, if it is a pointer; for `\count` and `\dimen` this is the number of the register. -/
field saPtr := right 1
/-- The value of a `\count` or `\dimen` register. -/
field saInt := right 2

/-- Elements with a smaller `saIndex` have an integer or a dimension as their value, glue, a box, or tokens. -/
abbrev dimenValLimit : Int32 := 0x20
abbrev muValLimit : Int32 := 0x40
abbrev boxValLimit : Int32 := 0x50
abbrev tokValLimit : Int32 := 0x60

abbrev indexNodeSize : Int32 := 9
abbrev pointerNodeSize : Int32 := 2
abbrev wordNodeSize : Int32 := 3
abbrev markClassNodeSize : Int32 := 4

@[inline] def saType (p : Pointer) : TexM Int32 := return (← saIndex p) / 16

/-- Pointer number `i` of an index node. A mark class has its five marks in the same places. -/
@[inline] def saEntry (q : Pointer) (i : Int32) : TexM Pointer := if odd i then link (q + i / 2 + 1) else info (q + i / 2 + 1)
@[inline] def setSaEntry (q : Pointer) (i : Int32) (p : Pointer) : TexM Unit :=
  if odd i then setLink (q + i / 2 + 1) p else setInfo (q + i / 2 + 1) p

/-- §411. Whether the operand of `registerCmd` or `toksRegisterCmd` is an element of a sparse array and not a type. -/
@[inline] def isElement (chr : Int32) : Bool := chr < memBot || chr > loMemStatMax

/-- The value of a register. -/
@[inline] def saValue (p : Pointer) : TexM Int32 := do
  if (← saIndex p) < dimenValLimit then saInt p else saPtr p

/-- The number of the register that an element is. -/
def saNumber (p : Pointer) : Proc Int32 := proc do
  if (← saIndex p) < dimenValLimit then return ← saPtr p
  let q1 ← link p
  let q2 ← link q1
  return (← saIndex p) % 16 + 16 * (← saIndex q1) + 256 * ((← saIndex q2) + 16 * (← saIndex (← link q2)))

/-- Whether the token list of a macro says that it is `\protected`. -/
@[inline] def isProtected (list : Pointer) : TexM Bool := return (← info (← link list)) == protectedToken

end Tex.Engine
