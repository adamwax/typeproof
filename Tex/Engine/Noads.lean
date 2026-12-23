import Tex.Engine.Lists

/-!
# Noads (§680–§705, §715–§718)

While TeX reads a formula it builds an mlist, whose items are mostly noads. Three words of a noad, its fields, describe
its nucleus, superscript and subscript; the `mathType` of such a word says whether it holds a character, a box, another
mlist or nothing.
-/

namespace Tex.Engine

/-! ## Fields (§681–§689) -/

/-- §681. The nucleus of a noad. -/
@[always_inline, inline] def nucleus (p : Pointer) : Pointer := p + 1
/-- §681. The superscript of a noad. -/
@[always_inline, inline] def supscr (p : Pointer) : Pointer := p + 2
/-- §681. The subscript of a noad. -/
@[always_inline, inline] def subscr (p : Pointer) : Pointer := p + 3
/-- §681. What a field holds. -/
field mathType := right 0
/-- §681. A field with a character has a math code whose class is 0. -/
field mathCodeIn := left 0
/-- §681. The family of the character in a field. -/
@[inline] def fam (a : Pointer) : TexM Int32 := return mathFamily (← mathCodeIn a)
/-- §681. The character in a field. -/
@[inline] def chrIn (a : Pointer) : TexM Int32 := return mathChr (← mathCodeIn a)
/-- §681. Replaces the character in a field by another one of its family. -/
@[inline] def setChrIn (a : Pointer) (c : Int32) : TexM Unit := do setMathCodeIn a (packMathCode 0 (← fam a) c)

/-- §684. Fills in a field that holds a box, an mlist or nothing. -/
@[inline] def setField (a : Pointer) (type info : Int32) : TexM Unit := do
  setMathType a type
  setInfo a info
/-- §684. Clears the nucleus, superscript and subscript of a noad. -/
def setEmptyFields (p : Pointer) : Proc Unit := proc do
  setField (nucleus p) empty null
  setField (subscr p) empty null
  setField (supscr p) empty null

/-- §683. The first delimiter of a radical or fraction noad. -/
@[always_inline, inline] def leftDelimiter (p : Pointer) : Pointer := p + 4
/-- §683. The second delimiter of a fraction noad. -/
@[always_inline, inline] def rightDelimiter (p : Pointer) : Pointer := p + 5
/-- §683. The smallest variant of a delimiter, as a math code whose class is 0. The code 0 stands for none. -/
field smallVariant := left 0
/-- §683. The character that starts the larger variants of a delimiter, in the same form. -/
field largeVariant := right 0
/-- §683. The thickness of the line in a fraction noad. -/
field thickness := right 1
/-- §683. The numerator of a fraction noad. -/
abbrev numerator : Pointer → Pointer := supscr
/-- §683. The denominator of a fraction noad. -/
abbrev denominator : Pointer → Pointer := subscr

/-- §687. The accent of an accent noad. -/
@[always_inline, inline] def accentChr (p : Pointer) : Pointer := p + 4
/-- §687. The delimiter of a left or right noad. -/
abbrev delimiter : Pointer → Pointer := nucleus
/-- §687. Whether an item of an mlist can have a superscript and a subscript. -/
@[inline] def scriptsAllowed (p : Pointer) : TexM Bool := return (← type p) >= ordNoad && (← type p) < leftNoad

/-- §689. The mlist that a choice node stands for in display style. -/
field displayMlist := left 1
/-- §689. The mlist that a choice node stands for in text style. -/
field textMlist := right 1
/-- §689. The mlist that a choice node stands for in script style. -/
field scriptMlist := left 2
/-- §689. The mlist that a choice node stands for in scriptscript style. -/
field scriptScriptMlist := right 2

/-- §725. The hlist that a noad has been translated into. -/
field newHlist := right 1

/-! ## Parameters of the symbol and extension fonts (§699–§701) -/

/-- §699. Prints the name of the table of fonts for a size. -/
def printSize (s : Int32) : Proc Unit :=
  printEsc (if s == textSize then "textfont" else if s == scriptSize then "scriptfont" else "scriptscriptfont")

/-- §700. A parameter of the symbol font, which is in family 2, for a size. An OpenType font has values of its own for these. -/
def mathsy (code size : Int32) : Proc Scaled := proc do
  let f ← famFnt (2 + size)
  if ← isMathFont f then return (← openedFont? f).elim 0 (Int32.ofInt <| ·.font.symbolParameter code.toNatClampNeg)
  fontParam code f
/-- §700. The height of `x`. -/
def mathXHeight (size : Int32) : Proc Scaled := mathsy 5 size
/-- §700. The width of 18mu. -/
def mathQuad (size : Int32) : Proc Scaled := mathsy 6 size
/-- §700. How far to raise a numerator in display style. -/
def num1 (size : Int32) : Proc Scaled := mathsy 8 size
/-- §700. How far to raise a numerator above a line in other styles. -/
def num2 (size : Int32) : Proc Scaled := mathsy 9 size
/-- §700. How far to raise the upper part of an `\atop` in other styles. -/
def num3 (size : Int32) : Proc Scaled := mathsy 10 size
/-- §700. How far to lower a denominator in display style. -/
def denom1 (size : Int32) : Proc Scaled := mathsy 11 size
/-- §700. How far to lower a denominator in other styles. -/
def denom2 (size : Int32) : Proc Scaled := mathsy 12 size
/-- §700. How far to raise a superscript in display style. -/
def sup1 (size : Int32) : Proc Scaled := mathsy 13 size
/-- §700. How far to raise a superscript in other uncramped styles. -/
def sup2 (size : Int32) : Proc Scaled := mathsy 14 size
/-- §700. How far to raise a superscript in cramped styles. -/
def sup3 (size : Int32) : Proc Scaled := mathsy 15 size
/-- §700. How far to lower a subscript that has no superscript above it. -/
def sub1 (size : Int32) : Proc Scaled := mathsy 16 size
/-- §700. How far to lower a subscript that has a superscript above it. -/
def sub2 (size : Int32) : Proc Scaled := mathsy 17 size
/-- §700. How far the baseline of a superscript is below the top of a large box. -/
def supDrop (size : Int32) : Proc Scaled := mathsy 18 size
/-- §700. How far the baseline of a subscript is below the bottom of a large box. -/
def subDrop (size : Int32) : Proc Scaled := mathsy 19 size
/-- §700. The size of the delimiters around a fraction in display style. -/
def delim1 (size : Int32) : Proc Scaled := mathsy 20 size
/-- §700. The size of the delimiters around a fraction in other styles. -/
def delim2 (size : Int32) : Proc Scaled := mathsy 21 size
/-- §700. The height of fraction lines above the baseline. -/
def axisHeight (size : Int32) : Proc Scaled := mathsy 22 size
/-- §700. How many parameters a symbol font needs. -/
abbrev totalMathsyParams : Int32 := 22

/-- §701. A parameter of the extension font, which is in family 3, for the current size. -/
def mathex (code : Int32) : Proc Scaled := proc do
  let f ← famFnt (3 + (← curSize.get))
  if ← isMathFont f then return (← openedFont? f).elim 0 (Int32.ofInt <| ·.font.extensionParameter code.toNatClampNeg)
  fontParam code f
/-- §701. The thickness of the lines in `\over` and `\overline`. -/
def defaultRuleThickness : Proc Scaled := mathex 8
/-- §701. The least space between an operator and the limit above it. -/
def bigOpSpacing1 : Proc Scaled := mathex 9
/-- §701. The least space between an operator and the limit below it. -/
def bigOpSpacing2 : Proc Scaled := mathex 10
/-- §701. The least distance from the baseline of the limit above an operator to the operator. -/
def bigOpSpacing3 : Proc Scaled := mathex 11
/-- §701. The least distance from an operator to the baseline of the limit below it. -/
def bigOpSpacing4 : Proc Scaled := mathex 12
/-- §701. The space beyond the limits of an operator. -/
def bigOpSpacing5 : Proc Scaled := mathex 13
/-- §701. How many parameters an extension font needs. -/
abbrev totalMathexParams : Int32 := 13

/-! ## Styles (§702, §703) -/

/-- §702. The style of a formula under a line or an accent. -/
def crampedStyle (style : Int32) : Int32 := 2 * (style / 2) + cramped
/-- §702. The style of a subscript. -/
def subStyle (style : Int32) : Int32 := 2 * (style / 4) + scriptStyle + cramped
/-- §702. The style of a superscript. -/
def supStyle (style : Int32) : Int32 := 2 * (style / 4) + scriptStyle + style % 2
/-- §702. The style of a numerator. -/
def numStyle (style : Int32) : Int32 := style + 2 - 2 * (style / 6)
/-- §702. The style of a denominator. -/
def denomStyle (style : Int32) : Int32 := 2 * (style / 2) + cramped + 2 - 2 * (style / 6)

/-- §703. The size of the fonts for a style. -/
def styleSize (style : Int32) : Int32 := if style < scriptStyle then textSize else scriptSize * ((style - textStyle) / 2)

/-- §703. Sets `curSize` and `curMu` to what belongs to `curStyle`. -/
def setCurSize : Proc Unit := proc do
  let size := styleSize (← curStyle.get)
  curSize.set size
  curMu.set (← xOverN (← mathQuad size) 18)

/-! ## Boxes and glue (§704, §705, §715–§718) -/

/-- §704. A rule of thickness `t` that is as wide as the box it will be put into. -/
def fractionRule (t : Scaled) : Proc Pointer := proc do
  let p ← newRule
  setHeight p t
  setDepth p 0
  return p

/-- §705. Puts a line of thickness `t` over the box `b`, with a space of `k` below the line and of `t` above it. -/
def overbar (b : Pointer) (k t : Scaled) : Proc Pointer := proc do
  let p ← newKern k
  setLink p b
  let q ← fractionRule t
  setLink q p
  let p ← newKern t
  setLink p q
  vpack p 0 additional

/-- §715. The last node of the list that `p` is in. -/
partial def lastInList (p : Pointer) : Proc Pointer := proc do
  let next ← link p
  if next == null then return p
  lastInList next

/-- §715. Centers what the box `b` holds in a box of width `w`. -/
def rebox (b : Pointer) (w : Scaled) : Proc Pointer := proc do
  if (← width b) == w || (← listPtr b) == null then
    setWidth b w
    return b
  let b ← if (← type b) == vlistNode then hpack b 0 additional else pure b
  let p ← listPtr b
  if (← isCharNode p) && (← link p) == null then
    let f ← font p
    let v ← charWidth f (← charInfo f (← character p))
    if v != (← width b) then setLink p (← newKern ((← width b) - v))
  freeNode b boxNodeSize
  let b ← newGlue ssGlue
  setLink b p
  setLink (← lastInList p) (← newGlue ssGlue)
  hpack b w exactly

/-- §716. How a dimension in mu becomes one in points when 1mu is the given number of points. -/
private structure MathUnit where
  /-- The whole points in 1mu. -/
  whole : Int32
  /-- The rest of 1mu, in units of 2⁻¹⁶pt. -/
  fraction : Scaled

/-- §716. Splits the size `m` of 1mu into whole points and a fraction that is not negative. -/
private def mathUnit (m : Scaled) : TexM MathUnit := do
  let n ← xOverN m unity
  let f ← remainder.get
  return if f < 0 then ⟨n - 1, f + unity⟩ else ⟨n, f⟩

/-- §716. Converts a dimension from mu to points. -/
private def muMult (unit : MathUnit) (x : Scaled) : Proc Scaled := proc do
  nxPlusY unit.whole x (← xnOverD x unit.fraction unity)

/-- §716. Makes a glue specification from `g`, which is in mu, when 1mu is `m`. -/
def mathGlue (g : Pointer) (m : Scaled) : Proc Pointer := proc do
  let unit ← mathUnit m
  let p ← getNode glueSpecSize
  setWidth p (← muMult unit (← width g))
  setKind p (← stretchOrder g) (← shrinkOrder g)
  setStretch p (← if (← stretchOrder p) == normal then muMult unit (← stretch g) else stretch g)
  setShrink p (← if (← shrinkOrder p) == normal then muMult unit (← shrink g) else shrink g)
  return p

/-- §717. Converts the kern node `p` from mu to points, if it is in mu, when 1mu is `m`. -/
def mathKern (p : Pointer) (m : Scaled) : Proc Unit := proc do
  if (← subtype p) == muGlue then
    let unit ← mathUnit m
    setWidth p (← muMult unit (← width p))
    setSubtype p explicit

/-- §718. Throws the current mlist away. -/
def flushMath : Proc Unit := proc do
  flushNodeList (← link (← head.get))
  flushNodeList (← incompleatNoad.get)
  setLink (← head.get) null
  tail.set (← head.get)
  incompleatNoad.set null

end Tex.Engine
