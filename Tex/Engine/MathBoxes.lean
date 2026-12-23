import Tex.Engine.Delimiters

/-!
# Fractions, limits and scripts (§743–§751, §756–§759)

Once the parts of a noad are in boxes, the procedures here put them together. How far to shift each part depends on the
parameters of the symbol and extension fonts, as Appendix G of The TeXbook explains. If `curF`, the font of the last character
before, is one for mathematics, XeTeX takes what that says instead of the rules that TeX has for the spaces between the parts.
-/

namespace Tex.Engine

/-! ## Fractions (§743–§748) -/

/-- §744–§746. How far to raise the numerator `x` and to lower the denominator `z` when the line between them has
thickness `t`. -/
private def fractionShifts (x z : Pointer) (t : Scaled) : TexM (Scaled × Scaled) := do
  let size ← curSize.get
  let inDisplay := (← curStyle.get) < textStyle
  let shiftUp ← if inDisplay then num1 size else if t != 0 then num2 size else num3 size
  let shiftDown ← if inDisplay then denom1 size else denom2 size
  let bottom := shiftUp - (← depth x)
  let top := (← height z) - shiftDown
  let f ← curF.get
  let isMathFont ← isMathFont f
  if t == 0 then
    let clr ← if isMathFont then mathConstant f (if inDisplay then .stackDisplayStyleGapMin else .stackGapMin)
      else pure ((if inDisplay then 7 else 3) * (← defaultRuleThickness))
    let delta := half (clr - (bottom - top))
    return if delta > 0 then (shiftUp + delta, shiftDown + delta) else (shiftUp, shiftDown)
  let clr := if inDisplay then 3 * t else t
  let above ← if !isMathFont then pure clr
    else mathConstant f (if inDisplay then .fractionNumDisplayStyleGapMin else .fractionNumeratorGapMin)
  let below ← if !isMathFont then pure clr
    else mathConstant f (if inDisplay then .fractionDenomDisplayStyleGapMin else .fractionDenominatorGapMin)
  let delta := half t
  let axis ← axisHeight size
  let delta1 := above - (bottom - (axis + delta))
  let delta2 := below - (axis - delta - top)
  return (if delta1 > 0 then shiftUp + delta1 else shiftUp, if delta2 > 0 then shiftDown + delta2 else shiftDown)

/-- §747. A box with the numerator `x` above the denominator `z`, which has the same width, and a line of thickness `t`
between them. -/
private def stackFraction (x z : Pointer) (t : Scaled) : Proc Pointer := proc do
  let (shiftUp, shiftDown) ← fractionShifts x z t
  let v ← newNullBox
  setType v vlistNode
  setHeight v (shiftUp + (← height x))
  setDepth v ((← depth z) + shiftDown)
  setWidth v (← width x)
  let bottom := shiftUp - (← depth x)
  let top := (← height z) - shiftDown
  if t == 0 then
    let p ← newKern (bottom - top)
    setLink p z
    setLink x p
  else
    let axis ← axisHeight (← curSize.get)
    let delta := half t
    let y ← fractionRule t
    let p ← newKern (axis - delta - top)
    setLink y p
    setLink p z
    let p ← newKern (bottom - (axis + delta))
    setLink p y
    setLink x p
  setListPtr v x
  return v

/-- §748. Translates the fraction noad `q`, given boxes of the same width with its numerator and its denominator. -/
def finishFraction (q x z : Pointer) : Proc Unit := proc do
  let v ← stackFraction x z (← thickness q)
  let size ← curSize.get
  let delta ← if (← curStyle.get) < textStyle then delim1 size else delim2 size
  let x ← varDelimiter (leftDelimiter q) size delta
  setLink x v
  let z ← varDelimiter (rightDelimiter q) size delta
  setLink v z
  setNewHlist q (← hpack x 0 additional)

/-! ## Limits, superscripts and subscripts (§750, §751, §756–§759) -/

/-- §750, §751. Translates the operator noad `q`, given boxes with its nucleus `y` and with the limits `x` above and `z`
below it; the upper limit goes `delta` to the right of the lower one. -/
def attachLimits (q x y z : Pointer) (delta : Scaled) : Proc Unit := proc do
  let v ← newNullBox
  setType v vlistNode
  setWidth v (max (max (← width y) (← width x)) (← width z))
  let x ← rebox x (← width v)
  let y ← rebox y (← width v)
  let z ← rebox z (← width v)
  setShiftAmount x (half delta)
  setShiftAmount z (-(← shiftAmount x))
  setHeight v (← height y)
  setDepth v (← depth y)
  if (← mathType (supscr q)) == empty then
    freeNode x boxNodeSize
    setListPtr v y
  else
    let shiftUp := max ((← bigOpSpacing3) - (← depth x)) (← bigOpSpacing1)
    let p ← newKern shiftUp
    setLink p y
    setLink x p
    let p ← newKern (← bigOpSpacing5)
    setLink p x
    setListPtr v p
    setHeight v ((← height v) + (← bigOpSpacing5) + (← height x) + (← depth x) + shiftUp)
  if (← mathType (subscr q)) == empty then freeNode z boxNodeSize
  else
    let shiftDown := max ((← bigOpSpacing4) - (← height z)) (← bigOpSpacing2)
    let p ← newKern shiftDown
    setLink y p
    setLink p z
    let p ← newKern (← bigOpSpacing5)
    setLink z p
    setDepth v ((← depth v) + (← bigOpSpacing5) + (← height z) + (← depth z) + shiftDown)
  setNewHlist q v

/-- §756. The least distances by which to raise the superscript and to lower the subscript of the hlist `p`. -/
def scriptShifts (p : Pointer) : TexM (Scaled × Scaled) := do
  if (← isCharNode p) || (← isGlyph p) then return (0, 0)
  let z ← hpack p 0 additional
  let t := if (← curStyle.get) < scriptStyle then scriptSize else scriptScriptSize
  let shiftUp := (← height z) - (← supDrop t)
  let shiftDown := (← depth z) + (← subDrop t)
  freeNode z boxNodeSize
  return (shiftUp, shiftDown)

/-- §757. Finishes the box `x` with a subscript that has no superscript above it, and lowers it by at least
`shiftDown`. Returns how far. -/
def finishSubscript (x : Pointer) (shiftDown : Scaled) : Proc Scaled := proc do
  let size ← curSize.get
  let f ← curF.get
  setWidth x ((← width x) + (← scriptSpace.get))
  let top ← if ← isMathFont f then mathConstant f .subscriptTopMax else pure (abs ((← mathXHeight size) * 4) / 5)
  let shiftDown := max (max shiftDown (← sub1 size)) ((← height x) - top)
  setShiftAmount x shiftDown
  return shiftDown

/-- §758. Finishes the box `x` with a superscript, and returns how far to raise it, which is at least `shiftUp`. -/
def finishSuperscript (x : Pointer) (shiftUp : Scaled) : Proc Scaled := proc do
  let size ← curSize.get
  let style ← curStyle.get
  let f ← curF.get
  setWidth x ((← width x) + (← scriptSpace.get))
  let least ← if odd style then sup3 size else if style < textStyle then sup1 size else sup2 size
  let bottom ← if ← isMathFont f then mathConstant f .superscriptBottomMin else pure (abs (← mathXHeight size) / 4)
  return max (max shiftUp least) ((← depth x) + bottom)

/-- §759. Finishes the box `y` with a subscript below the superscript in the box `x`. Returns how far to raise the superscript,
which is at least `shiftUp`, and how far to lower the subscript, which is at least `shiftDown`. -/
def separateScripts (x y : Pointer) (shiftUp shiftDown : Scaled) : TexM (Scaled × Scaled) := do
  let size ← curSize.get
  let f ← curF.get
  let isMathFont ← isMathFont f
  setWidth y ((← width y) + (← scriptSpace.get))
  let shiftDown := max shiftDown (← sub2 size)
  let bottom := shiftUp - (← depth x)
  let gap ← if isMathFont then mathConstant f .subSuperscriptGapMin else pure (4 * (← defaultRuleThickness))
  let clr := gap - (bottom - ((← height y) - shiftDown))
  if clr <= 0 then return (shiftUp, shiftDown)
  let least ← if isMathFont then mathConstant f .superscriptBottomMaxWithSubscript
    else pure (abs ((← mathXHeight size) * 4) / 5)
  let raise := max 0 (least - bottom)
  return (shiftUp + raise, shiftDown + clr - raise)

/-- §759. A box with the superscript `x` above the subscript `y`, and `delta` to the right of it. -/
def stackScripts (x y : Pointer) (delta shiftUp shiftDown : Scaled) : Proc Pointer := proc do
  setShiftAmount x delta
  let p ← newKern (shiftUp - (← depth x) - ((← height y) - shiftDown))
  setLink x p
  setLink p y
  let x ← vpack x 0 additional
  setShiftAmount x shiftDown
  return x

end Tex.Engine
