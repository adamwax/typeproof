import Tex.ETeX.Expressions
import Tex.XeTeX.Items

/-!
# Values that e-TeX and its successors have names for (§424)
-/

namespace Tex.Engine

/-- The number of nodes from `p` on. -/
private partial def countNodes (p : Pointer) (n : Int32 := 0) : Proc Int32 := proc do
  if p == null then return n else countNodes (← link p) (n + 1)

/-- The code of the innermost conditional plus 1, which is negative after `\unless`, or 0 if there is none. -/
private def conditionType : Proc Int32 := proc do
  if (← condPtr.get) == null then return 0
  let test ← curIf.get
  return if test < unlessCode then test + 1 else -(test - unlessCode + 1)

/-- 1 in the part of the innermost conditional before `\else`, -1 after that, and 0 where there is no conditional or its
condition has not been read. -/
private def conditionBranch : Proc Int32 := proc do
  let limit ← ifLimit.get
  return if limit == orCode || limit == elseCode then 1 else if limit == fiCode then -1 else 0

/-- Reads glue, and returns a part of it. -/
private def partOfGlue (part : Pointer → TexM Int32) : Proc Int32 := proc do
  scanGlue glueVal
  let spec ← curVal.get
  let value ← part spec
  deleteGlueRef spec
  return value

private def integerItem (m : Int32) : Proc Int32 := proc do
  if m == eTeXVersionCode then return 2
  else if m == currentGroupLevelCode then return (← curLevel.get) - levelOne
  else if m == currentGroupTypeCode then curGroup.get
  else if m == currentIfLevelCode then countNodes (← condPtr.get)
  else if m == currentIfTypeCode then conditionType
  else if m == currentIfBranchCode then conditionBranch
  else if m == glueStretchOrderCode then partOfGlue stretchOrder
  else partOfGlue shrinkOrder

/-- Reads a font and a character, and returns a dimension of the character, or 0 if the font does not have it. -/
private def characterDimen (m : Int32) : Proc Scaled := proc do
  scanFontIdent
  let f ← curVal.get
  scanUsvNum
  let c ← curVal.get
  if ← isOpenType f then return ← openTypeDimen m f c
  if c < (← fontBc.get f) || c > (← fontEc.get f) then return 0
  let i ← charInfo f c
  if m == fontCharWdCode then charWidth f i
  else if m == fontCharHtCode then charHeight f (heightDepth i)
  else if m == fontCharDpCode then charDepth f (heightDepth i)
  else charItalic f i

/-- Reads a number, and returns the length or indentation of that line in `\parshape`. For `\parshapedimen`, the number
counts both of these for each line. -/
private def parShapeItem (m : Int32) : Proc Scaled := proc do
  scanInt
  let n ← curVal.get
  let shape ← parShapePtr.get
  if shape == null || n <= 0 then return 0
  let isIndent := if m == parShapeDimenCode then odd n else m == parShapeIndentCode
  let line := if m == parShapeDimenCode then n / 2 + n % 2 else n
  right (shape + 2 * min line (← info shape) - if isIndent then 1 else 0)

private def dimenItem (m : Int32) : Proc Scaled := proc do
  if m <= fontCharIcCode then characterDimen m
  else if m <= parShapeDimenCode then parShapeItem m
  else partOfGlue (if m == glueStretchCode then stretch else shrink)

/-- The time since the start of the job or `\pdfresettimer`, in units of 2⁻¹⁶ seconds. -/
private def elapsedTime : Proc Int32 := proc do
  let passed := (← IO.monoMsNow) - (← (← env).pdf.get).timerStart
  return Int32.ofNat (min (passed * 65536 / 1000) infinity.toNatClampNeg)

set_option compiler.ignoreBorrowAnnotation true in
/-- §424 -/
@[export leantex_fetch_new_item] def fetchNewItemImpl (m : Int32) : Proc Unit := proc do
  if m >= xeTeXVersionCode then
    curVal.set (← xeTeXItem m)
    curValLevel.set (if m == xeTeXGlyphBoundsCode then dimenVal else intVal)
  else if m >= pdfTeXVersionCode then
    curVal.set (← if m == pdfTeXVersionCode then pure 140
      else if m == pdfShellEscapeCode then pure (if ← (← env).hasShell.get then 1 else 2)
      else if m == pdfElapsedTimeCode then elapsedTime else pdfItems.get (m - pdfTeXVersionCode))
    curValLevel.set intVal
  else if m >= eTeXExpr then scanExpression (m - eTeXExpr)
  else if m >= muToGlueCode then
    scanGlue (if m == muToGlueCode then muVal else glueVal)
    curValLevel.set (if m == muToGlueCode then glueVal else muVal)
  else
    let isDimen := m >= fontCharWdCode
    curVal.set (← if isDimen then dimenItem m else integerItem m)
    curValLevel.set (if isDimen then dimenVal else intVal)

end Tex.Engine
