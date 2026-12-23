import Tex.Engine.Scan

/-!
# Expressions

The value of `\numexpr`, `\dimexpr`, `\glueexpr` or `\muexpr` is a sum of terms, and a term is a product. A factor can
only be applied to its term once the operator after it is known, because `a * b / c` does not round before it divides.
-/

namespace Tex.Engine

/-- What comes before the current term or factor of an expression. -/
codes 0 exprNone exprAdd exprSub exprMult exprDiv exprScale

/-!
As far as an expression has been read, or a part of one in parentheses, it is in six numbers:

* `type`, the type of its value, from `intVal` to `muVal`,
* `sum`, the sum of the terms that are complete,
* `sumState`, which says whether the current term is added to that or subtracted from it,
* `term`, the product of the factors that are complete,
* `termState`, which says what the next factor does to that,
* `numerator`, by which `term` still has to be multiplied if `termState` is `exprScale`.

An expression that waits for the end of one in parentheses is in a node of `mem`. -/

private abbrev expressionNodeSize : Int32 := 4
field exprSum := right 1
field exprTerm := right 2
field exprNumerator := right 3

private def pushExpression (type sum sumState term termState numerator : Int32) (stack : Pointer) : Proc Pointer := proc do
  let q ← getNode expressionNodeSize
  setLink q stack
  setKind q type (4 * termState + sumState)
  setExprSum q sum
  setExprTerm q term
  setExprNumerator q numerator
  return q

/-! ## Arithmetic -/

/-- The integer nearest to `x * n / d`, or `none` if there is none or its size is above `largest`. -/
@[inline] def scaleBy (x n d largest : Int32) : Option Int32 :=
  if d == 0 then none
  else
    let size (x : Int32) : UInt64 := (abs x).toUInt32.toUInt64
    let result := (2 * (size x * size n) + size d) / (2 * size d)
    let isNegative := (x < 0) != ((n < 0) != (d < 0))
    if result > size largest then none else some (if isNegative then -⟨result.toUInt32⟩ else ⟨result.toUInt32⟩)

/-- A result, or 0 and `arithError` if there is none. -/
@[inline] private def orArithError (result? : Option Int32) : TexM Int32 := do
  match result? with
  | some result => return result
  | none =>
    arithError.set true
    return 0

private def scale (x n d largest : Int32) : Proc Int32 := proc do orArithError (scaleBy x n d largest)

/-- Adds `y` to `x`, unless the size of that is above `largest`. -/
private def addWithin (x y largest : Int32) : Proc Int32 := proc do
  let sum := x.toInt64 + y.toInt64
  orArithError (if sum > largest.toInt64 || sum < -largest.toInt64 then none else some sum.toInt32)

private def largestOf (type : Int32) : Int32 := if type == intVal then infinity else maxDimen

/-- Gives glue that does not stretch or shrink the lowest order. -/
private def normalizeGlue (q : Pointer) : Proc Unit := proc do
  if (← stretch q) == 0 then setStretchOrder q normal
  if (← shrink q) == 0 then setShrinkOrder q normal

/-- Replaces the factor `f`, which is of the given type, by zero if it is out of range. -/
private def checkFactor (type f : Int32) : Proc Int32 := proc do
  let isOutside (x largest : Int32) : Bool := x > largest || x < -largest
  if type < glueVal then orArithError (if isOutside f (largestOf type) then none else some f)
  else if isOutside (← width f) maxDimen || isOutside (← stretch f) maxDimen || isOutside (← shrink f) maxDimen then
    arithError.set true
    deleteGlueRef f
    newSpec zeroGlue
  else return f

/-- Applies the factor `f` to the current term, given the operator after it. -/
private def applyFactor (type term termState numerator f next : Int32) : Proc Int32 := proc do
  if termState == exprNone then
    if type < glueVal || next == exprNone then return f
    let q ← newSpec f
    deleteGlueRef f
    normalizeGlue q
    return q
  let n := if termState == exprMult then f else if termState == exprDiv then 1 else numerator
  let d := if termState == exprMult then 1 else f
  if type < glueVal then return ← scale term n d (largestOf type)
  setWidth term (← scale (← width term) n d maxDimen)
  setStretch term (← scale (← stretch term) n d maxDimen)
  setShrink term (← scale (← shrink term) n d maxDimen)
  return term

/-- Adds the current term to the sum, or subtracts it. -/
private def addTerm (type sum sumState term : Int32) : Proc Int32 := proc do
  if sumState == exprNone then return term
  let signed (x : Int32) : Int32 := if sumState == exprSub then -x else x
  if type < glueVal then return ← addWithin sum (signed term) (largestOf type)
  addGlue signed
  deleteGlueRef term
  normalizeGlue sum
  return sum
where
  @[inline] addGlue (signed : Int32 → Int32) : TexM Unit := do
    setWidth sum (← addWithin (← width sum) (signed (← width term)) maxDimen)
    let order ← stretchOrder term
    if (← stretchOrder sum) == order then setStretch sum (← addWithin (← stretch sum) (signed (← stretch term)) maxDimen)
    else if (← stretchOrder sum) < order && (← stretch term) != 0 then
      setStretch sum (← stretch term)
      setStretchOrder sum order
    let order ← shrinkOrder term
    if (← shrinkOrder sum) == order then setShrink sum (← addWithin (← shrink sum) (signed (← shrink term)) maxDimen)
    else if (← shrinkOrder sum) < order && (← shrink term) != 0 then
      setShrink sum (← shrink term)
      setShrinkOrder sum order

/-! ## Reading -/

/-- Reads the operator after a factor, or the end of the expression. -/
private def scanOperator (isNested : Bool) : Proc Int32 := proc do
  getNonBlank
  let t ← curTok.get
  if t == otherToken + '+' then return exprAdd
  if t == otherToken + '-' then return exprSub
  if t == otherToken + '*' then return exprMult
  if t == otherToken + '/' then return exprDiv
  if !isNested then
    if (← curCmd.get) != relaxCmd then backInput
  else if t != otherToken + ')' then
    printErr "Missing ) inserted for expression"
    help #["I was expecting to see `+', `-', `*', `/', or `)'. Didn't."]
    backError
  return exprNone

private def scanQuantity (type : Int32) : Proc Int32 := proc do
  if type == intVal then scanInt else if type == dimenVal then scanNormalDimen else scanGlue type
  curVal.get

mutual

/-- Reads the next factor of an expression and the rest of it, and returns its value. Then `arithError` says whether there has been an
arithmetic error, as `isBad` does for what has been read. The expressions around this one are at `stack`. -/
private partial def scanFactor (type sum sumState term termState numerator : Int32) (stack : Pointer) (isBad : Bool) :
    Proc Int32 := proc do
  let factorType := if termState == exprNone then type else intVal
  getNonBlank
  if (← curTok.get) == otherToken + '(' then
    let stack ← pushExpression type sum sumState term termState numerator stack
    scanFactor factorType 0 exprNone 0 exprNone 0 stack isBad
  else
    backInput
    afterFactor type sum sumState term termState numerator (← scanQuantity factorType) stack isBad

/-- Goes on after the factor `f`. -/
private partial def afterFactor (type sum sumState term termState numerator f : Int32) (stack : Pointer) (isBad : Bool) :
    Proc Int32 := proc do
  let next ← scanOperator (stack != null)
  arithError.set isBad
  let f ← checkFactor (if termState == exprNone then type else intVal) f
  if termState == exprMult && next == exprDiv then
    return ← scanFactor type sum sumState term exprScale f stack (← arithError.get)
  let term ← applyFactor type term termState numerator f next
  if next > exprSub then return ← scanFactor type sum sumState term next 0 stack (← arithError.get)
  let sum ← addTerm type sum sumState term
  let isBad ← arithError.get
  if next != exprNone then scanFactor type sum next 0 exprNone 0 stack isBad
  else if stack == null then return sum
  else goOutside sum stack isBad

/-- Goes on with the expression at `stack` after a factor in parentheses. -/
private partial def goOutside (f : Int32) (stack : Pointer) (isBad : Bool) : Proc Int32 := proc do
  let outside ← link stack
  let type ← type stack
  let states ← subtype stack
  let sum ← exprSum stack
  let term ← exprTerm stack
  let numerator ← exprNumerator stack
  freeNode stack expressionNodeSize
  afterFactor type sum (states % 4) term (states / 4) numerator f outside isBad

end

/-- Reads an expression of the given type and leaves its value in `curVal`; glue comes with a reference. -/
def scanExpression (type : Int32) : Proc Unit := proc do
  let error' ← arithError.get
  expandDepthCount.incr
  if (← expandDepthCount.get) >= (← config (·.expandDepth)) then overflow "expansion depth" (← config (·.expandDepth))
  let value ← scanFactor type 0 exprNone 0 exprNone 0 null false
  expandDepthCount.decr
  curVal.set value
  if ← arithError.get then
    printErr "Arithmetic overflow"
    help #["I can't evaluate this expression,", "since the result is out of range."]
    error
    if type < glueVal then curVal.set 0
    else
      deleteGlueRef value
      addGlueRef zeroGlue
      curVal.set zeroGlue
  arithError.set error'
  curValLevel.set type

end Tex.Engine
