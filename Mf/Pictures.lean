import Mf.Assignments
import Mf.Contours
import Mf.Envelopes
import Mf.FontMetrics
import Mf.GfFile
import Mf.Screen

/-!
# The commands for pictures (§1052–§1075)
-/

namespace Mf

open Tex

/-! ## Operands (§1054–§1057, §1060, §1072) -/

/-- §1060. Reports that a command for pictures has no variable. -/
private def reportUnsuitable : Proc Unit := proc do
  expErr "Not a suitable variable"
  help #["At this point I needed to see the name of a picture variable.",
    "(Or perhaps you have indeed presented me with one; I might", "have missed it, if it wasn't followed by the proper token.)",
    "So I'll not change anything just now."]
  putGetFlushError 0

/-- §1057. Sets `curEdges` to the picture in the variable with the name `t`, or to null if there is none. -/
private def findEdgesVar (t : Pointer) : Proc Unit := proc do
  curEdges.set null
  let p ← findVariable t
  if p == null then reportLostVariable t
  else if (← type p) != pictureType then
    printErr "Variable "
    showTokenList t null 1000 0
    print " is the wrong type ("
    printType (← type p)
    printChar ')'
    help #["I was looking for a \"known\" picture variable.", "So I'll not change anything just now."]
    putGetError
  else curEdges.set (← value p)
  flushNodeList t

/-- Reads the name of a variable up to the token `flag`, and the name becomes the current expression. Reports an error if there is
something else. -/
private def scanVariableName (flag : Int32) : Proc Bool := proc do
  getXNext
  varFlag.set flag
  scanPrimary
  let isName := (← curType.get) == tokenListType
  if isName then curType.set vacuousType else reportUnsuitable
  return isName

/-- §1054. Reads a `withpen` or `withweight`, and returns whether the current expression is a pen or a weight then. -/
private def scanWith : Proc Bool := proc do
  let t ← curMod.get
  curType.set vacuousType
  getXNext
  scanExpression
  if (← curType.get) != t then
    -- §1055
    expErr "Improper type"
    help #[if t == penType then "Next time say `withpen <known pen expression>';"
        else "Next time say `withweight <known numeric expression>';",
      "I'll ignore the bad `with' clause and look for another."]
    putGetFlushError 0
    return false
  if t == penType then return true
  -- §1056
  let w := roundUnscaled (← curExp.get)
  curExp.set w
  if abs w < 4 && w != 0 then return true
  printErr "Weight must be -3, -2, -1, +1, +2, or +3"
  help #["I'll ignore the bad `with' clause and look for another."]
  putGetFlushError 0
  return false

/-- §1072. Reads a pair of known numbers after the token `cmd`. -/
private def scanPair (cmd : Int32) : MfM (Option (Scaled × Scaled)) := do
  if (← curCmd.get) != cmd then return none
  getXNext
  scanExpression
  let v ← curExp.get
  let pair ← if ← nicePair v (← curType.get) then do
      let p ← value v
      pure (some (← value (xPartLoc p), ← value (yPartLoc p)))
    else pure none
  flushCurExp 0
  return pair

/-! ## Adding to a picture (§1059–§1068) -/

/-- §1061. Adds the current expression to the picture whose name is `lhs`. -/
private def addPicture (lhs : Pointer) : Proc Unit := proc do
  findEdgesVar lhs
  if (← curEdges.get) != null && (← curType.get) != pictureType then
    expErr "Improper `addto'"
    help #["This expression should have specified a known picture.", "So I'll not change anything just now."]
    return ← putGetFlushError 0
  if (← curEdges.get) != null then mergeEdges (← curExp.get)
  flushCurExp 0

/-- §1065, §1066. Makes a cycle of a path that is not one, which goes there and back again. -/
private def doubled (path : Pointer) : Proc Pointer := proc do
  if (← link path) == path then
    let x ← xCoord path
    let y ← yCoord path
    setRightX path x
    setRightY path y
    setLeftX path x
    setLeftY path y
    setLeftType path explicitKnot
    setRightType path explicitKnot
    return path
  let p ← reversedCopy path
  let q ← link p
  replaceKnot (← pathTail.get) q
  replaceKnot p path
  return p
where
  /-- Makes `p` lead on as `q` does, and frees `q`. -/
  replaceKnot (p q : Pointer) : Proc Unit := proc do
    setRightX p (← rightX q)
    setRightY p (← rightY q)
    setRightType p (← rightType q)
    setLink p (← link q)
    freeNode q knotNodeSize

/-- §1068. Complains about a contour that does not turn to the left, or changes the sign of its weight. -/
private def checkTurningNumber (kind : Int32) : Proc Unit := proc do
  let n ← turningNumber.get
  let check ← turningCheck.get
  if n > 0 || kind == doublePathCode || check <= 0 then return
  let isPlain := (← link (← curPen.get)) == null
  if n < 0 && isPlain then return ← curWt.modify (- ·)
  if n == 0 && isPlain && check <= unity then return
  printStrange (if n == 0 then "Strange path (turning number is zero)" else "Backwards path (turning number is negative)")
  help #["The path doesn't have a counterclockwise orientation,", "so I'll probably have trouble drawing it.",
    "(See Chapter 27 of The METAFONTbook for more help.)"]
  putGetError

/-- §1064. Adds the pixels inside of `path`, or along it, with the weight `w` to the picture `curEdges`. -/
private def fillPath (path kind w : Int32) : Proc Unit := proc do
  let isCycle := (← leftType path) != endpoint
  if !isCycle && kind != doublePathCode then
    -- §1067
    printErr "Not a cycle"
    help #["That contour should have ended with `..cycle' or `&cycle'.", "So I'll not change anything just now."]
    putGetError
    return ← tossKnotList path
  curPathType.set kind
  let path ← if isCycle then pure path else doubled path
  let back ← if isCycle && kind == doublePathCode then reversedCopy path else pure null
  curWt.set w
  let margin ← maxOffset (← curPen.get)
  let spec ← makeSpec path margin (← tracingSpecs.get)
  checkTurningNumber kind
  fill spec margin
  if back != null then
    revTurns.set true
    let spec ← makeSpec back margin (← tracingSpecs.get)
    revTurns.set false
    fill spec margin
where
  fill (spec : Pointer) (margin : Scaled) : Proc Unit := if margin == 0 then fillSpec spec else fillEnvelope spec

/-- §1062, §1063. Reads the pen and the weight for a path, which is the current expression. Returns the weight. -/
private partial def scanOptions (w : Int32) : Proc Int32 := proc do
  if (← curCmd.get) != withOptionCmd then return w
  if !(← scanWith) then return ← scanOptions w
  if (← curType.get) == knownType then return ← scanOptions (← curExp.get)
  deletePenRef (← curPen.get)
  curPen.set (← curExp.get)
  scanOptions w

/-- §1062. Adds the current expression, a path, to the picture whose name is `lhs`. -/
private def addPath (lhs kind : Int32) : Proc Unit := proc do
  if (← curType.get) == pairType then pairToPath
  if (← curType.get) != pathType then
    expErr "Improper `addto'"
    help #["This expression should have been a known path.", "So I'll not change anything just now."]
    putGetFlushError 0
    return ← flushTokenList lhs
  let path ← curExp.get
  curPen.set nullPen
  let w ← scanOptions 1
  findEdgesVar lhs
  if (← curEdges.get) == null then tossKnotList path else fillPath path kind w
  deletePenRef (← curPen.get)

/-- §1059. Does `addto`. -/
def doAddTo : Proc Unit := proc do
  if ← scanVariableName thingToAddCmd then
    let lhs ← curExp.get
    let kind ← curMod.get
    getXNext
    scanExpression
    if kind == alsoCode then addPicture lhs else addPath lhs kind

/-! ## Other commands (§1070–§1075) -/

/-- §1070. Does `shipout`. -/
def doShipOut : Proc Unit := proc do
  getXNext
  varFlag.set semicolonCmd
  scanExpression
  let t ← curType.get
  if t == tokenListType then
    findEdgesVar (← curExp.get)
    curType.set vacuousType
  else if t == pictureType then curEdges.set (← curExp.get)
  else return ← reportUnsuitable
  if (← curEdges.get) != null then
    let c := characterCode (← charCode.get)
    storeDimensions c
    if (← proofing.get) >= 0 then shipOut c
  flushCurExp 0

/-- §1071. Does `display`. -/
def doDisplay : Proc Unit := proc do
  if ← scanVariableName inWindowCmd then
    let name ← curExp.get
    getXNext
    scanExpression
    let isNumber := (← curType.get) == knownType
    let k := roundUnscaled (← curExp.get)
    if isNumber && k >= 0 && k <= 15 && (← windowOpen.get k) != 0 then
      findEdgesVar name
      if (← curEdges.get) != null then displayEdges k
    else
      if isNumber then curExp.set (k * unity)
      expErr "Bad window number"
      help #["It should be the number of an open window."]
      putGetFlushError 0
      flushTokenList name

/-- §1073. Does `openwindow`. -/
def doOpenWindow : Proc Unit := proc do
  getXNext
  scanExpression
  let k := roundUnscaled (← curExp.get)
  if (← curType.get) == knownType && k >= 0 && k <= 15 then
    if let some (r0, c0) ← scanPair fromTokenCmd then
      if let some (r1, c1) ← scanPair toTokenCmd then
        if let some (x, y) ← scanPair atTokenCmd then return ← openWindow k r0 c0 r1 c1 x y
  printErr "Improper `openwindow'"
  help #["Say `openwindow k from (r0,c0) to (r1,c1) at (x,y)',", "where all quantities are known and k is between 0 and 15."]
  putGetError

/-- §1074. Does `cull`. -/
partial def doCull : Proc Unit := proc do
  if ← scanVariableName cullOpCmd then
    let name ← curExp.get
    let isKeeping := (← curMod.get) == keepCode
    if let some (low, high) ← scanPair cullOpCmd then
      let w ← weight 1
      let hasZero := low <= 0 && high >= 0
      if low <= high && hasZero != isKeeping then
        findEdgesVar name
        if (← curEdges.get) != null then
          cullEdges (floorUnscaled (low + unity - 1)) (floorUnscaled high) (if isKeeping then 0 else w) (if isKeeping then w else 0)
        return
    printErr "Bad culling amounts"
    help #["Always cull by known amounts that exclude 0."]
    putGetError
    flushTokenList name
where
  weight (w : Int32) : Proc Int32 := proc do
    if (← curCmd.get) != withOptionCmd || (← curMod.get) != knownType then return w
    if ← scanWith then weight (← curExp.get) else weight w

end Mf
