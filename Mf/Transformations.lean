import Mf.Sums

/-!
# Transformations (§952–§974)

An operation such as `scaled` or `transformed` applies a transformation, which comes from the current expression, to the value in
the capsule `p`. If parts of it are not known, it can only be applied to a pair or a transform of known numbers.
-/

namespace Mf

open Tex

/-- §954. The transformation of (x, y) into (txx · x + txy · y + tx, tyx · x + tyy · y + ty). -/
private structure Transform where
  txx : Scaled := unity
  txy : Scaled := 0
  tyx : Scaled := 0
  tyy : Scaled := unity
  tx : Scaled := 0
  ty : Scaled := 0

/-! ## The transformation (§953–§960) -/

/-- §957–§959. Changes the identity `q` into the transformation for `c` and the operand `p`. Returns `false` if that has the wrong
type. -/
private def installTransform (c : Int32) (p q : Pointer) : Proc Bool := proc do
  let t ← type p
  if c == rotatedByOp && t == knownType then
    nSinCos ((← value p) % (360 * unity) * 16)
    let cosine := roundFraction (← nCos.get)
    let sine := roundFraction (← nSin.get)
    setValue (xxPartLoc q) cosine
    setValue (yxPartLoc q) sine
    setValue (xyPartLoc q) (-sine)
    setValue (yyPartLoc q) cosine
    return true
  if (c == shiftedByOp || c == zScaledOp) && t == pairType then
    let r ← value p
    if c == shiftedByOp then
      install (xPartLoc q) (xPartLoc r)
      install (yPartLoc q) (yPartLoc r)
    else
      install (xxPartLoc q) (xPartLoc r)
      install (yyPartLoc q) (xPartLoc r)
      install (yxPartLoc q) (yPartLoc r)
      negateNumber (yPartLoc r)
      install (xyPartLoc q) (yPartLoc r)
    return true
  if t <= pairType then return false
  if c == slantedByOp then install (xyPartLoc q) p
  else if c == scaledByOp then
    install (xxPartLoc q) p
    install (yyPartLoc q) p
  else if c == xScaledOp then install (xxPartLoc q) p
  else if c == yScaledOp then install (yyPartLoc q) p
  else return false
  return true

/-- §953. Makes the current expression the transformation for `c` and itself. If that is entirely known, it is returned, and the current
expression becomes 0. -/
private def setUpTransform (c : Int32) : MfM (Option Transform) := do
  if c != transformedByOp || (← curType.get) != transformType then
    -- §955
    let p ← stashCurExp
    curExp.set (← idTransform)
    curType.set transformType
    if !(← installTransform c p (← value (← curExp.get))) then
      dispErr p "Improper transformation argument"
      help #["The expression shown above has the wrong type,", "so I can't transform anything using it.",
        "Proceed, and I'll omit the transformation."]
      putGetError
    freeCapsule p
  -- §956
  let q ← value (← curExp.get)
  for part in downTo (transformNodeSize / 2 - 1) 0 do
    if (← type (q + 2 * part)) != knownType then return none
  let transform := {
    txx := ← value (xxPartLoc q)
    txy := ← value (xyPartLoc q)
    tyx := ← value (yxPartLoc q)
    tyy := ← value (yyPartLoc q)
    tx := ← value (xPartLoc q)
    ty := ← value (yPartLoc q) }
  flushCurExp 0
  return some transform

/-- §960. Sets up a transformation that has to be known. -/
private def setUpKnownTransform (c : Int32) : MfM Transform := do
  if let some transform ← setUpTransform c then return transform
  expErr "Transform components aren't all known"
  help #["I'm unable to apply a partially specified transformation", "except to a fully known pair or transform.",
    "Proceed, and I'll omit the transformation."]
  putGetFlushError 0
  return {}

/-! ## Paths (§961, §962) -/

/-- §961. Transforms the point whose coordinates are the words at `p`. -/
private def Transform.applyAt (t : Transform) (p : Pointer) : Proc Unit := proc do
  let x ← right p
  let y ← right (p + 1)
  setRight p ((← takeScaled x t.txx) + (← takeScaled y t.txy) + t.tx)
  setRight (p + 1) ((← takeScaled x t.tyx) + (← takeScaled y t.tyy) + t.ty)

/-- §962. Transforms a path or a pen. -/
partial def transformPath (p : Pointer) (c : Int32) : Proc Unit := proc do
  let transform ← setUpKnownTransform c
  unstashCurExp p
  if (← curType.get) == penType then
    let pen ← curExp.get
    if (← maxOffset pen) == 0 && transform.tx == 0 && transform.ty == 0 then return
    flushCurExp (← makePath pen)
    curType.set futurePenType
  let first ← curExp.get
  knots transform first first
where
  knots (transform : Transform) (first q : Pointer) : Proc Unit := proc do
    if (← leftType q) != endpoint then transform.applyAt (q + 3)
    transform.applyAt (q + 1)
    if (← rightType q) != endpoint then transform.applyAt (q + 5)
    let next ← link q
    if next != first then knots transform first next

/-! ## Pictures (§963–§965) -/

/-- §965. Shifts `curEdges` by whole pixels. -/
private def shiftEdges (tx ty : Int32) : Proc Unit := proc do
  let h ← curEdges.get
  let left := (← mMin h) + tx
  let right := (← mMax h) + tx
  let bottom := (← nMin h) + ty
  let top := (← nMax h) + ty
  if left <= 0 || right >= 8192 || bottom <= 0 || top >= 8191 || abs tx >= 4096 || abs ty >= 4096 then
    printErr "Too far to shift"
    help #["I can't shift the picture as requested---it would", "make some coordinates too large or too small.",
      "Proceed, and I'll omit the transformation."]
    return ← putGetError
  if tx != 0 then
    if abs ((← mOffset h) - tx - zeroField) >= zeroField then fixOffset h
    setMMin h left
    setMMax h right
    setMOffset h ((← mOffset h) - tx)
    setLastWindowTime h 0
  if ty != 0 then
    setNMin h bottom
    setNMax h top
    setNPos h ((← nPos h) + ty)
    setLastWindowTime h 0

/-- §963. Transforms a picture, if the transformation takes pixels to whole blocks of pixels. -/
def transformEdges (p : Pointer) (c : Int32) : Proc Unit := proc do
  let transform ← setUpKnownTransform c
  unstashCurExp p
  let h ← curExp.get
  curEdges.set h
  if (← link h) == h then return
  let isSwapped := transform.txx == 0 && transform.tyy == 0 && transform.txy % unity == 0 && transform.tyx % unity == 0
  if isSwapped then
    xySwapEdges
    if (← link h) == h then return
  let transform := if isSwapped then { transform with txx := transform.txy, tyy := transform.tyx, txy := 0, tyx := 0 } else transform
  let { txx, txy, tyx, tyy, tx, ty } := transform
  if txy != 0 || tyx != 0 || txx % unity != 0 || tyy % unity != 0 then
    printErr "That transformation is too hard"
    help #["I can apply complicated transformations to paths,", "but I can only do integer operations on pictures.",
      "Proceed, and I'll omit the transformation."]
    return ← putGetError
  -- §964
  if txx == 0 || tyy == 0 then
    tossEdges h
    return ← curExp.set (← newEdges)
  if txx < 0 then xReflectEdges
  if tyy < 0 then yReflectEdges
  if abs txx != unity then xScaleEdges (abs txx / unity)
  if abs tyy != unity then yScaleEdges (abs tyy / unity)
  shiftEdges (roundUnscaled tx) (roundUnscaled ty)

/-! ## Pairs and transforms (§966–§974) -/

/-- §968. Multiplies the number `p` by `t`, and adds `u` times the number `q`, and `delta`. -/
private def bilinear1 (p : Pointer) (t : Scaled) (q : Pointer) (u delta : Scaled) : Proc Unit := proc do
  if t != unity then depMult p t true
  let mut delta := delta
  if u != 0 then
    if (← type q) == knownType then delta := delta + (← takeScaled (← value q) u)
    else
      -- §969
      let kind ← type p
      if kind == knownType then newDep p (← constDependency (← value p))
      else if kind != protoDependentType then
        setDepList p (← pTimesV (← depList p) unity dependentType protoDependentType true)
      setType p protoDependentType
      setDepList p (← pPlusFq (← depList p) u (← depList q) protoDependentType (← type q))
  if (← type p) == knownType then setValue p ((← value p) + delta)
  else
    let first ← depList p
    let r ← constantTerm first
    let constant := (← value r) + delta
    if r != first then setValue r constant
    else
      recycleValue p
      setType p knownType
      setValue p constant
  if ← fixNeeded.get then fixDependencies

/-- §971. Adds `v` times the number `r` to the number `p`, whose dependency list ends at `depFinal`. -/
private def addMultiple (p : Pointer) (v : Scaled) (r : Pointer) : Proc Unit := proc do
  if (← type r) == knownType then
    let last ← depFinal.get
    setValue last ((← value last) + (← takeScaled (← value r) v))
  else
    setDepList p (← pPlusFq (← depList p) v (← depList r) protoDependentType (← type r))
    if ← fixNeeded.get then fixDependencies

/-- §972. Multiplies the known number `p` by the number `t`, and adds `v` times the number `u`, and the number `q` if there is one. -/
private def bilinear2 (p t : Pointer) (v : Scaled) (u q : Pointer) : Proc Unit := proc do
  let old ← value p
  setType p protoDependentType
  newDep p (← constDependency 0)
  if old != 0 then addMultiple p old t
  if v != 0 then addMultiple p v u
  if q != null then addMultiple p unity q
  let last ← depFinal.get
  if (← depList p) == last then
    let constant ← value last
    recycleValue p
    setType p knownType
    setValue p constant

/-- §974. Multiplies the known number `p` by `t`, and adds `v * u` and `delta`. -/
private def bilinear3 (p : Pointer) (t v u delta : Scaled) : Proc Unit := proc do
  let old ← value p
  let product ← if t != unity then takeScaled old t else pure old
  let other ← if u != 0 then takeScaled v u else pure 0
  setValue p (delta + product + other)

/-- §967. Applies a known transformation to parts that are not all known. -/
private def transformUnknown (transform : Transform) (p : Pointer) : Proc Unit := proc do
  let q ← value p
  let { txx, txy, tyx, tyy, tx, ty } := transform
  makeExpCopy p
  let r ← value (← curExp.get)
  if (← curType.get) == transformType then
    bilinear1 (yyPartLoc r) tyy (xyPartLoc q) tyx 0
    bilinear1 (yxPartLoc r) tyy (xxPartLoc q) tyx 0
    bilinear1 (xyPartLoc r) txx (yyPartLoc q) txy 0
    bilinear1 (xxPartLoc r) txx (yxPartLoc q) txy 0
  bilinear1 (yPartLoc r) tyy (xPartLoc q) tyx ty
  bilinear1 (xPartLoc r) txx (yPartLoc q) txy tx

/-- §970. Applies the current expression, a transform that is not known, to known parts. -/
private def applyUnknown (p : Pointer) : Proc Unit := proc do
  let q ← value p
  let transform ← stashCurExp
  let t ← value transform
  makeExpCopy p
  let r ← value (← curExp.get)
  if (← curType.get) == transformType then
    bilinear2 (yyPartLoc r) (yyPartLoc t) (← value (xyPartLoc q)) (yxPartLoc t) null
    bilinear2 (yxPartLoc r) (yyPartLoc t) (← value (xxPartLoc q)) (yxPartLoc t) null
    bilinear2 (xyPartLoc r) (xxPartLoc t) (← value (yyPartLoc q)) (xyPartLoc t) null
    bilinear2 (xxPartLoc r) (xxPartLoc t) (← value (yxPartLoc q)) (xyPartLoc t) null
  bilinear2 (yPartLoc r) (yyPartLoc t) (← value (xPartLoc q)) (yxPartLoc t) (yPartLoc t)
  bilinear2 (xPartLoc r) (xxPartLoc t) (← value (yPartLoc q)) (xyPartLoc t) (xPartLoc t)
  freeCapsule transform

/-- §973. Applies a known transformation to known parts. -/
private def transformKnown (transform : Transform) (p : Pointer) : Proc Unit := proc do
  let q ← value p
  let { txx, txy, tyx, tyy, tx, ty } := transform
  makeExpCopy p
  let r ← value (← curExp.get)
  if (← curType.get) == transformType then
    bilinear3 (yyPartLoc r) tyy (← value (xyPartLoc q)) tyx 0
    bilinear3 (yxPartLoc r) tyy (← value (xxPartLoc q)) tyx 0
    bilinear3 (xyPartLoc r) txx (← value (yyPartLoc q)) txy 0
    bilinear3 (xxPartLoc r) txx (← value (yxPartLoc q)) txy 0
  bilinear3 (yPartLoc r) tyy (← value (xPartLoc q)) tyx ty
  bilinear3 (xPartLoc r) txx (← value (yPartLoc q)) txy tx

/-- §966. Transforms a pair or a transform. -/
def transformBigNode (p : Pointer) (c : Int32) : Proc Unit := proc do
  let q ← value p
  let mut isKnown := true
  for part in downTo (bigNodeSize (← type p) / 2 - 1) 0 do
    if (← type (q + 2 * part)) != knownType then isKnown := false
  if !isKnown then transformUnknown (← setUpKnownTransform c) p
  else if let some transform ← setUpTransform c then transformKnown transform p
  else applyUnknown p

end Mf
