import Mf.Primitives

/-!
# Tokens and variables (§214–§216, §226–§254)

A variable is a tree: the root belongs to a symbolic token, and a structured variable has a list of attributes, which starts
with `[]`, and a list of subscripts. Both lists are in order, and the first attribute follows the last subscript.
-/

namespace Mf

open Tex

/-! ## Token lists (§215, §216, §226, §227) -/

/-- §215. A numeric token. -/
def newNumTok (v : Scaled) : Proc Pointer := proc do
  let p ← getNode tokenNodeSize
  setValue p v
  setKind p knownType tokenName
  return p

/-- §216. Frees a list of tokens. -/
partial def flushTokenList (p : Pointer) : Proc Unit := proc do
  if p == null then return
  let q ← link p
  if p >= (← hiMemMin.get) then freeAvail p
  else
    let t ← type p
    if t == stringType then deleteStrRef (← value p)
    else if t > independentType || t < vacuousType then confusion "token"
    else if t != vacuousType && t != booleanType && t != knownType then recycleValue p
    freeNode p tokenNodeSize
  flushTokenList q

/-- §226 -/
@[inline] def addMacRef (p : Pointer) : MfM Unit := do setRefCount p ((← refCount p) + 1)
/-- §226. Forgets one of the references to the macro `p`. -/
def deleteMacRef (p : Pointer) : Proc Unit := proc do
  let count ← refCount p
  if count == null then flushTokenList p else setRefCount p (count - 1)

/-- §227. Prints the macro `p`, up to about `limit` characters. The token `q` is the next one that will be read. -/
partial def showMacro (p q : Pointer) (limit : Int32) : Proc Unit := proc do parameters (← link p) limit
where
  parameters (p : Pointer) (limit : Int32) : Proc Unit := proc do
    let kind ← info p
    if kind > textMacro then
      let r ← link p
      setLink p null
      showTokenList p null limit 0
      setLink p r
      if limit > 0 then parameters r (limit - (← tally.get))
    else
      tally.set 0
      if kind == generalMacro then print "->"
      else if kind <= tertiaryMacro then
        printChar '<'
        printCmdMod paramTypeCmd kind
        print ">->"
      else print <|
        if kind == exprMacro then "<expr>->" else if kind == ofMacro then "<expr>of<primary>->"
        else if kind == suffixMacro then "<suffix>->" else "<text>->"
      showTokenList (← link p) q (limit - (← tally.get)) 0

/-! ## Making variables (§232–§234) -/

/-- §585. Makes `p` a new independent variable. -/
def newIndep (p : Pointer) : Proc Unit := proc do
  let serial ← serialNo.get
  if serial > elGordo - sScale then overflow "independent variables" (serial / sScale)
  setType p independentType
  serialNo.set (serial + sScale)
  setValue p (serial + sScale)

/-- §231 -/
@[inline] def bigNodeSize (type : Int32) : Int32 := if type == transformType then transformNodeSize else pairNodeSize

/-- §232. Gives the pair or transform `p` a node of new independent variables. -/
def initBigNode (p : Pointer) : Proc Unit := proc do
  let size := bigNodeSize (← type p)
  let q ← getNode size
  for k in downTo (size / 2 - 1) 0 do
    let part := q + 2 * k
    newIndep part
    setNameType part (xPartName + k)
    setLink part null
  setLink q p
  setValue p q

/-- §233. A capsule for the identity transformation. -/
def idTransform : Proc Pointer := proc do
  let p ← getNode valueNodeSize
  setKind p transformType capsuleName
  setValue p null
  initBigNode p
  let q ← value p
  for k in upTo 0 (transformNodeSize / 2 - 1) do
    setType (q + 2 * k) knownType
    setValue (q + 2 * k) 0
  setValue (xxPartLoc q) unity
  setValue (yyPartLoc q) unity
  return p

/-- §234. Makes the symbolic token `x` the root of a variable that is undefined so far. -/
def newRoot (x : Pointer) : Proc Unit := proc do
  let p ← getNode valueNodeSize
  setKind p undefinedType rootName
  setLink p x
  setEquiv x p

/-! ## Names of variables (§235–§238) -/

/-- §234. The attribute that ends the list of subscripts in which `p` is. -/
private partial def nextAttribute (p : Pointer) : Proc Pointer := proc do
  if (← nameType p) == attrName then return p else nextAttribute (← link p)

/-- §237. The names of the parts of a pair or a transform. -/
private def partNames : Array String := #["xpart ", "ypart ", "xxpart ", "xypart ", "yxpart ", "yypart "]

/-- §230. The pair or transform to which its part `p` belongs. -/
@[inline] def wholeOf (p : Pointer) : MfM Pointer := do link (p - 2 * ((← nameType p) - xPartName))

/-- §235. Prints the name of a variable. -/
partial def printVariableName (p : Pointer) : Proc Unit := proc do
  let kind ← nameType p
  if kind >= capsuleName then
    print "%CAPSULE"
    printInt (p - null)
  else if kind >= xPartName then
    print (partNames.getD (kind - xPartName).toNatClampNeg "")
    printVariableName (← wholeOf p)
  else ascend p null
where
  /-- §236. Puts the name of `p` in front of the suffix `q`. -/
  ascend (p q : Pointer) : Proc Unit := proc do
    let kind ← nameType p
    if kind == structuredRootName then ascend (← parent (← link p)) q
    else if kind == subscrName then
      let r ← newNumTok (← subscript p)
      setLink r q
      ascend (← parent (← nextAttribute p)) r
    else if kind == attrName then ascend (← parent p) (← symbol (← attrLoc p) q)
    else
      let r ← symbol (← link p) q
      if kind == savedRootName then print "(SAVED)"
      showTokenList r null elGordo (← tally.get)
      flushTokenList r
  symbol (x q : Pointer) : Proc Pointer := proc do
    let r ← getAvail
    setInfo r x
    setLink r q
    return r

/-- §238. Whether traces tell about `p`: only with `tracingcapsules` if it is in a capsule. -/
def interesting (p : Pointer) : Proc Bool := proc do
  if (← tracingCapsules.get) > 0 then return true
  let kind ← nameType p
  if kind >= xPartName && kind != capsuleName then return (← nameType (← wholeOf p)) != capsuleName
  return kind != capsuleName

/-! ## Finding variables (§239–§245) -/

/-- The node of a list from `q` on whose link is `p`. -/
private partial def nodeBefore (p q : Pointer) : Proc Pointer := proc do
  let next ← link q
  if next == p then return q else nodeBefore p next

/-- §239. Puts a structured variable in the place of `p`, which becomes its first attribute, and returns it. -/
def newStructure (p : Pointer) : Proc Pointer := proc do
  let kind ← nameType p
  let r ← if kind == rootName then root else if kind == subscrName then subscriptNode else attributeNode
  setLink r (← link p)
  setKind r structuredType kind
  setAttrHead r p
  setNameType p structuredRootName
  let q ← getNode attrNodeSize
  setLink p q
  setSubscrHead r q
  setParent q r
  setKind q undefinedType attrName
  setLink q endAttr
  setAttrLoc q collectiveSubscript
  return r
where
  root : Proc Pointer := proc do
    let r ← getNode valueNodeSize
    setEquiv (← link p) r
    return r
  /-- §240 -/
  subscriptNode : Proc Pointer := proc do
    let q ← nodeBefore p (subscrHeadLoc (← parent (← nextAttribute p)))
    let r ← getNode subscrNodeSize
    setLink q r
    setSubscript r (← subscript p)
    return r
  /-- §241 -/
  attributeNode : Proc Pointer := proc do
    if (← nameType p) != attrName then confusion "struct"
    let owner ← parent p
    let q ← nodeBefore p (← attrHead owner)
    let r ← getNode attrNodeSize
    setLink q r
    copyWord (r + 2) (p + 2)
    if (← attrLoc p) == collectiveSubscript then setLink (← nodeBefore p (subscrHeadLoc owner)) r
    return r

/-- §245. The attribute `n` of a structured variable. A new one is undefined. -/
private partial def attributeOf (p n : Pointer) : Proc Pointer := proc do search (← attrHead p)
where
  search (r : Pointer) : Proc Pointer := proc do
    let s ← link r
    let found ← attrLoc s
    if found < n then return ← search s
    if found == n then return s
    let q ← getNode attrNodeSize
    setLink r q
    setLink q s
    setAttrLoc q n
    setKind q undefinedType attrName
    setParent q p
    return q

/-- §244. The element of a structured variable with subscript `n`. A new one is undefined. -/
private partial def elementOf (p : Pointer) (n : Scaled) : Proc Pointer := proc do
  search (← link (← attrHead p)) (subscrHeadLoc p)
where
  search (last r : Pointer) : Proc Pointer := proc do
    let s ← link r
    let found ← if s == last then pure elGordo else subscript s
    if found < n then return ← search last s
    if found == n then return s
    let q ← getNode subscrNodeSize
    setLink r q
    setLink q s
    setSubscript q n
    setKind q undefinedType subscrName
    return q

/-- §242. The variable whose name is the token list `t`, or null if a part of the name is a macro. A variable that is new
becomes undefined, or gets the type of all variables with other subscripts in the same places. -/
partial def findVariable (t : Pointer) : Proc Pointer := proc do
  let x ← info t
  if (← eqType x) % outerTag != tagTokenCmd then return null
  if (← equiv x) == null then newRoot x
  let p ← equiv x
  descend (← link t) p p
where
  /-- Goes from `p` to its part `t`. In `pp`, all subscripts so far are `[]`. -/
  descend (t p pp : Pointer) : Proc Pointer := proc do
    let kind ← type pp
    if kind > structuredType then return null
    if t == null then return ← finish p pp
    let whole ← if kind == structuredType then pure pp else newStructure pp
    let p := if p == pp then whole else p
    let p ← if (← type p) == structuredType then pure p else newStructure p
    if t < (← hiMemMin.get) then
      descend (← link t) (← elementOf p (← value t)) (← link (← attrHead whole))
    else
      let n ← info t
      let part ← attributeOf whole n
      descend (← link t) (← if p == whole then pure part else attributeOf p n) part
  finish (p pp : Pointer) : Proc Pointer := proc do
    let p ← if (← type p) == structuredType then attrHead p else pure p
    if (← type p) == undefinedType then
      let pp ← if (← type pp) == structuredType then attrHead pp else pure pp
      if (← type pp) == undefinedType then
        setType pp numericType
        setValue pp null
      setType p (← type pp)
      setValue p null
    return p

/-! ## Forgetting variables (§246–§249) -/

/-- §247. Makes `p` undefined, and frees everything below it. -/
partial def flushBelowVariable (p : Pointer) : Proc Unit := proc do
  if (← type p) != structuredType then return ← recycleValue p
  subscripts (← subscrHead p)
  let r ← attrHead p
  let q ← link r
  recycleValue r
  freeNode r (if (← nameType p) <= savedRootName then valueNodeSize else subscrNodeSize)
  attributes q
  setType p undefinedType
where
  subscripts (q : Pointer) : Proc Unit := proc do
    if (← nameType q) == subscrName then
      flushBelowVariable q
      let next ← link q
      freeNode q subscrNodeSize
      subscripts next
  attributes (q : Pointer) : Proc Unit := proc do
    flushBelowVariable q
    let next ← link q
    freeNode q attrNodeSize
    if next != endAttr then attributes next

/-- §246. Makes the part `t` of the variable `p` undefined, for every subscript where `t` has `[]`. -/
partial def flushVariable (p t : Pointer) (discardSuffixes : Bool) : Proc Unit := proc do
  if t == null then
    if discardSuffixes then return ← flushBelowVariable p
    return ← recycleValue (← if (← type p) == structuredType then attrHead p else pure p)
  if (← type p) != structuredType then return
  let n ← info t
  let t ← link t
  if n == collectiveSubscript then subscripts t (subscrHeadLoc p)
  let a ← attributeFrom n (← link (← attrHead p))
  if (← attrLoc a) == n then flushVariable a t discardSuffixes
where
  subscripts (t r : Pointer) : Proc Unit := proc do
    let q ← link r
    if (← nameType q) == subscrName then
      flushVariable q t discardSuffixes
      if t == null && (← type q) != structuredType then
        setLink r (← link q)
        freeNode q subscrNodeSize
        subscripts t r
      else subscripts t q
  attributeFrom (n p : Pointer) : Proc Pointer := proc do
    if (← attrLoc p) >= n then return p else attributeFrom n (← link p)

/-- §248. The type of a variable that has lost its value. -/
def undType (p : Pointer) : Proc Int32 := proc do
  let t ← type p
  return if t <= vacuousType then undefinedType
    else if t == booleanType || t == unknownBooleanType then unknownBooleanType
    else if t == stringType || t == unknownStringType then unknownStringType
    else if t == penType || t == unknownPenType || t == futurePenType then unknownPenType
    else if t == pathType || t == unknownPathType then unknownPathType
    else if t == pictureType || t == unknownPictureType then unknownPictureType
    else if t == transformType || t == pairType then t
    else numericType

/-- §249. Takes the meaning of the symbolic token `p` away. If it is `saving`, a variable stays in memory. -/
def clearSymbol (p : Pointer) (saving : Bool) : Proc Unit := proc do
  let q ← equiv p
  let cmd := (← eqType p) % outerTag
  if cmd == tagTokenCmd then
    if q != null then
      if saving then setNameType q savedRootName
      else
        flushBelowVariable q
        freeNode q valueNodeSize
  else if !saving && isMacroCmd cmd then deleteMacRef q
  copyEqtb p (← frozenUndefined)

/-! ## Saving and restoring meanings (§250–§254) -/

/-- §250. Marks the beginning of a group, or of a `for` loop's or macro's own save level. -/
def saveBoundaryItem : Proc Pointer := proc do
  let p ← getAvail
  setInfo p 0
  setLink p (← savePtr.get)
  savePtr.set p
  return p

/-- A new item on the save stack for `what`. -/
private def saveItem (what : Int32) : Proc Pointer := proc do
  let p ← getNode saveNodeSize
  setInfo p what
  setLink p (← savePtr.get)
  savePtr.set p
  return p

/-- §252. Makes the symbolic token `q` like new until the group ends. -/
def saveVariable (q : Pointer) : Proc Unit := proc do
  let isInGroup := (← savePtr.get) != null
  if isInGroup then
    let p ← saveItem q
    setRight (p + 1) (← equiv q)
    setLeft (p + 1) (← eqType q)
  clearSymbol q isInGroup

/-- §253. Makes sure that the internal quantity `q` gets its present value back when the group ends. -/
def saveInternal (q : Int32) : Proc Unit := proc do
  if (← savePtr.get) != null then setValue (← saveItem ((← hashEnd) + q)) (← internals.get q)

/-- §254. Restores what was saved since the group began. -/
partial def unsave : Proc Unit := proc do
  let p ← savePtr.get
  let q ← info p
  savePtr.set (← link p)
  if q == 0 then return ← freeAvail p
  let last ← hashEnd
  if q > last then
    if (← tracingRestores.get) > 0 then
      beginDiagnostic
      printNl "{restoring "
      slowPrint (← intNames.get (q - last))
      printChar '='
      printScaled (← value p)
      printChar '}'
      endDiagnostic false
    internals.set (q - last) (← value p)
  else
    if (← tracingRestores.get) > 0 then
      beginDiagnostic
      printNl "{restoring "
      slowPrint (← text q)
      printChar '}'
      endDiagnostic false
    clearSymbol q false
    setEquiv q (← right (p + 1))
    setEqType q (← left (p + 1))
    if (← eqType q) % outerTag == tagTokenCmd && (← equiv q) != null then setNameType (← equiv q) rootName
  freeNode p saveNodeSize
  unsave

end Mf
