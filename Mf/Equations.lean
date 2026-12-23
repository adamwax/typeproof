import Mf.Edges
import Mf.Paths
import Mf.Pens

/-!
# Linear and nonlinear equations (§585–§623)

A dependency list says that a variable is a linear combination of independent ones. Its terms are in the order of their
serial numbers, the newest variable first, and the constant term is the last. In a list of the type `dependentType` the
coefficients are fractions, and in one of the type `protoDependentType` they are scaled. All lists are in one big ring, where
the constant term of one links to the next dependent variable.
-/

namespace Mf

open Tex

/-- §589. Prints a dependency list, whose type is `t`. -/
partial def printDependency (p : Pointer) (t : Int32) : Proc Unit := terms p
where
  terms (q : Pointer) : Proc Unit := proc do
    let coefficient ← value q
    let x ← info q
    if x == null then
      if coefficient != 0 || q == p then
        if coefficient > 0 && q != p then printChar '+'
        printScaled coefficient
      return
    if coefficient < 0 then printChar '-' else if q != p then printChar '+'
    let size := if t == dependentType then roundFraction (abs coefficient) else abs coefficient
    if size != unity then printScaled size
    if (← type x) != independentType then confusion "dep"
    printVariableName x
    printHalvings ((← value x) % sScale)
    terms (← link q)
  /-- The serial number of a variable also says how often it had to be divided by 2. -/
  printHalvings (n : Int32) : Proc Unit := proc do
    if n > 0 then
      print "*4"
      printHalvings (n - 2)

/-- The constant term of a dependency list. -/
partial def constantTerm (p : Pointer) : Proc Pointer := proc do
  if (← info p) == null then return p else constantTerm (← link p)

/-- §591. The largest absolute value of the coefficients in a dependency list. -/
partial def maxCoef (p : Pointer) : Proc Int32 := go p 0
where
  go (p largest : Int32) : Proc Int32 := proc do
    if (← info p) == null then return largest else go (← link p) (max largest (abs (← value p)))

/-! ## Combining dependency lists (§592–§601) -/

/-- §592. If a coefficient is larger than this, 7/3 as a fraction, the variable has to be divided by 4. -/
abbrev coefBound : Fraction := 0x25555555
/-- §592, §605. The types of independent variables while they are being divided by 4. -/
private abbrev independentNeedingFix : Int32 := 0
private abbrev independentBeingFixed : Int32 := 1

/-- §594. Coefficients smaller than this count as zero. -/
private def threshold (t : Int32) : Int32 := if t == dependentType then 2685 else 8

/-- §595. Notes that `v` is a coefficient of the variable `x`. -/
private def watchCoef (x : Pointer) (v : Int32) : Proc Unit := proc do
  if abs v >= coefBound then
    if ← watchCoefs.get then
      setType x independentNeedingFix
      fixNeeded.set true

/-- §594, §597. A new term with the coefficient `v` for the variable `x`, after the term `r`. -/
private def addTerm (r x : Pointer) (v : Int32) : Proc Pointer := proc do
  let s ← getNode depNodeSize
  setInfo s x
  setValue s v
  setLink r s
  return s

/-- §595, §598. Puts the term `s` after `r` with the new coefficient `v`, or frees it if that is almost zero. Returns the last term. -/
private def keepTerm (r s v least : Int32) : Proc Pointer := proc do
  if abs v < least then
    freeNode s depNodeSize
    return r
  watchCoef (← info s) v
  setValue s v
  setLink r s
  return s

/-- §594, §597. Leaves the constant term `p` with the value `v` at the end of a list whose last term is `r`. -/
private def endList (r p v : Int32) : Proc Pointer := proc do
  setValue p v
  setLink r p
  depFinal.set p
  link (← tempHead)

/-- §594. Adds `f` times the list `q` to the list `p`, whose terms it takes. The lists have the types `tt` and `t`, and `f` is a
fraction unless one of them is `protoDependentType`. -/
partial def pPlusFq (p f q t tt : Int32) : Proc Pointer := proc do go (← tempHead) p q
where
  @[inline] times (type v : Int32) : MfM Int32 := if type == dependentType then takeFraction f v else takeScaled f v
  go (r p q : Pointer) : Proc Pointer := proc do
    let pp ← info p
    let qq ← info q
    if pp == qq then
      if pp == null then return ← endList r p (← slowAdd (← value p) (← times t (← value q)))
      let next ← link p
      let v := (← value p) + (← times tt (← value q))
      go (← keepTerm r p v (threshold t)) next (← link q)
    else if (← value pp) < (← value qq) then
      let v ← times tt (← value q)
      let r ← if abs v > half (threshold t) then do watchCoef qq v; addTerm r qq v else pure r
      go r p (← link q)
    else
      setLink r p
      go p (← link p) q

/-- §597. Adds the list `q` to the list `p`, whose terms it takes. Both have the type `t`. -/
partial def pPlusQ (p q t : Int32) : Proc Pointer := proc do go (← tempHead) p q
where
  go (r p q : Pointer) : Proc Pointer := proc do
    let pp ← info p
    let qq ← info q
    if pp == qq then
      if pp == null then return ← endList r p (← slowAdd (← value p) (← value q))
      let next ← link p
      go (← keepTerm r p ((← value p) + (← value q)) (threshold t)) next (← link q)
    else if (← value pp) < (← value qq) then go (← addTerm r qq (← value q)) p (← link q)
    else
      setLink r p
      go p (← link p) q

/-- §599, §600. Changes all coefficients of a list that will have the type `t`, and returns its constant term. -/
@[specialize] private partial def changeCoefs (change : Int32 → Proc Int32) (t p : Int32) : Proc Pointer := proc do
  go (← tempHead) p
where
  go (r p : Pointer) : Proc Pointer := proc do
    let x ← info p
    if x == null then
      setLink r p
      return p
    let next ← link p
    let w ← change (← value p)
    if abs w <= half (threshold t) then
      freeNode p depNodeSize
      return ← go r next
    if abs w >= coefBound then
      fixNeeded.set true
      setType x independentNeedingFix
    setLink r p
    setValue p w
    go p next

/-- §599. Multiplies a list by `v`, which is scaled or a fraction. Its type changes from `t0` to `t1`. -/
def pTimesV (p v t0 t1 : Int32) (isScaled : Bool) : Proc Pointer := proc do
  let last ← if t0 != t1 || !isScaled then changeCoefs (takeFraction v) t1 p else changeCoefs (takeScaled v) t1 p
  setValue last (← if isScaled then takeScaled (← value last) v else takeFraction (← value last) v)
  link (← tempHead)

/-- §600. Divides a list by the scaled number `v`. Its type changes from `t0` to `t1`. -/
def pOverV (p v t0 t1 : Int32) : Proc Pointer := proc do
  let last ←
    if t0 == t1 then changeCoefs (makeScaled · v) t1 p
    else if abs v < 0x80000 then changeCoefs (makeScaled · (v * 4096)) t1 p
    else changeCoefs (fun coefficient => makeScaled (roundFraction coefficient) v) t1 p
  setValue last (← makeScaled (← value last) v)
  link (← tempHead)

/-- §601. Replaces the variable `x` in the list `p` of type `t` by the list `q` of type `dependentType`. -/
partial def pWithXBecomingQ (p x q t : Int32) : Proc Pointer := proc do
  let head ← tempHead
  setLink head p
  let r ← lastBefore (← value x) head
  let s ← link r
  if (← info s) != x then return p
  setLink r (← link s)
  let v ← value s
  freeNode s depNodeSize
  pPlusFq (← link head) v q t dependentType
where
  lastBefore (serial r : Int32) : Proc Pointer := proc do
    let s ← link r
    if (← value (← info s)) > serial then lastBefore serial s else return r

/-! ## Known and dependent variables (§602–§609) -/

/-- §602 -/
def valTooBig (x : Scaled) : Proc Unit := proc do
  if (← warningCheck.get) > 0 then
    printErr "Value is too large ("
    printScaled x
    printChar ')'
    help #["The equation I just processed has given some variable", "a value of 4096 or more. Continue and I'll try to cope",
      "with that big value; but it might be dangerous.", "(Set warningcheck:=0 to suppress this message.)"]
    error

/-- §603. The dependent variable `p` becomes known, because its list `q` is only a constant term. -/
def makeKnown (p q : Pointer) : Proc Unit := proc do
  let next ← link q
  let previous ← prevDep p
  setPrevDep next previous
  setLink previous next
  let t ← type p
  let v ← value q
  setType p knownType
  setValue p v
  freeNode q depNodeSize
  if abs v >= fractionOne then valTooBig v
  if (← tracingEquations.get) > 0 then
    if ← interesting p then
      beginDiagnostic
      printNl "#### "
      printVariableName p
      printChar '='
      printScaled v
      endDiagnostic false
  if (← curExp.get) == p && (← curType.get) == t then
    curType.set knownType
    curExp.set v
    freeNode p valueNodeSize

/-- §604. Divides the independent variables with large coefficients by 4. -/
partial def fixDependencies : Proc Unit := proc do
  finish (← lists (← link depHead) null)
  fixNeeded.set false
where
  /-- Goes through the lists of the variable `t` and those after it. Returns the list of variables to fix, which is `s` so far. -/
  lists (t s : Pointer) : Proc Pointer := proc do
    if t == depHead then return s
    let (last, s) ← terms (t + 1) s
    let next ← link last
    if last == (← depList t) then makeKnown t last
    lists next s
  /-- §605. Goes through the terms after `r`. Returns the constant one, and the list of variables to fix. -/
  terms (r s : Pointer) : MfM (Pointer × Pointer) := do
    let q ← link r
    let x ← info q
    if x == null then return (q, s)
    let kind ← type x
    if kind > independentBeingFixed then return ← terms q s
    let s ← if kind == independentBeingFixed then pure s else do
      let p ← getAvail
      setLink p s
      setInfo p x
      setType x independentBeingFixed
      pure p
    setValue q ((← value q) / 4)
    if (← value q) != 0 then return ← terms q s
    setLink r (← link q)
    freeNode q depNodeSize
    terms r s
  finish (s : Pointer) : Proc Unit := proc do
    if s != null then
      let next ← link s
      let x ← info s
      freeAvail s
      setType x independentType
      setValue x ((← value x) + 2)
      finish next

/-- §606. Makes `p` the dependency list of `q`. Its constant term is `depFinal`. -/
def newDep (q p : Pointer) : Proc Unit := proc do
  setDepList q p
  setPrevDep q depHead
  let r ← link depHead
  let last ← depFinal.get
  setLink last r
  setPrevDep r last
  setLink depHead q

/-- §607. The dependency list for a constant. -/
def constDependency (v : Scaled) : Proc Pointer := proc do
  let q ← getNode depNodeSize
  depFinal.set q
  setValue q v
  setInfo q null
  return q

/-- §608. The dependency list for the independent variable `p` itself. -/
def singleDependency (p : Pointer) : Proc Pointer := proc do
  let m := (← value p) % sScale
  if m > 28 then return ← constDependency 0
  let q ← getNode depNodeSize
  setValue q (twoToThe (28 - m))
  setInfo q p
  setLink q (← constDependency 0)
  return q

/-- §609 -/
partial def copyDepList (p : Pointer) : Proc Pointer := proc do
  let q ← getNode depNodeSize
  go p q
  return q
where
  go (p q : Pointer) : Proc Unit := proc do
    let x ← info p
    setInfo q x
    setValue q (← value p)
    if x == null then depFinal.set q
    else
      let next ← getNode depNodeSize
      setLink q next
      go (← link p) next

/-! ## Solving linear equations (§610–§616) -/

/-- §611. The term with the largest coefficient of the list `p`. -/
private partial def largestTerm (p : Pointer) : Proc Pointer := proc do go p (← link p)
where
  go (q r : Pointer) : Proc Pointer := proc do
    if (← info r) == null then return q
    go (if abs (← value r) > abs (← value q) then r else q) (← link r)

/-- §612, §616. Changes the terms of a list, or drops those that become almost zero. A term for the variable `x` goes in any case.
Returns the constant term, which stays as it is. -/
@[specialize] private partial def changeTerms (change : Int32 → Proc Int32) (x p : Pointer) : Proc Pointer := proc do
  go (← tempHead) p
where
  go (s r : Pointer) : Proc Pointer := proc do
    let y ← info r
    if y == null then
      setLink s r
      return r
    let next ← link r
    let w ← if y == x then pure 0 else change (← value r)
    if abs w <= half (threshold dependentType) then
      freeNode r depNodeSize
      go s next
    else
      setValue r w
      setLink s r
      go r next

/-- §610. Makes one of the variables in the list `p` of type `t` depend on the others, so that the sum becomes zero. -/
partial def linearEq (p : Pointer) (t : Int32) : Proc Unit := proc do
  let q ← largestTerm p
  let v ← value q
  let x ← info q
  let n := (← value x) % sScale
  let last ← changeTerms (fun coefficient => proc do return -(← makeFraction coefficient v)) x p
  if t == protoDependentType then setValue last (-(← makeScaled (← value last) v))
  else if v != -fractionOne then setValue last (-(← makeFraction (← value last) v))
  let head ← tempHead
  let p ← link head
  if (← tracingEquations.get) > 0 then
    if ← interesting x then
      -- §613
      beginDiagnostic
      printNl "## "
      printVariableName x
      for _ in upTo 1 ((n + 1) / 2) do print "*4"
      printChar '='
      printDependency p dependentType
      endDiagnostic false
  substitute x p depHead
  let p ← if n > 0 then do
      -- §616
      let last ← changeTerms (fun coefficient => proc do
        if n > 30 then return 0 else return coefficient / twoToThe n) null p
      let constant ← value last
      setValue last (if n > 30 then 0 else constant / twoToThe n)
      link head
    else pure p
  -- §615
  if (← info p) == null then
    let v ← value p
    setType x knownType
    setValue x v
    if abs v >= fractionOne then valTooBig v
    freeNode p depNodeSize
    if (← curExp.get) == x && (← curType.get) == independentType then
      curExp.set v
      curType.set knownType
      freeNode x valueNodeSize
  else
    setType x dependentType
    depFinal.set last
    newDep x p
    if (← curExp.get) == x && (← curType.get) == independentType then curType.set dependentType
  if ← fixNeeded.get then fixDependencies
where
  /-- §614. Replaces `x` by the list `p` in all dependency lists after the constant term `previous`. -/
  substitute (x p previous : Pointer) : Proc Unit := proc do
    let r ← link previous
    if r == depHead then return
    let q ← pWithXBecomingQ (← depList r) x p (← type r)
    if (← info q) == null then
      makeKnown r q
      substitute x p previous
    else
      setDepList r q
      substitute x p (← constantTerm q)

/-! ## Rings of unknown variables (§618–§623) -/

/-- §619. A new capsule in the ring of the unknown variable `p`. -/
def newRingEntry (p : Pointer) : Proc Pointer := proc do
  let q ← getNode valueNodeSize
  setKind q (← type p) capsuleName
  let next ← value p
  setValue q (if next == null then p else next)
  setValue p q
  return q

/-- §620. Takes `p` out of its ring. -/
partial def ringDelete (p : Pointer) : Proc Unit := proc do
  let q ← value p
  if q != null && q != p then setValue (← lastBefore q) q
where
  lastBefore (q : Pointer) : Proc Pointer := proc do
    let next ← value q
    if next == p then return q else lastBefore next

/-- §621. Gives the value `v` to all variables in the ring of `p`. The capsule `p` itself becomes vacuous if it will be freed. -/
partial def nonlinearEq (v : Int32) (p : Pointer) (isFreed : Bool) : Proc Unit := proc do
  let t := (← type p) - unknownTag
  let q ← value p
  if isFreed then setType p vacuousType
  go t q (if isFreed then p else q)
where
  go (t q stop : Int32) : Proc Unit := proc do
    let next ← value q
    setType q t
    if t == stringType then addStrRef v
    else if t == penType then addPenRef v
    setValue q (← if t == pathType then copyPath v else if t == pictureType then copyEdges v else pure v)
    if next != stop then go t next stop

/-- §623 -/
def exclaimRedundant : Proc Unit := proc do
  printErr "Redundant equation"
  help #["I already knew that this equation was true.", "But perhaps no harm has been done; let's continue."]
  putGetError

/-- §622. Joins the rings of `p` and `q`, which have the same type. -/
partial def ringMerge (p q : Pointer) : Proc Unit := proc do
  if ← isInRing (← value p) then exclaimRedundant
  else
    let r ← value p
    setValue p (← value q)
    setValue q r
where
  isInRing (r : Pointer) : Proc Bool := proc do
    if r == p then return false
    if r == q then return true
    isInRing (← value r)

end Mf
