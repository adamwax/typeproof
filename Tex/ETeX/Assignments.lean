import Tex.Engine.Equivalents

/-!
# Assignments to registers above 255 (§277–§279)
-/

namespace Tex.Engine

/-- Saves the value of the register `p` for the end of the group. A saved `\count` or `\dimen` that is 0 takes no word for
its value, and is marked by an impossible `saIndex`. -/
private def saSave (p : Pointer) : Proc Unit := proc do
  let level ← curLevel.get
  if level != (← saLevel.get) then
    checkFullSaveStack
    let k ← savePtr.get
    setSave k restoreSa (← saLevel.get) (← saChain.get)
    savePtr.set (k + 1)
    saChain.set null
    saLevel.set level
  let index ← saIndex p
  let isWord := index < dimenValLimit
  let isZero ← if isWord then pure ((← saInt p) == 0) else pure false
  let q ← getNode (if isWord && !isZero then wordNodeSize else pointerNodeSize)
  if isWord && !isZero then setSaInt q (← saInt p)
  setSaPtr q (← if isWord then pure null else saPtr p)
  setSaRef q p
  setKind q (if isZero then tokValLimit else index) (← saLev p)
  setLink q (← saChain.get)
  saChain.set q
  addSaRef p

/-- Gives the register `p` a new value, until the end of the group unless `isGlobal`. A pointer comes with a reference. -/
def assignElement (isGlobal : Bool) (p : Pointer) (value : Int32) : Proc Unit := proc do
  addSaRef p
  let isWord := (← saIndex p) < dimenValLimit
  let level ← curLevel.get
  if !isGlobal && (← saValue p) == value then
    trace "reassigning"
    if !isWord then saDestroy p
  else
    trace (if isGlobal then "globally changing" else "changing")
    if !isGlobal && (← saLev p) != level then saSave p else if !isWord then saDestroy p
    setSaLev p (if isGlobal then levelOne else level)
    if isWord then setSaInt p value else setSaPtr p value
    trace "into"
  deleteSaRef p
where
  @[inline] trace (what : String) : TexM Unit := do
    if (← tracingAssigns.get) > 0 then showSa p what

/-- §1214. Gives an entry of `eqtb` a new type and value. -/
@[inline] def define (isGlobal : Bool) (p : Pointer) (type value : Int32) : TexM Unit :=
  if isGlobal then geqDefine p type value else eqDefine p type value
/-- §1214. Gives an integer or a dimension in `eqtb` a new value. -/
@[inline] def wordDefine (isGlobal : Bool) (p : Pointer) (value : Int32) : TexM Unit :=
  if isGlobal then geqWordDefine p value else eqWordDefine p value

/-- Where a register or parameter is. -/
structure Place where
  loc : Pointer
  /-- Whether `loc` is an element of a sparse array and not an entry of `eqtb`. -/
  isElement : Bool := false

namespace Place

/-- The place of register `n` of a type other than `boxVal`. -/
def ofRegister (type n : Int32) : TexM Place := do
  if n < 256 then return { loc := registerBase type + n }
  return { loc := ← findSaElement type n true, isElement := true }

def get (place : Place) : Proc Int32 := proc do
  if place.isElement then saValue place.loc else equiv place.loc

def define (isGlobal : Bool) (place : Place) (type value : Int32) : Proc Unit := proc do
  if place.isElement then assignElement isGlobal place.loc value else Engine.define isGlobal place.loc type value

def wordDefine (isGlobal : Bool) (place : Place) (value : Int32) : Proc Unit := proc do
  if place.isElement then assignElement isGlobal place.loc value else Engine.wordDefine isGlobal place.loc value

end Place

/-- §1077. Puts the box `b` into box register `n`. -/
def defineBox (isGlobal : Bool) (n : Int32) (b : Pointer) : Proc Unit := proc do
  if n < 256 then define isGlobal (boxBase + n) boxRefCmd b
  else assignElement isGlobal (← findSaElement boxVal n true) b

end Tex.Engine
