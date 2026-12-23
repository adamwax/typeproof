import Tex.Engine.InputStack
import Tex.ETeX.Codes
import Tex.XeTeX.Codes

/-!
# Registers above 255, mark classes above 0, and `\XeTeXinterchartoks`

The names of their fields are in `Tex.ETeX.Codes`. A register's node lasts as long as something refers to it or its value
is not the one that every register has at first. So does that of what `\XeTeXinterchartoks` has for two classes of characters.
-/

namespace Tex.Engine

/-- Returns a new index node below the index node `q`, for the digit or type `i`. -/
private def newIndex (i : Int32) (q : Pointer) : Proc Pointer := proc do
  let p ← getNode indexNodeSize
  setKind p i 0
  setLink p q
  for k in upTo 1 (indexNodeSize - 1) do
    setLink (p + k) null
    setInfo (p + k) null
  return p

/-- Returns a new node for element `n` of type `t`. -/
private def newElement (t n : Int32) : Proc Pointer := proc do
  let size := if t == markVal then markClassNodeSize else if t <= dimenVal then wordNodeSize else pointerNodeSize
  let p ← getNode size
  for k in upTo 1 (size - 1) do
    setRight (p + k) null
    setLeft (p + k) null
  if t <= dimenVal then setSaPtr p n
  else if t <= muVal then
    setSaPtr p zeroGlue
    addGlueRef zeroGlue
  setKind p (16 * t + n % 16) levelOne
  return p

/-- Makes `p` entry `i` of the index node `q`. -/
private def addEntry (q : Pointer) (i : Int32) (p : Pointer) : Proc Unit := proc do
  setSaEntry q i p
  setSaUsed q ((← saUsed q) + 1)

/-- The node of element `n` of type `t`; if there is none, a new one if `create`, and otherwise null. -/
def findSaElement (t n : Int32) (create : Bool) : Proc Pointer := proc do
  let mut q ← saRoot.get t
  if q == null then
    if !create then return null
    q := ← newIndex t null
    saRoot.set t q
  for place in if t == interCharVal then [0x100000, 0x10000, 0x1000, 0x100, 0x10] else [0x1000, 0x100, 0x10] do
    let i := n / place % 16
    let mut p ← saEntry q i
    if p == null then
      if !create then return null
      p := ← newIndex i q
      addEntry q i p
    q := p
  let p ← saEntry q (n % 16)
  if p != null || !create then return p
  let p ← newElement t n
  setLink p q
  addEntry q (n % 16) p
  return p

@[inline] def addSaRef (p : Pointer) : TexM Unit := do setSaRef p ((← saRef p) + 1)

/-- Frees the node `p` of `size` words, and the index nodes above it that have no other entry. -/
partial def removeSaNode (p : Pointer) (size : Int32) : Proc Unit := proc do
  let i := (← saIndex p) % 16
  let q ← link p
  freeNode p size
  if q == null then saRoot.set i null
  else
    setSaEntry q i null
    let used := (← saUsed q) - 1
    setSaUsed q used
    if used == 0 then removeSaNode q indexNodeSize

/-- Drops a reference to a register, and forgets the register if that was the last and its value is the usual one. -/
def deleteSaRef (p : Pointer) : Proc Unit := proc do
  let count := (← saRef p) - 1
  setSaRef p count
  if count != 0 then return
  let index ← saIndex p
  if index < dimenValLimit then
    if (← saInt p) == 0 then removeSaNode p wordNodeSize
  else if index < muValLimit then
    if (← saPtr p) == zeroGlue then
      deleteGlueRef zeroGlue
      removeSaNode p pointerNodeSize
  else if (← saPtr p) == null then removeSaNode p pointerNodeSize

/-- Traces what an assignment or the end of a group did to a register. -/
def showSa (p : Pointer) (what : String) : Proc Unit := proc do
  beginDiagnostic
  printChar '{'
  print what
  printChar ' '
  let t ← saType p
  if t == boxVal then
    printEsc "box"
    printInt (← saNumber p)
  else if t == interCharVal then printChar '?'
  else printCmdChr (if t == tokVal then toksRegisterCmd else registerCmd) p
  printChar '='
  if t == intVal then printInt (← saInt p)
  else if t == dimenVal then
    printScaled (← saInt p)
    print "pt"
  else if t == interCharVal then printChar '?'
  else
    let value ← saPtr p
    if t == glueVal then printSpec value "pt"
    else if t == muVal then printSpec value "mu"
    else if t == boxVal then
      if value == null then print "void"
      else
        depthThreshold.set 0
        breadthMax.set 1
        showNodeList value
    else if value != null then showTokenList (← link value) null 32
  printChar '}'
  endDiagnostic false

/-- Lets go of what the value in a register or a saved value refers to. -/
def saDestroy (p : Pointer) : Proc Unit := proc do
  let index ← saIndex p
  let value ← saPtr p
  if index < muValLimit then deleteGlueRef value
  else if value != null then
    if index < boxValLimit then flushNodeList value else deleteTokenRef value

/-- Gives the registers that `saChain` lists the values from before the group, unless they have got global ones. -/
partial def saRestore : Proc Unit := proc do
  let saved ← saChain.get
  let savedIndex ← saIndex saved
  let p ← saRef saved
  let isWord := (← saIndex p) < dimenValLimit
  if (← saLev p) == levelOne then
    if !isWord then saDestroy saved
    if (← tracingRestores.get) > 0 then showSa p "retaining"
  else
    if isWord then setSaInt p (← if savedIndex < dimenValLimit then saInt saved else pure 0)
    else
      saDestroy p
      setSaPtr p (← saPtr saved)
    setSaLev p (← saLev saved)
    if (← tracingRestores.get) > 0 then showSa p "restoring"
  deleteSaRef p
  let next ← link saved
  saChain.set next
  freeNode saved (if savedIndex < dimenValLimit then wordNodeSize else pointerNodeSize)
  if next != null then saRestore

/-- §411. Where the registers of a type start in `eqtb`. -/
def registerBase (type : Int32) : Pointer :=
  if type == intVal then countBase else if type == dimenVal then scaledBase else if type == glueVal then skipBase
  else if type == muVal then muSkipBase else toksBase

/-- §427. The value of register `n` of a type other than `boxVal`. -/
def registerValue (type n : Int32) : Proc Int32 := proc do
  if n < 256 then return ← equiv (registerBase type + n)
  let p ← findSaElement type n false
  if p == null then return if type == glueVal || type == muVal then zeroGlue else 0
  saValue p

/-- The tokens that `\XeTeXinterchartoks` has under this number, or null. -/
def interCharToks (n : Int32) : Proc Pointer := proc do
  let p ← findSaElement interCharVal n false
  if p == null then return null
  saPtr p

/-- §230. The list in a box register, or null. -/
def fetchBox (n : Int32) : Proc Pointer := proc do
  if n < 256 then return ← box n
  let p ← findSaElement boxVal n false
  if p == null then return null
  saPtr p

/-- §230. Puts `b` into a box register, whose level stays the same. -/
def changeBox (n : Int32) (b : Pointer) : Proc Unit := proc do
  if n < 256 then setBox n b
  else
    let p ← findSaElement boxVal n false
    if p != null then
      setSaPtr p b
      addSaRef p
      deleteSaRef p

end Tex.Engine
