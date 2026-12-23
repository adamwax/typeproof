import Tex.ETeX.SparseArrays

/-!
# The marks of each class

`curMark` has the five current marks of class 0. Those of any other class are the entries of its node in the sparse
array, which is there as long as one of them is.
-/

namespace Tex.Engine

/-- Mark number `i` of the class whose node is `q`, or of class 0 if that is null. -/
private def markOf (q : Pointer) (i : Int32) : Proc Pointer := proc do
  if q == null then curMark.get i else saEntry q i
private def setMarkOf (q : Pointer) (i : Int32) (mark : Pointer) : Proc Unit := proc do
  if q == null then curMark.set i mark else setSaEntry q i mark

/-- Makes `mark` mark number `i` of a class, in place of the one before, if there was one. -/
private def replaceMark (q : Pointer) (i : Int32) (mark : Pointer) : Proc Unit := proc do
  if mark != null then addTokenRef mark
  let previous ← markOf q i
  if previous != null then deleteTokenRef previous
  setMarkOf q i mark

/-- The node for the class of the mark at node `p`. -/
private def classNode (p : Pointer) : Proc Pointer := proc do
  let c ← markClass p
  if c == 0 then return null else findSaElement markVal c true

/-- §979. Notes that the mark at node `p` is in the part that `\vsplit` takes. -/
def noteSplitMark (p : Pointer) : Proc Unit := proc do
  let q ← classNode p
  let mark ← markPtr p
  if (← markOf q splitFirstMarkCode) == null then replaceMark q splitFirstMarkCode mark
  replaceMark q splitBotMarkCode mark

/-- §1016. Notes that the mark at node `p` is on the page. -/
def noteMark (p : Pointer) : Proc Unit := proc do
  let q ← classNode p
  let mark ← markPtr p
  if (← markOf q firstMarkCode) == null then replaceMark q firstMarkCode mark
  replaceMark q botMarkCode mark

/-- Does `change` to the marks of every class above 0, whose nodes are `level` levels above `q`, and frees the classes
that have none left. Returns whether `q` was freed. -/
private partial def changeMarks (change : Pointer → TexM Unit) (level : Nat) (q : Pointer) : Proc Bool := proc do
  match level with
  | 0 =>
    change q
    if (← markOf q botMarkCode) != null || (← markOf q splitBotMarkCode) != null then return false
    freeNode q markClassNodeSize
  | level + 1 =>
    for i in upTo 0 15 do
      let p ← saEntry q i
      if p != null then
        if ← changeMarks change level p then
          setSaEntry q i null
          setSaUsed q ((← saUsed q) - 1)
    if (← saUsed q) != 0 then return false
    freeNode q indexNodeSize
  return true

private def forAllClasses (change : Pointer → TexM Unit) : Proc Unit := proc do
  change null
  let root ← saRoot.get markVal
  if root != null then
    if ← changeMarks change 4 root then saRoot.set markVal null

/-- §977. Forgets the marks of the last `\vsplit`. -/
def forgetSplitMarks : Proc Unit := forAllClasses fun q => do
  replaceMark q splitFirstMarkCode null
  replaceMark q splitBotMarkCode null

/-- §1012. Makes the last mark on the page before the top mark of the new page. In a class above 0, an empty one counts
as none, so that the class can disappear. -/
def startPageMarks : Proc Unit := forAllClasses fun q => do
  let bottom ← markOf q botMarkCode
  if bottom != null then
    replaceMark q firstMarkCode null
    if q != null && (← link bottom) == null then
      replaceMark q topMarkCode null
      replaceMark q botMarkCode null
    else replaceMark q topMarkCode bottom

/-- §1012. Makes the top mark of a page the first as well if there is no other. -/
def endPageMarks : Proc Unit := forAllClasses fun q => do
  let top ← markOf q topMarkCode
  if top != null && (← markOf q firstMarkCode) == null then replaceMark q firstMarkCode top

/-- §1335. Forgets all marks. -/
def forgetMarks : Proc Unit := forAllClasses fun q => do
  for i in upTo topMarkCode splitBotMarkCode do replaceMark q i null

end Tex.Engine
