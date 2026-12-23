import Tex.Engine.InputStack

/-!
# Tracing groups, and warnings about groups and conditionals that cross files
-/

namespace Tex.Engine

/-- The names of the types of group, in the order of their codes. -/
private def groupNames : Array String :=
  #["bottom level", "simple", "hbox", "adjusted hbox", "vbox", "vtop", "align", "no align", "output", "math", "disc",
    "insert", "vcenter", "math choice", "semi simple", "math shift", "math left"]

/-- Prints the type and level of the current group, and where it started. -/
def printGroup (isOver : Bool) : Proc Unit := proc do
  let group ← curGroup.get
  print (groupNames.getD group.toNatClampNeg "")
  if group == bottomLevel then return
  print " group (level "
  printInt (← curLevel.get)
  printChar ')'
  let line ← saved (-1)
  if line != 0 then
    print (if isOver then " entered at line " else " at line ")
    printInt line

/-- Traces the start or the end of a group. -/
def groupTrace (isOver : Bool) : Proc Unit := proc do
  beginDiagnostic
  printChar '{'
  print (if isOver then "leaving " else "entering ")
  printGroup isOver
  printChar '}'
  endDiagnostic false

/-- Whether the file or line at index `i` is one that `\tracingnesting` warns about, looking for it on the input stack
from `level` down. -/
private partial def isTracedFile (level i : Int32) : Proc Bool := proc do
  if (← tracingNesting.get) <= 0 then return false
  if (← inputStack.get (8 * level)) == tokenList || (← inputStack.get (8 * level + 1)) > i then
    isTracedFile (level - 1) i
  else return (← inputStack.get (8 * level + 5)) > 17

/-- Completes a warning, which counts as a reason to look at the transcript. -/
private def finishWarning : Proc Unit := proc do
  printLn
  if (← tracingNesting.get) > 1 then showContext
  if (← history.get) == spotless then history.set warningIssued

/-- Replaces `old` by `new` at the top of `stack`, which holds an entry for each open file; returns whether to warn. -/
private partial def replaceTop (stack : Table) (old new : Int32) : Proc Bool := proc do
  saveInput (← inputPtr.get)
  go (← inOpen.get) false
where
  go (i : Int32) (warns : Bool) : Proc Bool := proc do
    if i <= 0 || (← stack.get i) != old then return warns
    stack.set i new
    let isTraced ← isTracedFile (← inputPtr.get) i
    go (i - 1) (warns || isTraced)

/-- Notes that the current group ends, which may have started in another file. -/
def groupWarning : Proc Unit := proc do
  if ← replaceTop grpStack (← curBoundary.get) (← saveIndex (← savePtr.get)) then
    printNl "Warning: end of "
    printGroup true
    print " of a different file"
    finishWarning

/-- Notes that the current conditional ends, which may have started in another file. -/
def ifWarning : Proc Unit := proc do
  let p ← condPtr.get
  if ← replaceTop ifStack p (← link p) then
    printNl "Warning: end of "
    printCmdChr ifTestCmd (← curIf.get)
    printIfLine (← ifLine.get)
    print " of a different file"
    finishWarning

/-- Warns about the groups and conditionals that started in the file that ends, and are not complete. -/
partial def fileWarning : Proc Unit := proc do
  let level ← inOpen.get
  let ptr ← savePtr.get
  let group ← curGroup.get
  let groupLevel ← curLevel.get
  savePtr.set (← curBoundary.get)
  incompleteGroups (← grpStack.get level)
  savePtr.set ptr
  curLevel.set groupLevel
  curGroup.set group
  let condition ← condPtr.get
  let conditionLimit ← ifLimit.get
  let test ← curIf.get
  let line ← ifLine.get
  incompleteConditions (← ifStack.get level)
  condPtr.set condition
  ifLimit.set conditionLimit
  curIf.set test
  ifLine.set line
  finishWarning
where
  incompleteGroups (stop : Int32) : Proc Unit := proc do
    let p ← savePtr.get
    if p != stop then
      curLevel.decr
      printNl "Warning: end of file when "
      printGroup true
      print " is incomplete"
      curGroup.set (← saveLevel p)
      savePtr.set (← saveIndex p)
      incompleteGroups stop
  incompleteConditions (stop : Pointer) : Proc Unit := proc do
    let p ← condPtr.get
    if p != stop then
      printNl "Warning: end of file when "
      printCmdChr ifTestCmd (← curIf.get)
      if (← ifLimit.get) == fiCode then printEsc "else"
      printIfLine (← ifLine.get)
      print " is incomplete"
      ifLine.set (← ifLineField p)
      curIf.set (← subtype p)
      ifLimit.set (← type p)
      condPtr.set (← link p)
      incompleteConditions stop

end Tex.Engine
