import Mf.FontMetrics

/-!
# Starting values

A job starts with every cell zero, so only what differs from that is set here.
-/

namespace Mf

open Tex

/-- §21. Gives the variables that a base does not save their first values. -/
def initializeVariables : Proc Unit := proc do
  interaction.set errorStopMode
  deletionsAllowed.set true
  watchCoefs.set true
  for p in upTo 1 (← hashEnd) do setEqType p tagTokenCmd
  bc.set 255
  let undefined ← undefinedLabel
  bchLabel.set undefined
  labelLoc.set 0 (-1)
  for k in upTo 0 255 do skipTable.set k undefined
  for k in upTo 1 headerSize do headerByte.set k (-1)

/-- §176. Makes the first free nodes. -/
private def initializeMemory : Proc Unit := proc do
  let first := loMemStatMax + 1
  let last := first + 1000
  rover.set first
  setLink first emptyFlag
  setNodeSize first 1000
  setLlink first first
  setRlink first first
  loMemMax.set last
  let top ← config (·.memTop)
  let hiMin ← hiMemStatMin
  memEnd.set top
  hiMemMin.set hiMin
  varUsed.set (first - memMin)
  dynUsed.set (top + 1 - hiMin)

/-- §1210. Sets up the tables that INIMF starts from and other jobs find in their base. -/
def initializeTables : Proc Unit := proc do
  makePermanentStrings
  boundaryChar.set (-unity)
  initializeMemory
  initializeSymbols
  setInfo (← sentinel) maxHalfword
  setAttrLoc endAttr ((← hashEnd) + 1)
  initializeNullPen
  setLink depHead depHead
  setPrevDep depHead depHead
  setNameType badVardef rootName
  setLink badVardef (← frozenBadVardef)
  setNameType tempVal capsuleName
  setValue infVal fractionFour
  baseIdent.set (← stringNumber " (INIMF)")

end Mf
