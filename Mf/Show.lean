import Mf.Expressions

/-!
# The commands that show something (§1037–§1051)
-/

namespace Mf

open Tex

/-- Does `x` for each part of a list with commas. -/
@[specialize] private partial def eachPart (x : Proc Unit) : Proc Unit := proc do
  x
  if (← curCmd.get) == commaCmd then eachPart x

/-- §1040. Does `show`. -/
private def showExpression : Proc Unit := proc do
  getXNext
  scanExpression
  printNl ">> "
  printExp null 2
  flushCurExp 0

/-- §1041, §1042. Shows the meaning of the current token. -/
private def displayToken : Proc Unit := proc do
  printNl "> "
  let x ← curSym.get
  let cmd ← curCmd.get
  let mod ← curMod.get
  if x != 0 then
    slowPrint (← text x)
    printChar '='
    if (← eqType x) >= outerTag then print "(outer) "
    printCmdMod cmd mod
    if cmd == definedMacroCmd then
      printLn
      showMacro mod null 100000
  else if cmd == numericTokenCmd then printScaled mod
  else if cmd == capsuleTokenCmd then
    printChar '('
    printExp mod 0
    printChar ')'
  else
    printChar '"'
    slowPrint mod
    printChar '"'
    deleteStrRef mod

/-- §1044. Does `showtoken`. -/
private def showToken : Proc Unit := proc do
  getNext
  displayToken
  getXNext

/-- §1045. Does `showstats`. -/
private def showStats : Proc Unit := proc do
  printNl "Memory usage "
  printInt (← varUsed.get)
  printChar '&'
  printInt (← dynUsed.get)
  print " ("
  printInt ((← hiMemMin.get) - (← loMemMax.get) - 1)
  print " still untouched)"
  printLn
  printNl "String usage "
  let strings ← initStrPtr.get
  printInt ((← strPtr.get) - strings)
  printChar '&'
  printInt ((← poolPtr.get) - (← initPoolPtr.get))
  print " ("
  printInt (strings + (← config (·.maxStrings)) - (← maxStrPtr.get))
  printChar '&'
  printInt ((← poolSize) - (← maxPoolPtr.get))
  print " still untouched)"
  printLn
  getXNext

/-- §1046–§1048. Shows the variable `p` and all that is below it. -/
private partial def displayVariable (p : Pointer) : Proc Unit := proc do
  let t ← type p
  if t == structuredType then
    attributes (← attrHead p)
    subscripts (← subscrHead p)
  else if t >= unsuffixedMacroType then
    printNl ""
    printVariableName p
    if t > unsuffixedMacroType then print "@#"
    print "=macro:"
    let room := (← config (·.maxPrintLine)) - (← fileOffset.get)
    showMacro (← value p) null (if room <= 20 then 5 else room - 15)
  else if t != undefinedType then
    printNl ""
    printVariableName p
    printChar '='
    printExp p 0
where
  attributes (q : Pointer) : Proc Unit := proc do
    displayVariable q
    let next ← link q
    if next != endAttr then attributes next
  subscripts (q : Pointer) : Proc Unit := proc do
    if (← nameType q) == subscrName then
      displayVariable q
      subscripts (← link q)

/-- §1049. Does `showvariable`. -/
private def showVariable : Proc Unit := proc do
  getNext
  let x ← curSym.get
  let mod ← curMod.get
  if x > 0 && x <= (← hashEnd) && (← curCmd.get) == tagTokenCmd && mod != null then displayVariable mod else displayToken
  getXNext

/-- §1050. Does `showdependencies`. -/
private partial def showDependencies : Proc Unit := proc do
  dependencies (← link depHead)
  getXNext
where
  dependencies (p : Pointer) : Proc Unit := proc do
    if p == depHead then return
    let list ← depList p
    if ← interesting p then
      let t ← type p
      printNl ""
      printVariableName p
      print (if t == dependentType then "=" else " = ")
      printDependency list t
    dependencies (← link (← constantTerm list))

/-- §1051 -/
def doShowWhatever : Proc Unit := proc do
  let code ← curMod.get
  if code == showTokenCode then eachPart showToken
  else if code == showStatsCode then showStats
  else if code == showCode then eachPart showExpression
  else if code == showVarCode then eachPart showVariable
  else showDependencies
  if (← showStopping.get) > 0 then
    printErr "OK"
    if (← interaction.get) < errorStopMode then
      help #[]
      errorCount.decr
    else help #["This isn't an error message; I'm just showing something."]
    if (← curCmd.get) == semicolonCmd then error else putGetError

end Mf
