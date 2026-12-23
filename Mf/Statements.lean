import Mf.Pictures
import Mf.Show

/-!
# Statements (§989–§994, §1013–§1036, §1076–§1086)
-/

namespace Mf

open Tex

/-! ## Declarations (§1015, §1016) -/

/-- §991, §1016. Skips tokens up to one whose command is at least `limit`. -/
private partial def skipJunk (limit : Int32) : Proc Unit := proc do
  scannerStatus.set flushing
  go
  scannerStatus.set normal
where
  go : Proc Unit := proc do
    getNext
    let cmd ← curCmd.get
    if cmd == stringTokenCmd then deleteStrRef (← curMod.get)
    if cmd < limit then go

/-- §1015. Declares variables of the type `t`. -/
private partial def declareVariables (t : Int32) : Proc Unit := proc do
  let p ← scanDeclaredVariable
  flushVariable (← equiv (← info p)) (← link p) false
  let q ← findVariable p
  if q != null then
    setType q t
    setValue q null
  else
    printErr "Declared variable conflicts with previous vardef"
    help #["You can't use, e.g., `numeric foo[]' after `vardef foo'.", "Proceed, and I'll ignore the illegal redeclaration."]
    putGetError
  flushList p
  if (← curCmd.get) < commaCmd then
    -- §1016
    printErr "Illegal suffix of declared variable will be flushed"
    help #["Variables in declarations must consist entirely of", "names and collective subscripts, e.g., `x[]a'.",
      if (← curCmd.get) == numericTokenCmd then "Explicit subscripts like `x15a' aren't permitted."
        else "Are you trying to use a reserved word in a variable name?",
      "I'm going to discard the junk I found here,", "up to the next comma or the end of the declaration."]
    putGetError
    skipJunk commaCmd
  if (← curCmd.get) == commaCmd then declareVariables t

/-! ## Changing the meaning of tokens (§1026–§1036) -/

/-- §1029. Does `inner` and `outer`. -/
private partial def doProtection (isOuter : Bool) : Proc Unit := proc do
  getSymbol
  let x ← curSym.get
  let t := (← eqType x) % outerTag
  setEqType x (if isOuter then t + outerTag else t)
  getXNext
  if (← curCmd.get) == commaCmd then doProtection isOuter

/-- §1031. Does `delimiters`. -/
private def defDelims : Proc Unit := proc do
  getClearSymbol
  let l ← curSym.get
  getClearSymbol
  let r ← curSym.get
  setEqType l leftDelimiterCmd
  setEquiv l r
  setEqType r rightDelimiterCmd
  setEquiv r l
  getXNext

/-- §1033. Does `save`. -/
private partial def doSave : Proc Unit := proc do
  getSymbol
  saveVariable (← curSym.get)
  getXNext
  if (← curCmd.get) == commaCmd then doSave

/-- §1034. Does `interim`. -/
private def doInterim : Proc Unit := proc do
  getXNext
  if (← curCmd.get) == internalQuantityCmd then
    saveInternal (← curMod.get)
    backInput
  else
    let x ← curSym.get
    printErr "The token `"
    if x == 0 then print "(%CAPSULE)" else slowPrint (← text x)
    print "' isn't an internal quantity"
    help #["Something like `tracingonline' should follow `interim'."]
    backError
  doStatement

/-- §1035. Does `let`. -/
private def doLet : Proc Unit := proc do
  getSymbol
  let l ← curSym.get
  getXNext
  if (← curCmd.get) != equalsCmd && (← curCmd.get) != assignmentCmd then
    missingErr "="
    help #["You should have said `let symbol = something'.", "But don't worry; I'll pretend that an equals sign",
      "was present. The next token I read will be `something'."]
    backError
  getSymbol
  let cmd ← curCmd.get
  let mod ← curMod.get
  if isMacroCmd cmd then addMacRef mod
  clearSymbol l false
  setEqType l cmd
  setEquiv l (if cmd == tagTokenCmd then null else mod)
  getXNext

/-- §1036. Does `newinternal`. -/
private partial def doNewInternal : Proc Unit := proc do
  let capacity ← config (·.maxInternal)
  let count ← intPtr.get
  if count == capacity then overflow "number of internals" capacity
  getClearSymbol
  let x ← curSym.get
  let q := count + 1
  intPtr.set q
  setEqType x internalQuantityCmd
  setEquiv x q
  intNames.set q (← text x)
  internals.set q 0
  getXNext
  if (← curCmd.get) == commaCmd then doNewInternal

/-! ## Other commands (§1021–§1025, §1076–§1086) -/

/-- §1021. Does `randomseed`. -/
private def doRandomSeed : Proc Unit := proc do
  getXNext
  if (← curCmd.get) != assignmentCmd then
    missingErr ":="
    help #["Always say `randomseed:=<numeric expression>'."]
    backError
  getXNext
  scanExpression
  if (← curType.get) != knownType then
    expErr "Unknown value will be ignored"
    help #["Your expression was too random for me to handle,", "so I won't change the random seed just now."]
    return ← putGetFlushError 0
  -- §1022
  let seed ← curExp.get
  initRandoms seed
  let setting ← selector.get
  if setting >= logOnly then
    selector.set logOnly
    printNl "{randomseed:="
    printScaled seed
    printChar '}'
    printNl ""
    selector.set setting

/-- §1023. Does `batchmode` and so on. -/
private def setMode : Proc Unit := proc do
  printLn
  let mode ← curMod.get
  interaction.set mode
  let setting := if mode == batchMode then noPrint else termOnly
  selector.set (if ← logOpened.get then setting + 2 else setting)
  getXNext

/-- §1086. Reports a string as an error of the user's program. -/
private def reportMessage (s : StrNumber) : Proc Unit := proc do
  printErr ""
  slowPrint s
  if (← errHelp.get) != 0 then useErrHelp.set true
  else if ← longHelpSeen.get then help #["(That was another `errmessage'.)"]
  else
    if (← interaction.get) < errorStopMode then longHelpSeen.set true
    help #["This error message was generated by an `errmessage'", "command, so I can't give any explicit help.",
      "Pretend that you're Miss Marple: Examine all clues,", "and deduce the truth by inspired guesses."]
  putGetError
  useErrHelp.set false

/-- §1082. Does `message`, `errmessage` and `errhelp`. -/
private def doMessage : Proc Unit := proc do
  let code ← curMod.get
  getXNext
  scanExpression
  let s ← curExp.get
  if (← curType.get) != stringType then
    expErr "Not a string"
    help #["A message should be a known string expression."]
    putGetError
  else if code == messageCode then
    printNl ""
    slowPrint s
  else if code == errMessageCode then reportMessage s
  else
    -- §1083
    if (← errHelp.get) != 0 then deleteStrRef (← errHelp.get)
    let isEmpty := (← length s) == 0
    errHelp.set (if isEmpty then 0 else s)
    if !isEmpty then addStrRef s
  flushCurExp 0

/-! ## Any statement (§989–§994) -/

/-- §992. Does a statement that begins with a command. -/
private def doCommand : Proc Unit := proc do
  if (← tracingCommands.get) > 0 then showCurCmdMod
  let cmd ← curCmd.get
  let mod ← curMod.get
  if cmd == typeNameCmd then declareVariables (if mod >= transformType then mod else mod + unknownTag)
  else if cmd == macroDefCmd then
    if mod > varDef then makeOpDef else if mod > endDef then scanDef
  else if cmd == randomSeedCmd then doRandomSeed
  else if cmd == modeCmd then setMode
  else if cmd == protectionCmd then doProtection (mod != 0)
  else if cmd == delimitersCmd then defDelims
  else if cmd == saveCmd then doSave
  else if cmd == interimCmd then doInterim
  else if cmd == letCmd then doLet
  else if cmd == newInternalCmd then doNewInternal
  else if cmd == showCmd then doShowWhatever
  else if cmd == addToCmd then doAddTo
  else if cmd == shipOutCmd then doShipOut
  else if cmd == displayCmd then doDisplay
  else if cmd == openWindowCmd then doOpenWindow
  else if cmd == cullCmd then doCull
  else if cmd == everyJobCmd then
    getSymbol
    startSym.set (← curSym.get)
    getXNext
  else if cmd == messageCmd then doMessage
  else if cmd == tfmCmd then doTfmCommand
  else if cmd == specialCmd then doSpecial
  curType.set vacuousType

/-- §994. A string is a title for the user and for the programs that read the GF file. -/
private def doTitle (s : StrNumber) : Proc Unit := proc do
  if (← tracingTitles.get) > 0 then
    printNl ""
    slowPrint s
    updateTerminal
  if (← proofing.get) > 0 then shipTitle s

/-- §993. Does a statement that begins with an expression. -/
private def doExpression : Proc Unit := proc do
  varFlag.set assignmentCmd
  scanExpression
  let cmd ← curCmd.get
  if cmd < endGroupCmd then
    let t ← curType.get
    if cmd == equalsCmd then doEquation
    else if cmd == assignmentCmd then doAssignment
    else if t == stringType then doTitle (← curExp.get)
    else if t != vacuousType then
      expErr "Isolated expression"
      help #["I couldn't find an `=' or `:=' after the", "expression that is shown above this error message,",
        "so I guess I'll just ignore it and carry on."]
      putGetError
    flushCurExp 0
    curType.set vacuousType

/-- §990, §991. What the help says about tokens that will be skipped. -/
private def skippingHelp : Array String :=
  #["everything up to the next `;'. Please insert a semicolon", "now in front of anything that you don't want me to delete.",
    "(See Chapter 27 of The METAFONTbook for an example.)"]

set_option compiler.ignoreBorrowAnnotation true in
/-- §989 -/
@[export leanmf_do_statement] def doStatementImpl : Proc Unit := proc do
  curType.set vacuousType
  getXNext
  let cmd ← curCmd.get
  if cmd <= maxStatementCommand then doCommand
  else if cmd <= maxPrimaryCommand then doExpression
  else if cmd < semicolonCmd then
    -- §990
    printErr "A statement can't begin with `"
    printCmdMod cmd (← curMod.get)
    printChar '\''
    help (#["I was looking for the beginning of a new statement.", "If you just proceed without changing anything, I'll ignore"]
      ++ skippingHelp)
    backError
    getXNext
  if (← curCmd.get) < semicolonCmd then
    -- §991
    printErr "Extra tokens will be flushed"
    help (#["I've just read as much of that statement as I could fathom,", "so a semicolon should have been next. It's very puzzling...",
      "but I'll try to get myself back together, by ignoring"] ++ skippingHelp)
    backError
    skipJunk semicolonCmd
  errorCount.set 0

/-- §1017. Does the statements of the job. -/
partial def mainControl : Proc Unit := proc do
  doStatement
  if (← curCmd.get) == endGroupCmd then
    printErr "Extra `endgroup'"
    help #["I'm not currently working on a `begingroup',", "so I had better not try to end anything."]
    flushError 0
  if (← curCmd.get) != stopCmd then mainControl

end Mf
