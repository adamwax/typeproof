import Mf.GetNext

/-!
# Macro definitions (§683–§705, §1011, §1032)

The definition of a macro is a list of tokens. It begins with the number of references to it, then come the kinds of its
parameters, and then the text.
-/

namespace Mf

open Tex

/-! ## Reading what a definition consists of -/

/-- §94. Starts to report that the symbolic token `x` is missing. -/
def missingToken (x : Pointer) : Proc Unit := proc do
  printErr "Missing `"
  printStr (← text x)
  print "' has been inserted"

/-- §685–§690. Reads tokens up to the `terminator` whose operand is 0, and returns them with `tailEnd` at the end. The names in
`parameters` are replaced by the tokens that are there with them. -/
partial def scanToks (terminator : Int32) (parameters tailEnd : Pointer) (suffixCount : Int32) : Proc Pointer := proc do
  let head ← holdHead
  setLink head null
  tokens head 1
  flushNodeList parameters
  link head
where
  tokens (p balance : Int32) : Proc Unit := proc do
    getNext
    let x ← curSym.get
    let mut balance := balance
    if x > 0 then
      let parameter ← parameterFor x parameters
      let mod ← curMod.get
      if parameter != 0 then curSym.set parameter
      else if (← curCmd.get) == terminator then
        balance := if mod > 0 then balance + 1 else balance - 1
        if balance == 0 then return ← setLink p tailEnd
      else if (← curCmd.get) == macroSpecialCmd then
        if mod == quoteCode then getNext
        else if mod <= suffixCount then curSym.set ((← suffixBase) - 1 + mod)
    let q ← curTok
    setLink p q
    tokens q balance
  parameterFor (x q : Pointer) : Proc Int32 := proc do
    if q == null then return 0
    if (← info q) == x then return ← value q
    parameterFor x (← link q)

/-- §691. Reads a symbolic token that can get another meaning. -/
partial def getSymbol : Proc Unit := proc do
  getNext
  let x ← curSym.get
  let inaccessible ← frozenInaccessible
  if x == 0 || x > inaccessible then
    printErr "Missing symbolic token inserted"
    help #[if x > 0 then "Sorry: You can't redefine my error-recovery tokens."
        else "Sorry: You can't redefine a number, string, or expr.",
      "I've inserted an inaccessible symbol so that your",
      "definition will be completed without mixing me up too badly."]
    if x == 0 && (← curCmd.get) == stringTokenCmd then deleteStrRef (← curMod.get)
    curSym.set inaccessible
    insError
    getSymbol

/-- §692. Reads a symbolic token, and takes its meaning away. -/
def getClearSymbol : Proc Unit := proc do
  getSymbol
  clearSymbol (← curSym.get) false

/-- §693 -/
private def checkEquals : Proc Unit := proc do
  let cmd ← curCmd.get
  if cmd != equalsCmd && cmd != assignmentCmd then
    missingErr "="
    help #["The next thing in this `def' should have been `=',", "because I've already looked at the definition heading.",
      "But don't worry; I'll pretend that an equals sign", "was present. Everything from here to `enddef'",
      "will be the replacement text of this macro."]
    backError

/-- §1032. Makes sure that the current token is the right delimiter `r`, which belongs to the left delimiter `l`. -/
def checkDelimiter (l r : Pointer) : Proc Unit := proc do
  if (← curCmd.get) == rightDelimiterCmd && (← curMod.get) == l then return
  if (← curSym.get) != r then
    missingToken r
    help #["I found no right delimiter to match a left one. So I've",
      "put one in, behind the scenes; this may fix the problem."]
    backError
  else
    printErr "The token `"
    slowPrint (← text r)
    print "' is no longer a right delimiter"
    help #["Strange: This token has lost its former meaning!", "I'll read it as a right delimiter this time;",
      "but watch out, I'll probably miss it later."]
    error

/-- §1011. Reads a variable that has only `[]` as subscripts, and the token after it. Returns the name as a list of tokens. -/
partial def scanDeclaredVariable : Proc Pointer := proc do
  getSymbol
  let x ← curSym.get
  if (← curCmd.get) != tagTokenCmd then clearSymbol x false
  let h ← getAvail
  setInfo h x
  suffixes h
  if (← eqType x) % outerTag != tagTokenCmd then clearSymbol x false
  if (← equiv x) == null then newRoot x
  return h
where
  suffixes (t : Pointer) : Proc Unit := proc do
    getXNext
    let x ← curSym.get
    let cmd ← curCmd.get
    if x == 0 then return
    if cmd == tagTokenCmd || cmd == internalQuantityCmd then return ← append t x
    if cmd != leftBracketCmd then return
    -- §1012
    getXNext
    if (← curCmd.get) == rightBracketCmd then append t collectiveSubscript
    else
      backInput
      curSym.set x
      curCmd.set leftBracketCmd
  append (t x : Pointer) : Proc Unit := proc do
    let next ← getAvail
    setLink t next
    setInfo next x
    suffixes next

/-! ## Definitions -/

/-- §694. Does `primarydef`, `secondarydef` or `tertiarydef`. -/
def makeOpDef : Proc Unit := proc do
  let kind ← curMod.get
  let first ← exprBase
  getSymbol
  let left ← getNode tokenNodeSize
  setInfo left (← curSym.get)
  setValue left first
  getClearSymbol
  let x ← curSym.get
  warningInfo.set x
  getSymbol
  let right ← getNode tokenNodeSize
  setInfo right (← curSym.get)
  setValue right (first + 1)
  setLink right left
  getNext
  checkEquals
  scannerStatus.set opDefining
  let definition ← getAvail
  setRefCount definition null
  let r ← getAvail
  setLink definition r
  setInfo r generalMacro
  setLink r (← scanToks macroDefCmd right null 0)
  scannerStatus.set normal
  setEqType x kind
  setEquiv x definition
  getXNext

/-- The parameters of a macro that is being defined. -/
private structure Parameters where
  /-- The last token so far of the definition, which has a token for each parameter in delimiters. -/
  last : Pointer
  /-- The names, and the tokens that replace them in the text. -/
  names : Pointer
  count : Int32

private def checkCount (count : Int32) : Proc Unit := proc do
  if count == (← config (·.paramSize)) then overflow "parameter stack size" (← config (·.paramSize))

/-- §703, §704. Reads the parameters in delimiters. -/
private partial def delimitedParameters (parameters : Parameters) : MfM Parameters := do
  if (← curCmd.get) != leftDelimiterCmd then return parameters
  let l ← curSym.get
  let r ← curMod.get
  getNext
  let first ← exprBase
  let mod ← curMod.get
  let isKind := (← curCmd.get) == paramTypeCmd && mod >= first
  if !isKind then
    printErr "Missing parameter type; `expr' will be assumed"
    help #["You should've had `expr' or `suffix' or `text' here."]
    backError
  let parameters ← names (if isKind then mod else first) parameters
  checkDelimiter l r
  getNext
  delimitedParameters parameters
where
  names (base : Int32) (parameters : Parameters) : MfM Parameters := do
    let token := base + parameters.count
    let q ← getAvail
    setLink parameters.last q
    setInfo q token
    getSymbol
    let p ← getNode tokenNodeSize
    setValue p token
    setInfo p (← curSym.get)
    checkCount parameters.count
    setLink p parameters.names
    getNext
    let parameters := { last := q, names := p, count := parameters.count + 1 }
    if (← curCmd.get) == commaCmd then names base parameters else return parameters

/-- §705. Reads the parameters without delimiters. Returns what kind of macro has these, and the names of all parameters. -/
private def undelimitedParameters (parameters : Parameters) : MfM (Int32 × Pointer) := do
  if (← curCmd.get) != paramTypeCmd then return (generalMacro, parameters.names)
  let mod ← curMod.get
  let first ← exprBase
  let suffixes ← suffixBase
  let kind := if mod < first then mod else if mod == first then exprMacro
    else if mod == suffixes then suffixMacro else textMacro
  let names ← parameter (max mod first) parameters.names parameters.count
  if kind != exprMacro || (← curCmd.get) != ofTokenCmd then return (kind, names)
  return (ofMacro, ← parameter first names (parameters.count + 1))
where
  parameter (base names count : Int32) : Proc Pointer := proc do
    let p ← getNode tokenNodeSize
    setValue p (base + count)
    checkCount count
    getSymbol
    setInfo p (← curSym.get)
    setLink p names
    getNext
    return p

/-- §700. Reads the token to be defined by `def`. -/
private def startOfDef (definition : Pointer) : Proc Unit := proc do
  getClearSymbol
  let x ← curSym.get
  warningInfo.set x
  getNext
  scannerStatus.set opDefining
  setEqType x definedMacroCmd
  setEquiv x definition

/-- §700. Reads the variable to be defined by `vardef`, and returns how many special suffixes its text can have. -/
private def startOfVardef (definition : Pointer) : Proc Int32 := proc do
  let p ← scanDeclaredVariable
  flushVariable (← equiv (← info p)) (← link p) true
  let x ← findVariable p
  flushList p
  if x == null then
    -- §701
    printErr "This variable already starts with a macro"
    help #["After `vardef a' you can't say `vardef a.b'.", "So I'll have to discard this definition."]
    error
  let x := if x == null then badVardef else x
  warningInfo.set x
  scannerStatus.set varDefining
  let isSuffixed := (← curCmd.get) == macroSpecialCmd && (← curMod.get) == macroSuffix
  if isSuffixed then getNext
  setType x (if isSuffixed then suffixedMacroType else unsuffixedMacroType)
  setValue x definition
  return if isSuffixed then 3 else 2

/-- §697. Does `def` or `vardef`. -/
def scanDef : Proc Unit := proc do
  let isDef := (← curMod.get) == startDef
  setLink (← holdHead) null
  let definition ← getAvail
  setRefCount definition null
  let n ← if isDef then do startOfDef definition; pure 0 else startOfVardef definition
  let parameters ← delimitedParameters { last := definition, names := null, count := n }
  let (kind, names) ← undelimitedParameters parameters
  checkEquals
  let p ← getAvail
  setInfo p kind
  setLink parameters.last p
  if isDef then setLink p (← scanToks macroDefCmd names null n)
  else
    -- §698
    let first ← getAvail
    setInfo first (← bgLoc.get)
    setLink p first
    let last ← getAvail
    setInfo last (← egLoc.get)
    setLink first (← scanToks macroDefCmd names last n)
  if (← warningInfo.get) == badVardef then flushTokenList (← value badVardef)
  scannerStatus.set normal
  getXNext

end Mf
