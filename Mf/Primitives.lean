import Mf.Allocation

/-!
# Primitives and the hash table (§192, §200–§213, §625)

`mf.web` gives each primitive twice: a call that puts it into the hash table, and a case of `print_cmd_mod` that turns it
back into its name. Here one table serves both.
-/

namespace Mf

open Tex

/-! ## The hash table (§200–§209) -/

/-- §208 -/
private def hashCode (j l : Int32) : Proc Int32 := proc do
  let prime ← config (·.hashPrime)
  let mut h ← buffer.get j
  for k in upTo (j + 1) (j + l - 1) do h := (h + h + (← buffer.get k)) % prime
  return h

/-- §205. The place of the symbolic token whose name is the `l` characters of `buffer` from `j` on. A new name gets one. -/
partial def idLookup (j l : Int32) : Proc Pointer := proc do
  if l == 1 then
    let c ← buffer.get j
    setText (c + 1) c
    return c + 1
  search (hashBase + (← hashCode j l))
where
  search (p : Pointer) : Proc Pointer := proc do
    let s ← text p
    if s > 0 then
      if (← length s) == l then
        if ← strEqBuf s j then return p
    let q ← next p
    if q != 0 then return ← search q
    if s == 0 then return ← insert p
    let q ← unusedPlace
    setNext p q
    insert q
  /-- §207 -/
  unusedPlace : Proc Pointer := proc do
    if (← hashUsed.get) == hashBase then overflow "hash size" (← config (·.hashSize))
    hashUsed.decr
    let p ← hashUsed.get
    if (← text p) == 0 then return p else unusedPlace
  insert (p : Pointer) : Proc Pointer := proc do
    strRoom l
    for k in upTo j (j + l - 1) do appendChar (← buffer.get k)
    let s ← makeString
    setText p s
    strRef.set s maxStrRef
    stCount.incr
    return p

/-! ## The table of primitives -/

/-- A symbolic token that INIMF knows from the start, and what it means. -/
structure Primitive where
  name : String
  cmd : Int32
  mod : Int32

/-- Primitives with the same command, whose operands count from `first`. -/
private def numbered (cmd first : Int32) (names : List String) : Array Primitive :=
  (names.mapIdx fun k name => ⟨name, cmd, first + Int32.ofNat k⟩).toArray

/-- Metafont's primitives, in the order of `mf.web`. The arguments are the codes of the three kinds of parameters (§214). -/
def primitives (exprBase suffixBase textBase : Int32) : Array Primitive :=
  numbered internalQuantityCmd 1 quantityNames ++
  #[⟨"..", pathJoinCmd, 0⟩, ⟨"[", leftBracketCmd, 0⟩, ⟨"]", rightBracketCmd, 0⟩, ⟨"}", rightBraceCmd, 0⟩,
    ⟨"{", leftBraceCmd, 0⟩, ⟨":", colonCmd, 0⟩, ⟨"::", doubleColonCmd, 0⟩, ⟨"||:", bcharLabelCmd, 0⟩,
    ⟨":=", assignmentCmd, 0⟩, ⟨",", commaCmd, 0⟩, ⟨";", semicolonCmd, 0⟩, ⟨"\\", relaxCmd, 0⟩,
    ⟨"addto", addToCmd, 0⟩, ⟨"at", atTokenCmd, 0⟩, ⟨"atleast", atLeastCmd, 0⟩, ⟨"begingroup", beginGroupCmd, 0⟩,
    ⟨"controls", controlsCmd, 0⟩, ⟨"cull", cullCmd, 0⟩, ⟨"curl", curlCmd, 0⟩, ⟨"delimiters", delimitersCmd, 0⟩,
    ⟨"display", displayCmd, 0⟩, ⟨"endgroup", endGroupCmd, 0⟩, ⟨"everyjob", everyJobCmd, 0⟩, ⟨"exitif", exitTestCmd, 0⟩,
    ⟨"expandafter", expandAfterCmd, 0⟩, ⟨"from", fromTokenCmd, 0⟩, ⟨"inwindow", inWindowCmd, 0⟩,
    ⟨"interim", interimCmd, 0⟩, ⟨"let", letCmd, 0⟩, ⟨"newinternal", newInternalCmd, 0⟩, ⟨"of", ofTokenCmd, 0⟩,
    ⟨"openwindow", openWindowCmd, 0⟩, ⟨"randomseed", randomSeedCmd, 0⟩, ⟨"save", saveCmd, 0⟩,
    ⟨"scantokens", scanTokensCmd, 0⟩, ⟨"shipout", shipOutCmd, 0⟩, ⟨"skipto", skipToCmd, 0⟩, ⟨"step", stepTokenCmd, 0⟩,
    ⟨"str", strOpCmd, 0⟩, ⟨"tension", tensionCmd, 0⟩, ⟨"to", toTokenCmd, 0⟩, ⟨"until", untilTokenCmd, 0⟩,
    ⟨"def", macroDefCmd, startDef⟩, ⟨"vardef", macroDefCmd, varDef⟩,
    ⟨"primarydef", macroDefCmd, secondaryPrimaryMacroCmd⟩, ⟨"secondarydef", macroDefCmd, tertiarySecondaryMacroCmd⟩,
    ⟨"tertiarydef", macroDefCmd, expressionTertiaryMacroCmd⟩, ⟨"enddef", macroDefCmd, endDef⟩,
    ⟨"for", iterationCmd, exprBase⟩, ⟨"forsuffixes", iterationCmd, suffixBase⟩, ⟨"forever", iterationCmd, startForever⟩,
    ⟨"endfor", iterationCmd, endFor⟩,
    ⟨"quote", macroSpecialCmd, quoteCode⟩, ⟨"#@", macroSpecialCmd, macroPrefix⟩, ⟨"@", macroSpecialCmd, macroAt⟩,
    ⟨"@#", macroSpecialCmd, macroSuffix⟩,
    ⟨"expr", paramTypeCmd, exprBase⟩, ⟨"suffix", paramTypeCmd, suffixBase⟩, ⟨"text", paramTypeCmd, textBase⟩,
    ⟨"primary", paramTypeCmd, primaryMacro⟩, ⟨"secondary", paramTypeCmd, secondaryMacro⟩,
    ⟨"tertiary", paramTypeCmd, tertiaryMacro⟩,
    ⟨"input", inputCmd, 0⟩, ⟨"endinput", inputCmd, 1⟩,
    ⟨"if", ifTestCmd, ifCode⟩, ⟨"fi", fiOrElseCmd, fiCode⟩, ⟨"else", fiOrElseCmd, elseCode⟩,
    ⟨"elseif", fiOrElseCmd, elseIfCode⟩] ++
  numbered nullaryCmd trueOp
    ["true", "false", "nullpicture", "nullpen", "jobname", "readstring", "pencircle", "normaldeviate"] ++
  numbered unaryCmd oddOp
    ["odd", "known", "unknown", "not", "decimal", "reverse", "makepath", "makepen", "totalweight", "oct", "hex", "ASCII",
      "char", "length", "turningnumber", "xpart", "ypart", "xxpart", "xypart", "yxpart", "yypart", "sqrt", "mexp", "mlog",
      "sind", "cosd", "floor", "uniformdeviate", "charexists", "angle"] ++
  #[⟨"cycle", cycleCmd, cycleOp⟩, ⟨"+", plusOrMinusCmd, plusOp⟩, ⟨"-", plusOrMinusCmd, minusOp⟩,
    ⟨"*", secondaryBinaryCmd, timesOp⟩, ⟨"/", slashCmd, overOp⟩, ⟨"++", tertiaryBinaryCmd, pythagAddOp⟩,
    ⟨"+-+", tertiaryBinaryCmd, pythagSubOp⟩, ⟨"and", andCmd, andOp⟩, ⟨"or", tertiaryBinaryCmd, orOp⟩,
    ⟨"<", expressionBinaryCmd, lessThanOp⟩, ⟨"<=", expressionBinaryCmd, lessOrEqualOp⟩,
    ⟨">", expressionBinaryCmd, greaterThanOp⟩, ⟨">=", expressionBinaryCmd, greaterOrEqualOp⟩, ⟨"=", equalsCmd, equalToOp⟩,
    ⟨"<>", expressionBinaryCmd, unequalToOp⟩] ++
  numbered primaryBinaryCmd substringOp
    ["substring", "subpath", "directiontime", "point", "precontrol", "postcontrol", "penoffset"] ++
  #[⟨"&", ampersandCmd, concatenateOp⟩] ++
  numbered secondaryBinaryCmd rotatedByOp
    ["rotated", "slanted", "scaled", "shifted", "transformed", "xscaled", "yscaled", "zscaled"] ++
  #[⟨"intersectiontimes", tertiaryBinaryCmd, intersectOp⟩,
    ⟨"numeric", typeNameCmd, numericType⟩, ⟨"string", typeNameCmd, stringType⟩, ⟨"boolean", typeNameCmd, booleanType⟩,
    ⟨"path", typeNameCmd, pathType⟩, ⟨"pen", typeNameCmd, penType⟩, ⟨"picture", typeNameCmd, pictureType⟩,
    ⟨"transform", typeNameCmd, transformType⟩, ⟨"pair", typeNameCmd, pairType⟩,
    ⟨"end", stopCmd, 0⟩, ⟨"dump", stopCmd, 1⟩,
    ⟨"batchmode", modeCmd, batchMode⟩, ⟨"nonstopmode", modeCmd, nonstopMode⟩, ⟨"scrollmode", modeCmd, scrollMode⟩,
    ⟨"errorstopmode", modeCmd, errorStopMode⟩,
    ⟨"inner", protectionCmd, 0⟩, ⟨"outer", protectionCmd, 1⟩,
    ⟨"showtoken", showCmd, showTokenCode⟩, ⟨"showstats", showCmd, showStatsCode⟩, ⟨"show", showCmd, showCode⟩,
    ⟨"showvariable", showCmd, showVarCode⟩, ⟨"showdependencies", showCmd, showDependenciesCode⟩,
    ⟨"contour", thingToAddCmd, contourCode⟩, ⟨"doublepath", thingToAddCmd, doublePathCode⟩,
    ⟨"also", thingToAddCmd, alsoCode⟩, ⟨"withpen", withOptionCmd, penType⟩, ⟨"withweight", withOptionCmd, knownType⟩,
    ⟨"dropping", cullOpCmd, dropCode⟩, ⟨"keeping", cullOpCmd, keepCode⟩,
    ⟨"message", messageCmd, messageCode⟩, ⟨"errmessage", messageCmd, errMessageCode⟩, ⟨"errhelp", messageCmd, errHelpCode⟩,
    ⟨"charlist", tfmCmd, charListCode⟩, ⟨"ligtable", tfmCmd, ligTableCode⟩, ⟨"extensible", tfmCmd, extensibleCode⟩,
    ⟨"headerbyte", tfmCmd, headerByteCode⟩, ⟨"fontdimen", tfmCmd, fontDimenCode⟩,
    ⟨"=:", ligKernTokenCmd, 0⟩, ⟨"=:|", ligKernTokenCmd, 1⟩, ⟨"=:|>", ligKernTokenCmd, 5⟩, ⟨"|=:", ligKernTokenCmd, 2⟩,
    ⟨"|=:>", ligKernTokenCmd, 6⟩, ⟨"|=:|", ligKernTokenCmd, 3⟩, ⟨"|=:|>", ligKernTokenCmd, 7⟩,
    ⟨"|=:|>>", ligKernTokenCmd, 11⟩, ⟨"kern", ligKernTokenCmd, kernFlag⟩,
    ⟨"special", specialCmd, stringType⟩, ⟨"numspecial", specialCmd, knownType⟩]

private def allPrimitives : MfM (Array Primitive) := return primitives (← exprBase) (← suffixBase) (← textBase)

/-- §210. Puts a primitive into the hash table. -/
private def definePrimitive (primitive : Primitive) : Proc Pointer := proc do
  let name := primitive.name.toUTF8
  for i in [0:name.size] do buffer.set (Int32.ofNat i) ⟨(name.get! i).toUInt32⟩
  let p ← idLookup 0 (Int32.ofNat name.size)
  setEqType p primitive.cmd
  setEquiv p primitive.mod
  return p

/-- §192, §193, §202, §203, §211, §698, §757, §759. Fills an empty hash table with the primitives, and with copies of some of
them that nobody can redefine. -/
def initializeSymbols : Proc Unit := proc do
  hashUsed.set (← frozenInaccessible)
  let frozen (p : Pointer) (cmd : Int32) (name : StrNumber) : MfM Unit := do
    setEqType p cmd
    setText p name
  frozen (← frozenRightDelimiter) rightDelimiterCmd ')'
  frozen (← frozenRepeatLoop) (repeatLoopCmd + outerTag) (← stringNumber " ENDFOR")
  frozen (← frozenBadVardef) tagTokenCmd (← stringNumber "a bad variable")
  setEquiv (← frozenBadVardef) badVardef
  frozen (← frozenInaccessible) tagTokenCmd (← stringNumber " INACCESSIBLE")
  for primitive in ← allPrimitives do
    let p ← definePrimitive primitive
    let keep (copy : Pointer) : MfM Unit := do
      setText copy (← text p)
      copyEqtb copy p
    match primitive.name with
    | "[" => keep (← frozenLeftBracket)
    | ":" => keep (← frozenColon)
    | ";" => keep (← frozenSemicolon)
    | "/" => keep (← frozenSlash)
    | "fi" => keep (← frozenFi)
    | "enddef" => keep (← frozenEndDef)
    | "endfor" => keep (← frozenEndFor)
    | "begingroup" => bgLoc.set p
    | "endgroup" =>
      keep (← frozenEndGroup)
      egLoc.set p
    | _ => pure ()
    if primitive.cmd == internalQuantityCmd then intNames.set primitive.mod (← text p)
  intPtr.set maxGivenInternal

/-- The name of the primitive with a given meaning. -/
private def primitiveName? (cmd mod : Int32) : MfM (Option String) := do
  return ((← allPrimitives).find? fun primitive => primitive.cmd == cmd && primitive.mod == mod).map (·.name)

/-- §625. Prints the meaning of a command and its operand. -/
def printCmdMod (cmd mod : Int32) : Proc Unit := proc do
  if cmd == internalQuantityCmd then slowPrint (← intNames.get mod)
  else if cmd == typeNameCmd then printType mod
  else if cmd == fiOrElseCmd && mod == ifCode then print "if"
  else if let some name ← primitiveName? cmd mod then print name
  else if cmd == leftDelimiterCmd || cmd == rightDelimiterCmd then
    print (if cmd == leftDelimiterCmd then "left" else "right")
    print " delimiter that matches "
    slowPrint (← text mod)
  else if cmd == tagTokenCmd then print (if mod == null then "tag" else "variable")
  else if cmd == definedMacroCmd then print "macro:"
  else if cmd == repeatLoopCmd then print "[repeat the loop]"
  else if cmd == secondaryPrimaryMacroCmd || cmd == tertiarySecondaryMacroCmd || cmd == expressionTertiaryMacroCmd then
    print ((← primitiveName? macroDefCmd cmd).getD "")
    print "'d macro:"
    printLn
    showTokenList (← link (← link mod)) null 1000 0
  else print "[unknown command code!]"

end Mf
