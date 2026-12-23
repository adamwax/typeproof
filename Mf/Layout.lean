import Mf.Codes

/-!
# Where everything is

`mf.web` declares its variables section by section. Here they are together, because each one is a fixed range of the cells
of the `Memory`: the globals, then the arrays whose capacity is a constant, and last `mem`, whose size the `Config` decides.
-/

namespace Mf

open Tex

layout from 0
  /-- §29. The first unused position in `buffer`, and the end of the line just read. -/
  (first last maxBufStack : Int32)
  /-- §38 -/
  (poolPtr strPtr initPoolPtr initStrPtr maxPoolPtr maxStrPtr : Int32)
  /-- §54. Where to print, how many characters were printed, and how long the current lines are. -/
  (selector tally termOffset fileOffset : Int32)
  /-- §54. Thresholds for the pseudoprinting that `showContext` does. -/
  (trickCount firstCount : Int32)
  /-- §54. The decimals of a number being scanned. -/
  (dig : Int32[23])
  /-- §68, §71 -/
  (interaction history errorCount : Int32)
  (deletionsAllowed useErrHelp : Bool)
  /-- §74 -/
  (errHelp : Int32)
  /-- §97 -/
  (arithError : Bool)
  /-- §144. What `nSinCos` computes. -/
  (nSin nCos : Int32)
  /-- §148 -/
  (randoms : Int32[55])
  (jRandom : Int32)
  /-- §159–§166. The state of the two memory allocators. -/
  (loMemMax hiMemMin varUsed dynUsed avail memEnd rover : Int32)
  /-- §190. The last internal quantity that there is. -/
  (intPtr : Int32)
  /-- §196 -/
  (oldSetting : Int32)
  /-- §200 -/
  (hashUsed stCount : Int32)
  /-- §250 -/
  (savePtr : Int32)
  /-- §267 -/
  (pathTail : Int32)

  /-- §308, §309 -/
  (movePtr bisectPtr : Int32)
  /-- §327 -/
  (curEdges curWt : Int32)
  /-- §371 -/
  (traceX traceY traceYy : Int32)

  /-- §403 -/
  (curSpec turningNumber curPen curPathType maxAllowed : Int32)
  /-- §427, §430 -/
  (curRoundingPtr maxRoundingPtr curGran : Int32)
  /-- §455 -/
  (revTurns : Bool)

  /-- §552–§557 -/
  (tolStep curT curTt timeToGo maxT delx dely tol uv xy threeL apprT apprTt : Int32)
  /-- §569 -/
  (screenStarted screenOk : Bool)
  /-- §585 -/
  (serialNo : Int32)
  /-- §592 -/
  (fixNeeded watchCoefs : Bool)
  (depFinal : Int32)
  /-- §624 -/
  (curCmd curMod curSym : Int32)
  /-- §628 -/
  (inputPtr maxInStack : Int32)
  /-- §629. `cur_input`. -/
  (index start loc limit name : Int32)
  /-- §631 -/
  (inOpen openParens line : Int32)
  /-- §633, §634 -/
  (paramPtr maxParamStack filePtr : Int32)
  /-- §659 -/
  (scannerStatus warningInfo : Int32)
  /-- §680 -/
  (forceEof : Bool)
  /-- §698 -/
  (bgLoc egLoc : Int32)
  /-- §738 -/
  (condPtr ifLimit curIf ifLine : Int32)
  /-- §752 -/
  (loopPtr : Int32)
  /-- §767, §768 -/
  (curName curArea curExt areaDelimiter extDelimiter : Int32)
  /-- §782 -/
  (jobName : Int32)
  (logOpened : Bool)
  (logName : Int32)
  /-- §791 -/
  (outputFileName : Int32)
  /-- §796 -/
  (curType curExp : Int32)
  /-- §813. Indexed by type, from `dependentType` on. -/
  (maxC maxPtr maxLink : Int32[2])
  /-- §821 -/
  (varFlag : Int32)
  /-- §954 -/
  (txx txy tyx tyy tx ty : Int32)
  /-- §1077 -/
  (startSym : Int32)
  /-- §1084 -/
  (longHelpSeen : Bool)
  /-- §1096 -/
  (bc ec nl nk ne np bchLabel labelPtr : Int32)
  /-- §1119, §1130 -/
  (perturbation excess maxTfmDimen tfmChanged : Int32)
  /-- §1149 -/
  (gfMinM gfMaxM gfMinN gfMaxN gfPrevPtr totalChars : Int32)
  /-- §1183 -/
  (baseIdent : Int32)
then globalsEnd

example : globalsEnd.toNat ≤ globalCells := by decide

layout from 2048
  /-- §29. The lines being read, from the outermost file to the innermost. -/
  (buffer : Int32[200001])
  /-- §38. The start of each string in `strPool`; the string being built starts at `strStart.get strPtr`. -/
  (strStart : Int32[600001])
  /-- §42. How many references there are to each string. -/
  (strRef : Int32[600001])
  /-- §38. The characters of all strings, four to a cell. -/
  (strPool : Int32[1800000])
  /-- §54 -/
  (trickBuf : Int32[256])
  /-- §190. The values of internal quantities, and the strings that name them. -/
  (internals intNames : Int32[301])
  /-- §201. Two cells to an entry, encoded like a word of `mem`: `text` and `next`, and the meaning of a token. -/
  (hash eqtb : Int32[2 * 10000])
  /-- §279, §283 -/
  (deltaX deltaY delta psi theta uu vv ww : Int32[1002])
  /-- §308, §507 -/
  (move envMove : Int32[20001])
  /-- §309 -/
  (bisectStack : Int32[1600])
  /-- §427 -/
  (before after nodeToRound : Int32[1001])
  /-- §572. Nonzero for each window that is open. -/
  (windowOpen leftCol rightCol topRow botRow mWindow nWindow windowTime : Int32[16])
  /-- §579 -/
  (rowTransition : Int32[1700])
  /-- §628. Suspended input levels, five cells each, in the order of `index` to `name`. -/
  (inputStack : Int32[5 * 301])
  /-- §631 -/
  (lineStack : Int32[16])
  /-- §633 -/
  (paramStack : Int32[151])
  /-- §1096. `labelLoc` and `labelChar` have the labels of the ligature program in order. -/
  (tfmWidth tfmHeight tfmDepth tfmItalCorr charExists charTag charRemainder exten skipTable : Int32[256])
  (headerByte : Int32[101])
  (ligKern : Int32[15001])
  (kern : Int32[2501])
  (param : Int32[61])
  (labelLoc labelChar : Int32[257])
  /-- §1149 -/
  (charPtr gfDx gfDy : Int32[256])
then memAt

/-! ## Internal quantities (§190) -/

/-- §190. A parameter that a user can set, such as `tracingtitles`. -/
structure Quantity where
  number : Int32

namespace Quantity
@[always_inline, inline] def get (q : Quantity) : MfM Scaled := internals.get q.number
@[always_inline, inline] def set (q : Quantity) (v : Scaled) : MfM Unit := internals.set q.number v
end Quantity

open Lean in
/-- `quantities 1 a b` declares the internal quantities `a` with number 1 and `b` with number 2. -/
macro doc:(docComment)? "quantities " first:num names:ident* : command => do
  let mut commands := #[]
  let mut number := first.getNat
  for name in names do
    commands := commands.push (← `($[$doc:docComment]? abbrev $name : Quantity := ⟨$(quote number)⟩))
    number := number + 1
  return ⟨mkNullNode commands⟩

/-- §190 -/
quantities 1
  tracingTitles tracingEquations tracingCapsules tracingChoices tracingSpecs tracingPens tracingCommands tracingRestores
  tracingMacros tracingEdges tracingOutput tracingStats tracingOnline year month day time charCode charExt charWd charHt
  charDp charIc charDx charDy designSize hppp vppp xOffset yOffset pausing showStopping fontMaking proofing smoothing
  autoRounding granularity fillin turningCheck warningCheck boundaryChar

abbrev maxGivenInternal : Int32 := 41

example : boundaryChar.number = maxGivenInternal := by decide

/-- §192, §193. The names of the internal quantities, in order. -/
def quantityNames : List String :=
  ["tracingtitles", "tracingequations", "tracingcapsules", "tracingchoices", "tracingspecs", "tracingpens",
    "tracingcommands", "tracingrestores", "tracingmacros", "tracingedges", "tracingoutput", "tracingstats",
    "tracingonline", "year", "month", "day", "time", "charcode", "charext", "charwd", "charht", "chardp", "charic",
    "chardx", "chardy", "designsize", "hppp", "vppp", "xoffset", "yoffset", "pausing", "showstopping", "fontmaking",
    "proofing", "smoothing", "autorounding", "granularity", "fillin", "turningcheck", "warningcheck", "boundarychar"]

example : quantityNames.length = maxGivenInternal.toNatClampNeg := by decide

/-! ## Values derived from the configuration -/

/-- The first position of `strPool` that may not be used, `pool_size` in `mf.web`. -/
@[always_inline, inline] def poolSize : MfM Int32 := return (← initPoolPtr.get) + (← config (·.poolSize))

/-- §200, §201. Places in the hash table. Those from `hashTop` on are for tokens that nobody can redefine. -/
abbrev hashBase : Pointer := 257
@[always_inline, inline] def hashTop : MfM Pointer := return hashBase + (← config (·.hashSize))
@[always_inline, inline] private def frozen (k : Int32) : MfM Pointer := return (← hashTop) + k
@[always_inline, inline] def frozenInaccessible : MfM Pointer := frozen 0
@[always_inline, inline] def frozenRepeatLoop : MfM Pointer := frozen 1
@[always_inline, inline] def frozenRightDelimiter : MfM Pointer := frozen 2
@[always_inline, inline] def frozenLeftBracket : MfM Pointer := frozen 3
@[always_inline, inline] def frozenSlash : MfM Pointer := frozen 4
@[always_inline, inline] def frozenColon : MfM Pointer := frozen 5
@[always_inline, inline] def frozenSemicolon : MfM Pointer := frozen 6
@[always_inline, inline] def frozenEndFor : MfM Pointer := frozen 7
@[always_inline, inline] def frozenEndDef : MfM Pointer := frozen 8
@[always_inline, inline] def frozenFi : MfM Pointer := frozen 9
@[always_inline, inline] def frozenEndGroup : MfM Pointer := frozen 10
@[always_inline, inline] def frozenBadVardef : MfM Pointer := frozen 11
@[always_inline, inline] def frozenUndefined : MfM Pointer := frozen 12
@[always_inline, inline] def hashEnd : MfM Pointer := frozen 12

/-- §214. The codes of parameters in token lists: from these numbers on, `expr`, `suffix` and `text` parameters. -/
@[always_inline, inline] def exprBase : MfM Int32 := return (← hashEnd) + 1
@[always_inline, inline] def suffixBase : MfM Int32 := return (← exprBase) + (← config (·.paramSize))
@[always_inline, inline] def textBase : MfM Int32 := return (← suffixBase) + (← config (·.paramSize))

end Mf
