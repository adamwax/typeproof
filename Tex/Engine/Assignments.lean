import Tex.Engine.Boxes
import Tex.Engine.FontLoading

/-!
# Assignments (§1211–§1270)

The prefixes of an assignment are added up in `a`: 1 for `\long`, 2 for `\outer`, 4 for `\global` and 8 for
`\protected`.
-/

namespace Tex.Engine

/-- §1215. Reads a control sequence that may be defined. -/
partial def getRToken : Proc Unit := proc do
  skipSpaces
  let cs ← curCs.get
  if cs == 0 || cs > frozenControlSequence then
    printErr "Missing control sequence inserted"
    help #["Please don't say `\\def cs{...}', say `\\def\\cs{...}'.",
      "I've inserted an inaccessible control sequence so that your",
      "definition will be completed without mixing me up too badly.",
      "You can recover graciously from this error, if you're",
      "careful; see exercise 27.2 in The TeXbook."]
    if cs == 0 then backInput
    curTok.set (csTokenFlag + frozenProtection)
    insError
    getRToken
where
  skipSpaces : Proc Unit := proc do
    getToken
    if (← curTok.get) == spaceToken then skipSpaces

/-! ## Definitions (§1218–§1225) -/

/-- Takes the places from the tokens from `p` on. -/
private partial def forgetPlaces (p : Pointer) : Proc Unit := proc do
  if p == null then return
  places.set p 0
  forgetPlaces (← link p)

/-- Whether the macro `p` has what an author has written, up to the token at `last`, under a name that LaTeX has made from the one of a command or an
environment. `\newenvironment` has `endNAME`, and `\NewDocumentCommand` and the like have `NAME code` and `environment NAME end aux `. -/
private def isMadeForAuthor (p last : Pointer) : TexM Bool := do
  if !(← marksSources.get) then return false
  if (← places.get last) <= 0 then return false
  if p <= nullCs || p >= undefinedControlSequence then return false
  let name ← text p
  let start ← strStart.get name
  let stop ← strStart.get (name + 1)
  if stop - start <= 3 then return false
  if (← poolChar start) == 'e' && (← poolChar (start + 1)) == 'n' && (← poolChar (start + 2)) == 'd' then return true
  -- There are so many definitions that it would take too long to look at each name as a whole.
  let (before, last) := (← poolChar (stop - 2), ← poolChar (stop - 1))
  if !(before == 'd' && last == 'e' || before == 'x' && last == ' ') then return false
  let name := decode (← stringBytes name)
  return name.endsWith " code" || name.endsWith " end aux "

/-- §1218 -/
private def defineMacro (isGlobal : Bool) (a : Int32) : Proc Unit := proc do
  let chr ← curChr.get
  let isGlobal := isGlobal || odd chr && (← globalDefs.get) >= 0
  getRToken
  let p ← curCs.get
  let isNamedByAuthor ← isPlaced
  let last ← scanToks true (chr >= 2)
  let list ← defRef.get
  if ← if isNamedByAuthor then pure true else isMadeForAuthor p last then forgetPlaces list
  if a >= 8 then
    let q ← getAvail
    setInfo q protectedToken
    setLink q (← link list)
    setLink list q
  define isGlobal p (callCmd + a % 4) list

/-- §1221. Carries out `\let` and `\futurelet`. -/
private partial def letMeaning (isGlobal : Bool) : Proc Unit := proc do
  let n ← curChr.get
  getRToken
  let p ← curCs.get
  if n == normal then readMeaning else lookAhead
  let cmd ← curCmd.get
  let chr ← curChr.get
  if cmd >= callCmd then addTokenRef chr
  else if (cmd == registerCmd || cmd == toksRegisterCmd) && isElement chr then addSaRef chr
  define isGlobal p cmd chr
where
  readMeaning : Proc Unit := proc do
    skipSpacers
    if (← curTok.get) == otherToken + '=' then
      getToken
      if (← curCmd.get) == spacerCmd then getToken
  skipSpacers : Proc Unit := proc do
    getToken
    if (← curCmd.get) == spacerCmd then skipSpacers
  /-- Reads the second token after this one, and puts both back. -/
  lookAhead : Proc Unit := proc do
    getToken
    backAfter do
      getToken
      backInput

/-- §1224. Carries out `\chardef` and its relatives. -/
private def defineShorthand (isGlobal : Bool) : Proc Unit := proc do
  let n ← curChr.get
  getRToken
  let p ← curCs.get
  define isGlobal p relaxCmd tooBigChar
  scanOptionalEquals
  if n == charDefCode then
    scanUsvNum
    define isGlobal p charGivenCmd (← curVal.get)
  else if n == mathCharDefCode then
    scanFifteenBitInt
    define isGlobal p mathGivenCmd (← curVal.get)
  else if n == xeTeXMathCharNumDefCode || n == xeTeXMathCharDefCode then
    if n == xeTeXMathCharDefCode then scanMathParts else scanMathCodeNum
    define isGlobal p xeTeXMathGivenCmd (← curVal.get)
  else
    scanRegisterNum
    let k ← curVal.get
    if k > 255 then
      let type := if n == toksDefCode then tokVal else n - countDefCode
      let element ← findSaElement type k true
      addSaRef element
      define isGlobal p (if type == tokVal then toksRegisterCmd else registerCmd) element
    else if n == countDefCode then define isGlobal p assignIntCmd (countBase + k)
    else if n == dimenDefCode then define isGlobal p assignDimenCmd (scaledBase + k)
    else if n == skipDefCode then define isGlobal p assignGlueCmd (skipBase + k)
    else if n == muSkipDefCode then define isGlobal p assignMuGlueCmd (muSkipBase + k)
    else define isGlobal p assignToksCmd (toksBase + k)

/-- §1225. Carries out `\read` and `\readline`. -/
private def readToCs (isGlobal : Bool) : Proc Unit := proc do
  let asText := (← curChr.get) == 1
  scanInt
  let n ← curVal.get
  if !(← scanKeyword "to") then
    printErr "Missing `to' inserted"
    help #["You should have said `\\read<number> to \\cs'.", "I'm going to look for the \\cs now."]
    error
  getRToken
  let p ← curCs.get
  readToks n p asText
  define isGlobal p callCmd (← curVal.get)

/-! ## Parameters (§1226–§1234, §1248, §1253) -/

/-- §1227. The token list in the register or parameter that the current command names, or null. -/
private def fetchTokenList : Proc Pointer := proc do
  let chr ← curChr.get
  if (← curCmd.get) == assignToksCmd then
    if chr == xeTeXInterCharToks.loc then interCharToks (← scanClassPair) else equiv chr
  else if isElement chr then saPtr chr
  else
    scanRegisterNum
    registerValue tokVal (← curVal.get)

/-- §1226, §1227 -/
private def assignToks (isGlobal : Bool) : Proc Unit := proc do
  let q ← curCs.get
  let chr ← curChr.get
  let place : Place ← if (← curCmd.get) != toksRegisterCmd then
      if chr == xeTeXInterCharToks.loc then do
        pure { loc := ← findSaElement interCharVal (← scanClassPair) true, isElement := true }
      else pure { loc := chr }
    else if isElement chr then pure { loc := chr, isElement := true }
    else do
      scanRegisterNum
      Place.ofRegister tokVal (← curVal.get)
  scanOptionalEquals
  getNonBlankNonRelax
  let cmd ← curCmd.get
  if cmd == toksRegisterCmd || cmd == assignToksCmd then
    let list ← fetchTokenList
    if list == null then place.define isGlobal undefinedCsCmd null
    else
      addTokenRef list
      place.define isGlobal callCmd list
  else
    backInput
    curCs.set q
    let last ← scanToks false false
    let list ← defRef.get
    let first ← link list
    if first == null then
      place.define isGlobal undefinedCsCmd null
      freeAvail list
    else
      if place.loc == outputRoutine.loc && !place.isElement then
        let closing ← getAvail
        setLink last closing
        setInfo closing (rightBraceToken + '}')
        let opening ← getAvail
        setInfo opening (leftBraceToken + '{')
        setLink opening first
        setLink list opening
      place.define isGlobal callCmd list

/-- §1229. Lets glue that is zero share the specification `zeroGlue`. -/
private def trapZeroGlue : Proc Unit := proc do
  let spec ← curVal.get
  if (← width spec) == 0 && (← stretch spec) == 0 && (← shrink spec) == 0 then
    addGlueRef zeroGlue
    deleteGlueRef spec
    curVal.set zeroGlue

/-- §1228 -/
private def assignGlue (isGlobal : Bool) : Proc Unit := proc do
  let p ← curChr.get
  let level := if (← curCmd.get) == assignMuGlueCmd then muVal else glueVal
  scanOptionalEquals
  scanGlue level
  trapZeroGlue
  define isGlobal p glueRefCmd (← curVal.get)

/-- §1232, §1233. Carries out `\catcode` and its relatives. A new `\sfcode` leaves the character in its `\XeTeXcharclass`. -/
private def assignCode (isGlobal : Bool) : Proc Unit := proc do
  let base ← curChr.get
  let largest ← if base == catCodeBase then pure maxCharCode else if base == mathCodeBase then pure 0x8000
    else if base == sfCodeBase then pure 0x7FFF else if base == delCodeBase then pure 0xFFFFFF else maxChar
  scanUsvNum
  let p := base + (← curVal.get)
  scanOptionalEquals
  scanInt
  let value ← curVal.get
  let value ← if value >= 0 && value <= largest || value < 0 && base == delCodeBase then pure value else do
    printErr "Invalid code ("
    printInt value
    print (if base != delCodeBase then "), should be in the range 0.." else "), should be at most ")
    printInt largest
    help #["I'm going to use 0 instead of that illegal code value."]
    error
    pure 0
  if base == delCodeBase then wordDefine isGlobal p value
  else if base == sfCodeBase then define isGlobal p dataCmd ((← equiv p) / 0x10000 * 0x10000 + value)
  else define isGlobal p dataCmd (if base == mathCodeBase then mathCodeOf value else value)

/-- Carries out `\XeTeXcharclass`, or a command that sets a code for formulas with room for all of Unicode. Those with a
number take it whole, and the others its parts. -/
private def assignWideCode (isGlobal : Bool) : Proc Unit := proc do
  let chr ← curChr.get
  scanUsvNum
  let c ← curVal.get
  scanOptionalEquals
  if chr == sfCodeBase then
    scanCharClass
    define isGlobal (sfCodeBase + c) dataCmd ((← curVal.get) * 0x10000 + (← sfCode c))
  else if chr == mathCodeBase || chr == mathCodeBase + 1 then
    if chr == mathCodeBase then scanMathCodeNum else scanMathParts
    define isGlobal (mathCodeBase + c) dataCmd (← curVal.get)
  else
    if chr == delCodeBase then scanInt else scanDelimiterParts
    wordDefine isGlobal (delCodeBase + c) (← curVal.get)

/-- §1234 -/
private def assignFamily (isGlobal : Bool) : Proc Unit := proc do
  let p ← curChr.get
  scanMathFamily
  let p := p + (← curVal.get)
  scanOptionalEquals
  scanFontIdent
  define isGlobal p dataCmd (← curVal.get)

/-- §1248. Carries out `\parshape`, or reads an array of penalties. That has the number of penalties before them, and a
word that is not used if it needs one to be as long as a `\parshape`. -/
private def assignShape (isGlobal : Bool) : Proc Unit := proc do
  let q ← curChr.get
  scanOptionalEquals
  scanInt
  let n ← curVal.get
  let p ← if n <= 0 then pure null
    else if q == parShapePtr.loc then do
      let p ← getNode (2 * n + 1)
      setInfo p n
      for j in upTo 1 (2 * n) do
        scanNormalDimen
        setRight (p + j) (← curVal.get)
      pure p
    else do
      let size := n / 2 + 1
      let p ← getNode (2 * size + 1)
      setInfo p size
      setPenalty p n
      for j in upTo 1 n do
        scanInt
        setPenalty (p + j) (← curVal.get)
      if !odd n then setPenalty (p + n + 1) 0
      pure p
  define isGlobal q shapeRefCmd p

/-- §1253 -/
private def assignFontDimen : Proc Unit := proc do
  findFontDimen true
  let k ← curVal.get
  scanOptionalEquals
  scanNormalDimen
  fontInfo.set k (← curVal.get)

/-- §1253 -/
private def assignFontInt : Proc Unit := proc do
  let code ← curChr.get
  scanFontIdent
  let f ← curVal.get
  if code == noLigaturesCode then return ← removeLigatures f
  if isForCharacter code then scanFontCharacter f
  let c ← curVal.get
  scanOptionalEquals
  scanInt
  setFontInteger code f c (← curVal.get)

/-! ## Arithmetic with registers (§1236–§1240) -/

/-- §1239. The larger of two orders of infinity wins, and equal ones add up. -/
private def addInfinite (value order other otherOrder : Int32) : Int32 × Int32 :=
  let order := if value == 0 then normal else order
  if order == otherOrder then (value + other, order)
  else if order < otherOrder && other != 0 then (other, otherOrder)
  else (value, order)

/-- §1239. Adds the glue `r` to `curVal`. -/
private def addGlue (r : Pointer) : Proc Unit := proc do
  let spec ← curVal.get
  let q ← newSpec spec
  deleteGlueRef spec
  setWidth q ((← width q) + (← width r))
  let (value, order) := addInfinite (← stretch q) (← stretchOrder q) (← stretch r) (← stretchOrder r)
  setStretch q value
  setStretchOrder q order
  let (value, order) := addInfinite (← shrink q) (← shrinkOrder q) (← shrink r) (← shrinkOrder r)
  setShrink q value
  setShrinkOrder q order
  curVal.set q

/-- §1236. Carries out the command `q` on the register or parameter at `place`, whose type is `p`. -/
private def changeRegister (isGlobal : Bool) (q : Int32) (place : Place) (p : Int32) : Proc Unit := proc do
  let old ← place.get
  if q == registerCmd then scanOptionalEquals else discard (scanKeyword "by")
  arithError.set false
  if q < multiplyCmd then
    if p < glueVal then
      if p == intVal then scanInt else scanNormalDimen
      if q == advanceCmd then curVal.set ((← curVal.get) + old)
    else
      scanGlue p
      if q == advanceCmd then addGlue old
  else
    scanInt
    let n ← curVal.get
    let change (x : Int32) : TexM Int32 :=
      if q == divideCmd then xOverN x n else if p == intVal then multIntegers x n else nxPlusY x n 0
    if p < glueVal then curVal.set (← change old)
    else
      let r ← newSpec old
      setWidth r (← change (← width old))
      setStretch r (← change (← stretch old))
      setShrink r (← change (← shrink old))
      curVal.set r
  if ← arithError.get then
    printErr "Arithmetic overflow"
    help #["I can't carry out that multiplication or division,", "since the result is out of range."]
    if p >= glueVal then deleteGlueRef (← curVal.get)
    error
  else if p < glueVal then place.wordDefine isGlobal (← curVal.get)
  else
    trapZeroGlue
    place.define isGlobal glueRefCmd (← curVal.get)

/-- §1236, §1237. Finds the register or parameter that a command is about, and changes it. -/
private def doRegisterCommand (isGlobal : Bool) : Proc Unit := proc do
  let q ← curCmd.get
  if q != registerCmd then
    getXToken
    let cmd ← curCmd.get
    if cmd >= assignIntCmd && cmd <= assignMuGlueCmd then
      return ← changeRegister isGlobal q { loc := ← curChr.get } (cmd - assignIntCmd)
    if cmd != registerCmd then
      printErr "You can't use `"
      printCmdChr cmd (← curChr.get)
      print "' after "
      printCmdChr q 0
      help #["I'm forgetting what you said and not changing anything."]
      return ← error
  let chr ← curChr.get
  if isElement chr then changeRegister isGlobal q { loc := chr, isElement := true } (← saType chr)
  else
    let p := chr - memBot
    scanRegisterNum
    changeRegister isGlobal q (← Place.ofRegister p (← curVal.get)) p

/-! ## Assignments that are always global (§1241–§1247, §1265) -/

/-- §1241 -/
private def assignBox (isGlobal : Bool) : Proc Unit := proc do
  scanRegisterNum
  let n ← curVal.get
  scanOptionalEquals
  if ← setBoxAllowed.get then scanBox (if isGlobal then globalBoxFlag + n else boxFlag + n)
  else
    printErr "Improper "
    printEsc "setbox"
    help #["Sorry, \\setbox is not allowed after \\halign in a display,", "or between \\accent and an accented character."]
    error

/-- §1243 -/
private def alterAux : Proc Unit := proc do
  let c ← curChr.get
  if c != abs (← mode.get) then reportIllegalCase
  else
    scanOptionalEquals
    if c == vmode then
      scanNormalDimen
      prevDepth.set (← curVal.get)
    else
      scanInt
      let value ← curVal.get
      if value <= 0 || value > 32767 then
        printErr "Bad space factor"
        help #["I allow only values in the range 1..32767 here."]
        intError value
      else spaceFactor.set value

/-- §1244 -/
private def alterPrevGraf : Proc Unit := proc do
  let p ← verticalLevel
  scanOptionalEquals
  scanInt
  let value ← curVal.get
  if value < 0 then
    printErr "Bad "
    printEsc "prevgraf"
    help #["I allow only nonnegative values here."]
    intError value
  else
    nest.set (8 * p + 3) value
    prevGraf.set (← nest.get (8 * (← nestPtr.get) + 3))

/-- §1245 -/
private def alterPageSoFar : Proc Unit := proc do
  let c ← curChr.get
  scanOptionalEquals
  scanNormalDimen
  pageSoFar.set c (← curVal.get)

/-- §1265. Changes how far to stop for errors. -/
private def newInteraction (level : Int32) : Proc Unit := proc do
  printLn
  interaction.set level
  let setting := if level == batchMode then noPrint else termOnly
  selector.set (if ← logOpened.get then setting + 2 else setting)

/-- §1246 -/
private def alterInteger : Proc Unit := proc do
  let c ← curChr.get
  scanOptionalEquals
  scanInt
  let value ← curVal.get
  if c == 0 then deadCycles.set value
  else if c == 1 then insertPenalties.set value
  else if value >= batchMode && value <= errorStopMode then newInteraction value
  else
    printErr "Bad interaction mode"
    help #["Modes are 0=batch, 1=nonstop, 2=scroll, and", "3=errorstop. Proceed, and I'll ignore this case."]
    intError value

/-- §1247 -/
private def alterBoxDimen : Proc Unit := proc do
  let c ← curChr.get
  scanRegisterNum
  let b ← fetchBox (← curVal.get)
  scanOptionalEquals
  scanNormalDimen
  if b != null then setRight (b + c) (← curVal.get)

/-! ## Fonts (§1257–§1260) -/

/-- §1258, §1259. Reads the size of a font: a dimension, or minus the magnification times 1000. -/
private def scanFontSize : Proc Scaled := proc do
  nameInProgress.set true
  let mut s := -1000
  if ← scanKeyword "at" then
    scanNormalDimen
    s := ← curVal.get
    if s <= 0 || s >= 0x8000000 then
      printErr "Improper `at' size ("
      printScaled s
      print "pt), replaced by 10pt"
      help #["I can only handle fonts at positive sizes that are", "less than 2048pt, so I've changed what you said to 10pt."]
      error
      s := 10 * unity
  else if ← scanKeyword "scaled" then
    scanInt
    let value ← curVal.get
    s := -value
    if value <= 0 || value > 32768 then
      printErr "Illegal magnification has been changed to 1000"
      help #["The magnification ratio must be between 1 and 32768."]
      intError value
      s := -1000
  nameInProgress.set false
  return s

/-- §1260. The number of the font with the current file name and the size `s`, or `none` if it has not been loaded. Fonts
whose characters can change their width don't count, nor do those with wider and narrower characters. The name of an OpenType
font can have dots and slashes where TeX sees the end of an area or the start of an extension. -/
private def loadedFont? (s : Scaled) : TexM (Option Int32) := do
  let flushable := (← strPtr.get) - 1
  let wholeName ← currentFile
  for f in upTo 1 (← fontPtr.get) do
    if (← expandStep.get f) != 0 || (← expansion.get f) != 0 then continue
    let hasName ← if ← isOpenType f then do pure ((← openedFont? f).any (·.font.name == wholeName))
      else do pure ((← strEqStr (← fontName.get f) (← curName.get)) && (← strEqStr (← fontArea.get f) (← curArea.get)))
    if hasName then
      if (← curName.get) == flushable then
        flushString
        curName.set (← fontName.get f)
        curArea.set (← fontArea.get f)
      if (← fontSize.get f) == (← if s > 0 then pure s else xnOverD (← fontDsize.get f) (-s) 1000) then return some f
  return none

/-- Reads the name and size of a font for the identifier `u`, and returns its number. -/
private def scanFont (u : Pointer) : Proc Int32 := proc do
  scanFileName
  let s ← scanFontSize
  match ← loadedFont? s with
  | some f => return f
  | none => readFontInfo u (← curName.get) (← curArea.get) s

/-- Reads what `\letterspacefont` needs for the identifier `u`, and returns the number of the new font. -/
private def scanLetterspacedFont (u : Pointer) : Proc Int32 := proc do
  scanFontIdent
  let f ← curVal.get
  scanInt
  let spaced ← letterspaceFont u f (max (-1000) (min 1000 (← curVal.get)))
  if ← scanKeyword "nolig" then removeLigatures spaced
  return spaced

/-- Reads which font `\pdfcopyfont` has to copy, and returns the number of the copy. -/
private def scanCopiedFont : Proc Int32 := proc do
  scanFontIdent
  let f ← curVal.get
  if (← spacedFont.get f) != nullFont then pdfError "\\pdfcopyfont" "cannot copy a letterspaced font"
  if (← expandStep.get f) != 0 then pdfError "\\pdfcopyfont" "cannot copy an expanded font"
  let copy ← copyFont f
  fontArea.set copy (← stringNumber copyArea)
  fontCheck.set copy 0
  return copy

/-- §1257. Defines the font that `\font`, `\letterspacefont` or `\pdfcopyfont` describes. -/
private def newFont (isGlobal : Bool) : Proc Unit := proc do
  let kind ← curChr.get
  if (← jobName.get) == 0 then openLogFile
  getRToken
  let u ← curCs.get
  let t ← if u >= hashBase then text u
    else if u == nullCs then pure activeFontName
    else if u >= singleBase then pure (u - singleBase)
    else do
      let setting ← selector.get
      selector.set newString
      print "FONT"
      printCharacter (u - activeBase)
      selector.set setting
      strRoom 1
      makeString
  define isGlobal u setFontCmd nullFont
  scanOptionalEquals
  let f ← if kind == 1 then scanLetterspacedFont u else if kind == 2 then scanCopiedFont else scanFont u
  define isGlobal u setFontCmd f
  copyEqtb (fontIdBase + f) u
  setFontIdText f t

/-! ## Any assignment (§1211–§1214, §1269, §1270) -/

/-- §1252. Skips the patterns for hyphenation, which only INITEX can use. -/
private partial def rejectPatterns : Proc Unit := proc do
  printErr "Patterns can be loaded only by INITEX"
  help #[]
  error
  skipPatterns
where
  skipPatterns : Proc Unit := proc do
    getToken
    if (← curCmd.get) != rightBraceCmd then skipPatterns

/-- §1217, §1228, §1242. Carries out the assignment that the command `cmd` begins. -/
private def assign (isGlobal : Bool) (a cmd : Int32) : Proc Unit := proc do
  if cmd == letCmd then letMeaning isGlobal
  else if cmd == defCmd then defineMacro isGlobal a
  else if cmd == assignIntCmd then
    let p ← curChr.get
    scanOptionalEquals
    scanInt
    wordDefine isGlobal p (← curVal.get)
  else if cmd == assignDimenCmd then
    let p ← curChr.get
    scanOptionalEquals
    scanNormalDimen
    wordDefine isGlobal p (← curVal.get)
  else if cmd >= registerCmd && cmd <= divideCmd then doRegisterCommand isGlobal
  else if cmd == assignGlueCmd || cmd == assignMuGlueCmd then assignGlue isGlobal
  else if cmd == toksRegisterCmd || cmd == assignToksCmd then assignToks isGlobal
  else if cmd == setFontCmd then define isGlobal curFontLoc dataCmd (← curChr.get)
  else if cmd == setBoxCmd then assignBox isGlobal
  else if cmd == defCodeCmd then assignCode isGlobal
  else if cmd == xeTeXDefCodeCmd then assignWideCode isGlobal
  else if cmd == shorthandDefCmd then defineShorthand isGlobal
  else if cmd == setAuxCmd then alterAux
  else if cmd == setBoxDimenCmd then alterBoxDimen
  else if cmd == defFamilyCmd then assignFamily isGlobal
  else if cmd == setShapeCmd then assignShape isGlobal
  else if cmd == readToCsCmd then readToCs isGlobal
  else if cmd == defFontCmd then newFont isGlobal
  else if cmd == assignFontDimenCmd then assignFontDimen
  else if cmd == assignFontIntCmd then assignFontInt
  else if cmd == setPrevGrafCmd then alterPrevGraf
  else if cmd == setPageDimenCmd then alterPageSoFar
  else if cmd == setPageIntCmd then alterInteger
  else if cmd == setInteractionCmd then newInteraction (← curChr.get)
  else if cmd == hyphDataCmd then
    if (← curChr.get) == 1 then newPatterns else newHyphExceptions
  else confusion "prefix"

/-- §1211. Reads the prefixes of an assignment, if there are any, and carries it out. -/
partial def prefixedCommand : Proc Unit := proc do collect 0 (← curCmd.get)
where
  collect (a cmd : Int32) : Proc Unit := proc do
    if cmd != prefixCmd then carryOut a cmd
    else
      let code ← curChr.get
      getNonBlankNonRelax
      let cmd ← curCmd.get
      if cmd > maxNonPrefixedCommand then
        if (← tracingCommands.get) > 2 && (← eTeXMode.get) then showCurCmdChr
        collect (if odd (a / code) then a else a + code) cmd
      else rejectPrefix cmd
  rejectPrefix (cmd : Int32) : Proc Unit := proc do
    printErr "You can't use a prefix with `"
    printCmdChr cmd (← curChr.get)
    printChar '\''
    help #[if ← eTeXMode.get then "I'll pretend you didn't say \\long or \\outer or \\global or \\protected."
      else "I'll pretend you didn't say \\long or \\outer or \\global."]
    backError
  carryOut (a cmd : Int32) : Proc Unit := proc do
    if cmd != defCmd && (a % 4 != 0 || a >= 8) then
      let isExtended ← eTeXMode.get
      printErr "You can't use `"
      printEsc "long"
      print "' or `"
      printEsc "outer"
      if isExtended then
        print "' or `"
        printEsc "protected"
      print "' with `"
      printCmdChr cmd (← curChr.get)
      printChar '\''
      help #[if isExtended then "I'll pretend you didn't say \\long or \\outer or \\protected here."
        else "I'll pretend you didn't say \\long or \\outer here."]
      error
    if cmd == hyphDataCmd && (← curChr.get) == 1 && !(← config (·.initex)) then rejectPatterns
    else
      let defs ← globalDefs.get
      assign (if defs == 0 then a % 8 >= 4 else defs > 0) a cmd
      let t ← afterToken.get
      if t != 0 then
        curTok.set t
        backInput
        afterToken.set 0

/-- §1270. Carries out the assignments that come next. -/
partial def doAssignments : Proc Unit := proc do
  getNonBlankNonRelax
  if (← curCmd.get) > maxNonPrefixedCommand then
    setBoxAllowed.set false
    prefixedCommand
    setBoxAllowed.set true
    doAssignments

end Tex.Engine
