import Tex.Engine.Macros
import Tex.PdfTeX.FontCodes

/-!
# Scanning quantities (§402–§463, §577–§580)

Each procedure leaves the quantity that it read in `curVal`.
-/

namespace Tex.Engine

/-- §404. Reads the next token that is neither a space nor `\relax`. -/
partial def getNonBlankNonRelax : Proc Unit := proc do
  getXToken
  let cmd ← curCmd.get
  if cmd == spacerCmd || cmd == relaxCmd then getNonBlankNonRelax

/-- §406. Reads the next token that is not a space. -/
partial def getNonBlank : Proc Unit := proc do
  getXToken
  if (← curCmd.get) == spacerCmd then getNonBlank

/-- §443. Skips one space. -/
def scanOptionalSpace : Proc Unit := proc do
  getXToken
  if (← curCmd.get) != spacerCmd then backInput

/-- §403. Reads a left brace, or inserts one. -/
def scanLeftBrace : Proc Unit := proc do
  getNonBlankNonRelax
  if (← curCmd.get) != leftBraceCmd then
    printErr "Missing { inserted"
    help #["A left brace was mandatory here, so I've put one in.",
      "You might want to delete and/or insert some corrections",
      "so that I will find a matching right brace soon.",
      "(If you're confused by all this, try typing `I}' now.)"]
    backError
    curTok.set (leftBraceToken + '{')
    curCmd.set leftBraceCmd
    curChr.set '{'
    alignState.incr

/-- §405 -/
def scanOptionalEquals : Proc Unit := proc do
  getNonBlank
  if (← curTok.get) != otherToken + '=' then backInput

/-- §407. Reads the keyword `s`, in either case, if it comes next. -/
partial def scanKeyword (s : String) : Proc Bool := proc do
  let head ← backupHead
  setLink head null
  let cs ← curCs.get
  let isThere ← go s.toUTF8 head 0 head
  if !isThere then curCs.set cs
  return isThere
where
  go (bytes : ByteArray) (head : Pointer) (k : Nat) (p : Pointer) : Proc Bool := proc do
    if h : k < bytes.size then
      getXToken
      let letter : Int32 := ⟨bytes[k].toUInt32⟩
      let chr ← curChr.get
      if (← curCs.get) == 0 && (chr == letter || chr == letter - 'a' + 'A') then
        go bytes head (k + 1) (← storeNewToken p (← curTok.get))
      else if (← curCmd.get) != spacerCmd || p != head then
        backInput
        if p != head then backList (← link head)
        return false
      else go bytes head k p
    else
      flushList (← link head)
      return true

/-- §408 -/
def muError : Proc Unit := proc do
  printErr "Incompatible glue units"
  help #["I'm going to assume that 1mu=1pt when they're mixed."]
  error

/-! ## Internal quantities and integers (§410–§446) -/

private def octalToken : Int32 := otherToken + '\''
private def hexToken : Int32 := otherToken + '"'
private def alphaToken : Int32 := otherToken + '`'
private def pointToken : Int32 := otherToken + '.'
private def continentalPointToken : Int32 := otherToken + ','
/-- §445 -/
abbrev zeroToken : Int32 := otherToken + 48
private def letterAToken : Int32 := letterToken + 'A'
private def otherAToken : Int32 := otherToken + 'A'

/-- §413 -/
@[inline] private def scannedResult (value level : Int32) : TexM Unit := do
  curVal.set value
  curValLevel.set level

/-- §418 -/
private def fetchAux (level m : Int32) : Proc Unit := proc do
  if abs (← mode.get) != m then
    printErr "Improper "
    printCmdChr setAuxCmd m
    help #["You can refer to \\spacefactor only in horizontal mode;",
      "you can refer to \\prevdepth only in vertical mode; and",
      "neither of these is meaningful inside \\write. So",
      "I'm forgetting what you said and using zero instead."]
    error
    scannedResult 0 (if level != tokVal then dimenVal else intVal)
  else if m == vmode then scannedResult (← prevDepth.get) dimenVal
  else scannedResult (← spaceFactor.get) intVal

/-- §424. The last item of the current list, or a value that has nothing to do with it. -/
private def fetchLastItem (m : Int32) : Proc Unit := proc do
  if m > badnessCode then fetchNewItem m
  else if m >= inputLineNoCode then
    scannedResult (← if m == inputLineNoCode then line.get else lastBadness.get) intVal
  else
    scannedResult (if m == glueVal then zeroGlue else 0) (if m == lastNodeTypeCode then intVal else m)
    let tail ← effectiveTail
    let mode ← mode.get
    if m == lastNodeTypeCode && (mode == 0 || tail == (← head.get)) then curVal.set (-1)
    if !(← isCharNode tail) && mode != 0 then
      let type ← type tail
      if m == intVal then
        if type == penaltyNode then curVal.set (← penalty tail)
      else if m == dimenVal then
        if type == kernNode then curVal.set (← width tail)
      else if m == lastNodeTypeCode then curVal.set (min type (unsetNode + 1) + 1)
      else if type == glueNode then
        curVal.set (← gluePtr tail)
        if (← subtype tail) == muGlue then curValLevel.set muVal
    else if mode == vmode && tail == (← head.get) then
      if m == intVal then curVal.set (← lastPenalty.get)
      else if m == dimenVal then curVal.set (← lastKern.get)
      else if m == lastNodeTypeCode then curVal.set (← lastNodeType.get)
      else if (← lastGlue.get) != maxHalfword then curVal.set (← lastGlue.get)

/-- §423. Element `n` of the array of penalties at `loc`, whose element 0 is the number of the others. -/
private def penaltyAt (loc : Pointer) (n : Int32) : Proc Int32 := proc do
  let list ← equiv loc
  if list == null || n < 0 then return 0
  penalty (list + min n (← penalty list))

/-- §429. Converts the value to `level` if it is above that. -/
private partial def convertDown (level : Int32) : Proc Unit := proc do
  let found ← curValLevel.get
  if found > level then
    if found == glueVal then curVal.set (← width (← curVal.get))
    else if found == muVal then muError
    curValLevel.decr
    convertDown level

/-- §430, §431. Negates the value if asked to, and counts a reference to it if it is glue. -/
private def fixReference (negative : Bool) : Proc Unit := proc do
  let value ← curVal.get
  let level ← curValLevel.get
  if negative then
    if level >= glueVal then
      let q ← newSpec value
      curVal.set q
      setWidth q (-(← width q))
      setStretch q (-(← stretch q))
      setShrink q (-(← shrink q))
    else curVal.set (-value)
  else if level >= glueVal && level <= muVal then addGlueRef value

/-- §433–§437. Replaces an integer that is not between 0 and `largest` by 0. -/
private def checkRange (largest : Int32) (message expectation : String) : Proc Unit := proc do
  let value ← curVal.get
  if value < 0 || value > largest then
    printErr message
    help #[expectation, "I changed this one to zero."]
    intError value
    curVal.set 0

/-- §415, §446. Reports that there is no number where one is needed. -/
private def missingNumber : Proc Unit := proc do
  printErr "Missing number, treated as zero"
  help #["A number should have been here; I inserted `0'.",
    "(If you can't figure out why I needed to see a number,",
    "look up `weird error' in the index to The TeXbook.)"]
  backError

/-- §441. Reads signs and spaces, and returns whether the signs make the quantity after them negative. -/
partial def scanSigns : Proc Bool := go false
where
  go (negative : Bool) : Proc Bool := proc do
    getNonBlank
    let t ← curTok.get
    if t == otherToken + '-' then go !negative
    else if t == otherToken + '+' then go negative
    else return negative

/-- §442. Reads the character whose code is wanted. -/
private def scanAlphabeticConstant : Proc Unit := proc do
  getToken
  let t ← curTok.get
  if t < csTokenFlag then
    curVal.set (← curChr.get)
    let cmd ← curCmd.get
    if cmd <= rightBraceCmd then
      if cmd == rightBraceCmd then alignState.incr else alignState.decr
  else if t < csTokenFlag + singleBase then curVal.set (t - csTokenFlag - activeBase)
  else curVal.set (t - csTokenFlag - singleBase)
  if (← curVal.get) > (← maxChar) then
    printErr "Improper alphabetic constant"
    help #["A one-character control sequence belongs after a ` mark.", "So I'm essentially inserting \\0 here."]
    curVal.set '0'
    backError
  else scanOptionalSpace

/-- §444. Reads the digits of an integer, and what says that they are octal or hexadecimal. -/
private partial def scanNumericConstant : Proc Unit := proc do
  let t ← curTok.get
  if t == octalToken then
    radix.set 8
    getXToken
    digits 8 0x10000000 0 true true
  else if t == hexToken then
    radix.set 16
    getXToken
    digits 16 0x8000000 0 true true
  else
    radix.set 10
    digits 10 214748364 0 true true
where
  /-- §445. `threshold` is `infinity / base` rounded up, except that it is rounded down for `base = 10`. -/
  digits (base threshold value : Int32) (vacuous okSoFar : Bool) : Proc Unit := proc do
    let t ← curTok.get
    let d := if t >= zeroToken && t < zeroToken + base && t <= zeroToken + 9 then t - zeroToken
      else if base != 16 then -1
      else if t >= letterAToken && t <= letterAToken + 5 then t - letterAToken + 10
      else if t >= otherAToken && t <= otherAToken + 5 then t - otherAToken + 10
      else -1
    if d < 0 then
      curVal.set value
      if vacuous then missingNumber
      else if (← curCmd.get) != spacerCmd then backInput
    else if value >= threshold && (value > threshold || d > 7 || base != 10) then
      if okSoFar then
        printErr "Number too big"
        help #["I can only go up to 2147483647='17777777777=\"7FFFFFFF,", "so I'm using that number instead of yours."]
        error
      getXToken
      digits base threshold infinity false false
    else
      getXToken
      digits base threshold (value * base + d) false okSoFar

mutual

/-- §413. Reads the internal quantity in `curCmd` and `curChr`, of at most the given level. -/
partial def scanSomethingInternal (level : Int32) (negative : Bool) : Proc Unit := proc do
  let isNewGlue := (← curCmd.get) == lastItemCmd && (← curChr.get) >= muToGlueCode
  fetchInternal level
  let glue ← if isNewGlue && (← curValLevel.get) >= glueVal then curVal.get else pure null
  convertDown level
  fixReference negative
  if glue != null then deleteGlueRef glue

private partial def fetchInternal (level : Int32) : Proc Unit := proc do
  let m ← curChr.get
  let cmd ← curCmd.get
  if cmd == assignIntCmd then scannedResult (← equiv m) intVal
  else if cmd == assignDimenCmd then scannedResult (← equiv m) dimenVal
  else if cmd == registerCmd then
    if isElement m then scannedResult (← saValue m) (← saType m)
    else
      scanRegisterNum
      scannedResult (← registerValue (m - memBot) (← curVal.get)) (m - memBot)
  else if cmd == charGivenCmd || cmd == mathGivenCmd || cmd == xeTeXMathGivenCmd then scannedResult m intVal
  else if cmd == assignGlueCmd then scannedResult (← equiv m) glueVal
  else if cmd == assignMuGlueCmd then scannedResult (← equiv m) muVal
  else if cmd == defCodeCmd then fetchCode m
  else if cmd == xeTeXDefCodeCmd then fetchWideCode m
  else if cmd == toksRegisterCmd || cmd == assignToksCmd || cmd == defFamilyCmd || cmd == setFontCmd
      || cmd == defFontCmd then fetchTokens level m cmd
  else if cmd == setAuxCmd then fetchAux level m
  else if cmd == setPrevGrafCmd then
    if (← mode.get) == 0 then scannedResult 0 intVal
    else scannedResult (← nest.get (8 * (← verticalLevel) + 3)) intVal
  else if cmd == setPageIntCmd then
    scannedResult (← if m == 0 then deadCycles.get else if m == 1 then insertPenalties.get else interaction.get) intVal
  else if cmd == setPageDimenCmd then
    if (← pageContents.get) == empty && !(← outputActive.get) then
      scannedResult (if m == 0 then maxDimen else 0) dimenVal
    else scannedResult (← pageSoFar.get m) dimenVal
  else if cmd == setShapeCmd then
    if m != parShapePtr.loc then
      scanInt
      scannedResult (← penaltyAt m (← curVal.get)) intVal
    else
      let shape ← parShapePtr.get
      scannedResult (← if shape == null then pure 0 else info shape) intVal
  else if cmd == setBoxDimenCmd then
    scanRegisterNum
    let b ← fetchBox (← curVal.get)
    scannedResult (← if b == null then pure 0 else right (b + m)) dimenVal
  else if cmd == assignFontDimenCmd then
    findFontDimen false
    fontInfo.set (← fmemPtr.get) 0
    scannedResult (← fontInfo.get (← curVal.get)) dimenVal
  else if cmd == assignFontIntCmd then
    scanFontIdent
    let f ← curVal.get
    if isForCharacter m then scanFontCharacter f
    scannedResult (← fontInteger m f (← curVal.get)) intVal
  else if cmd == lastItemCmd then fetchLastItem m
  else
    printErr "You can't use `"
    printCmdChr cmd m
    print "' after "
    printEsc "the"
    help #["I'm forgetting what you said and using zero instead."]
    error
    scannedResult 0 (if level != tokVal then dimenVal else intVal)

/-- §414. Reads the code that a character has in one of the tables. A number for TeX has no room for all that a code of XeTeX's
for formulas can say. -/
private partial def fetchCode (base : Pointer) : Proc Unit := proc do
  scanUsvNum
  let code ← equiv (base + (← curVal.get))
  if base == mathCodeBase then
    if mathChr code == activeMathCode || mathFamily code < 16 && mathChr code < 256 then scannedResult (mathNumber code) intVal
    else
      printErr "Extended mathchar used as mathchar"
      help #["A mathchar number must be between 0 and \"7FFF.", "I changed this one to zero."]
      intError code
      scannedResult 0 intVal
  else if base == delCodeBase && code >= extendedDelCode then
    printErr "Extended delcode used as delcode"
    help #["A delimiter code must be between 0 and \"7FFFFFF.", "I changed this one to zero."]
    error
    scannedResult 0 intVal
  else scannedResult (if base == sfCodeBase then code % 0x10000 else code) intVal

/-- Reads the class of a character, or a code for formulas that has room for all of Unicode. -/
private partial def fetchWideCode (base : Pointer) : Proc Unit := proc do
  scanUsvNum
  if base == mathCodeBase + 1 then onlySets "mathcode"
  else if base == delCodeBase + 1 then onlySets "delcode"
  else
    let code ← equiv (base + (← curVal.get))
    scannedResult (if base == sfCodeBase then code / 0x10000 else code) intVal
where
  onlySets (name : String) : Proc Unit := proc do
    printErr s!"Can't use \\U{name} as a number (try \\U{name}num)"
    help #[s!"\\U{name} is for setting a {name} from separate values;", s!"use \\U{name}num to access them as single values."]
    error
    scannedResult 0 intVal

/-- §415. Reads a token list, or a font that is asked for by its identifier. -/
private partial def fetchTokens (level m cmd : Int32) : Proc Unit := proc do
  if level != tokVal then
    missingNumber
    scannedResult 0 dimenVal
  else if cmd == toksRegisterCmd then
    if isElement m then scannedResult (← saPtr m) tokVal
    else
      scanRegisterNum
      scannedResult (← registerValue tokVal (← curVal.get)) tokVal
  else if cmd == assignToksCmd then
    scannedResult (← if m == xeTeXInterCharToks.loc then interCharToks (← scanClassPair) else equiv m) tokVal
  else
    backInput
    scanFontIdent
    scannedResult (fontIdBase + (← curVal.get)) identVal

/-- §440. Reads an integer. -/
partial def scanInt : Proc Unit := proc do
  radix.set 0
  let negative ← scanSigns
  let cmd ← curCmd.get
  if (← curTok.get) == alphaToken then scanAlphabeticConstant
  else if cmd >= minInternal && cmd <= maxInternal then scanSomethingInternal intVal false
  else scanNumericConstant
  if negative then curVal.modify (-·)

/-- §433 -/
partial def scanEightBitInt : Proc Unit := proc do
  scanInt
  checkRange 255 "Bad register code" <| if ← isXeTeX.get then "A register code or char class must be between 0 and 255."
    else "A register number must be between 0 and 255."

/-- Reads the number of a register or a class of marks, which can be above 255 in extended mode only. -/
partial def scanRegisterNum : Proc Unit := proc do
  if ← eTeXMode.get then
    scanInt
    checkRange 32767 "Bad register code" "A register number must be between 0 and 32767."
  else scanEightBitInt

/-- §434. Reads the code of a character. Where XeTeX takes only those that have 16 bits, this is it, and otherwise
`scanUsvNum`. -/
partial def scanCharNum : Proc Unit := proc do
  scanInt
  let largest ← maxShortChar
  checkRange largest "Bad character code" s!"A character number must be between 0 and {largest}."

/-- Reads what a code of font `f` is about: a character, or a glyph if it is an OpenType font. -/
partial def scanFontCharacter (f : Int32) : Proc Unit := proc do if ← isOpenType f then scanGlyph f else scanCharNum

/-- §434. Reads the code of a character, which can be any that there is. -/
partial def scanUsvNum : Proc Unit := proc do
  if ← isXeTeX.get then
    scanInt
    checkRange 0x10FFFF "Bad character code" "A Unicode scalar value must be between 0 and \"10FFFF."
  else scanCharNum

/-- Reads two classes of characters, and returns the number of what `\XeTeXinterchartoks` has for them. -/
partial def scanClassPair : Proc Int32 := proc do
  scanClass
  let first ← curVal.get
  scanClass
  return first * charClassIgnored + (← curVal.get)
where
  scanClass : Proc Unit := proc do
    scanInt
    checkRange charClassIgnored "Bad character class"
      "A class for inter-character transitions must be between 0 and 4095."

/-- §435 -/
partial def scanFourBitInt : Proc Unit := proc do
  scanInt
  checkRange 15 "Bad number" "Since I expected to read a number between 0 and 15,"

/-- §435. Reads the number of a family. -/
partial def scanMathFamily : Proc Unit := proc do
  if ← isXeTeX.get then
    scanInt
    checkRange 255 "Bad math family" "Since I expected to read a number between 0 and 255,"
  else scanFourBitInt

/-- §577. Reads something that stands for a font. -/
partial def scanFontIdent : Proc Unit := proc do
  getNonBlank
  let cmd ← curCmd.get
  if cmd == defFontCmd then curVal.set (← curFont.get)
  else if cmd == setFontCmd then curVal.set (← curChr.get)
  else if cmd == defFamilyCmd then
    let m ← curChr.get
    scanMathFamily
    curVal.set (← equiv (m + (← curVal.get)))
  else
    printErr "Missing font identifier"
    help #["I was looking for a control sequence whose", "current meaning has been defined by \\font."]
    backError
    curVal.set nullFont

/-- §578. Reads a parameter's number and a font, and finds the parameter's place in `fontInfo`. -/
partial def findFontDimen (writing : Bool) : Proc Unit := proc do
  scanInt
  let n ← curVal.get
  scanFontIdent
  curVal.set (← placeToRead (← curVal.get) n)
where
  placeToRead (f n : Int32) : Proc Int32 := proc do
    if writing && n <= spaceShrinkCode && n >= spaceCode && (← fontGlue.get f) != null then
      deleteGlueRef (← fontGlue.get f)
      fontGlue.set f null
    let place ← fontParamPlace f n
    if place == (← fmemPtr.get) then reportFewParams f
    return place

/-- §579 -/
private partial def reportFewParams (f : Int32) : Proc Unit := proc do
  printErr "Font "
  printEscStr (← fontIdText f)
  print " has only "
  printInt (← fontParams.get f)
  print " fontdimen parameters"
  help #["To increase the number of font parameters, you must",
    "use \\fontdimen immediately after the \\font is loaded."]
  error

/-- §578. The place in `fontInfo` of parameter `n` of font `f`, or that after all others if the font does not have it. -/
private partial def fontParamPlace (f n : Int32) : Proc Int32 := proc do
  if n > 0 && n <= (← fontParams.get f) then return n + (← paramBase.get f)
  if n <= 0 || f < (← fontPtr.get) then fmemPtr.get else addFontParams f n

/-- §580. Gives the newest font as many parameters as `n`, and returns the place of the last one. -/
private partial def addFontParams (f n : Int32) : Proc Int32 := proc do
  let next ← fmemPtr.get
  if next == (← config (·.fontMemSize)) then overflow "font memory" (← config (·.fontMemSize))
  fontInfo.set next 0
  fmemPtr.set (next + 1)
  let count := (← fontParams.get f) + 1
  fontParams.set f count
  if count == n then return next else addFontParams f n

end

/-- §436 -/
def scanFifteenBitInt : Proc Unit := proc do
  scanInt
  checkRange 0x7FFF "Bad mathchar" "A mathchar number must be between 0 and 32767."

/-- §437 -/
def scanTwentySevenBitInt : Proc Unit := proc do
  scanInt
  checkRange 0x7FFFFFF "Bad delimiter code" "A numeric delimiter code must be between 0 and 2^{27}-1."

/-! ### Numbers that only XeTeX reads -/

/-- Reads the class of a character. -/
def scanCharClass : Proc Unit := proc do
  scanInt
  checkRange charClassIgnored "Bad character class" "A character class must be between 0 and 4096."

/-- Reads the class of a character in a formula, its family and its code, and leaves the math code. -/
def scanMathParts : Proc Unit := proc do
  scanInt
  checkRange 7 "Bad math class" "Since I expected to read a number between 0 and 7,"
  let class_ ← curVal.get
  scanMathFamily
  let family ← curVal.get
  scanUsvNum
  curVal.modify (packMathCode class_ family ·)

/-- Reads the family and the code of a delimiter, and leaves the delimiter code. -/
def scanDelimiterParts : Proc Unit := proc do
  scanMathFamily
  let family ← curVal.get
  scanUsvNum
  curVal.modify (extendedDelCode + family * charLimit + ·)

/-- Reads a math code as one number. -/
def scanMathCodeNum : Proc Unit := proc do
  scanInt
  let code ← curVal.get
  if mathChr code == activeMathCode && code != activeMathCode then
    printErr "Bad active XeTeX math code"
    help #["Since I ignore class and family for active math chars,", "I changed this one to \"1FFFFF."]
    intError code
    curVal.set activeMathCode
  else if mathChr code > 0x10FFFF && mathChr code != activeMathCode then
    printErr "Bad XeTeX math character code"
    help #["Since I expected a character number between 0 and \"10FFFF,", "I changed this one to zero."]
    intError code
    curVal.set 0

/-! ## Dimensions and glue (§447–§463) -/

/-- §451. Replaces glue by its width. -/
private def coerceGlue : Proc Unit := proc do
  if (← curValLevel.get) >= glueVal then
    let p ← curVal.get
    curVal.set (← width p)
    deleteGlueRef p

/-- §449. Reads an internal quantity, and returns whether it is a dimension already rather than a number of units. -/
private def fetchDimen (mu : Bool) : Proc Bool := proc do
  if mu then
    scanSomethingInternal muVal false
    coerceGlue
    let level ← curValLevel.get
    if level == muVal then return true
    if level != intVal then muError
    return false
  scanSomethingInternal dimenVal false
  return (← curValLevel.get) == dimenVal

/-- §452. Reads the digits after a decimal point, and returns the fraction that they stand for. -/
private partial def scanFraction : Proc Scaled := proc do
  getToken
  digits 0 null
where
  /-- `p` holds the `k` digits read so far, the last one first. -/
  digits (k : Int32) (p : Pointer) : Proc Scaled := proc do
    getXToken
    let t ← curTok.get
    if t > zeroToken + 9 || t < zeroToken then
      collect k p
      let f ← roundDecimals k
      if (← curCmd.get) != spacerCmd then backInput
      return f
    if k < 17 then
      let q ← getAvail
      setLink q p
      setInfo q (t - zeroToken)
      digits (k + 1) q
    else digits k p
  collect (k : Int32) (p : Pointer) : Proc Unit := proc do
    if k > 0 then
      dig.set (k - 1) (← info p)
      let rest ← link p
      freeAvail p
      collect (k - 1) rest

/-- §453. Finishes a dimension of `curVal + f / 2¹⁶` points. -/
private def attachFraction (f : Scaled) : Proc Unit := proc do
  let value ← curVal.get
  if value >= 0x4000 then arithError.set true else curVal.set (value * unity + f)

/-- §454. Reads an infinite unit if one comes next. -/
private partial def scanInfiniteUnit : Proc Bool := proc do
  if !(← scanKeyword "fil") then return false
  curOrder.set fil
  moreOrders
  return true
where
  moreOrders : Proc Unit := proc do
    if ← scanKeyword "l" then
      if (← curOrder.get) == filll then
        printErr "Illegal unit of measure ("
        print "replaced by filll)"
        help #["I dddon't go any higher than filll."]
        error
      else curOrder.incr
      moreOrders

/-- Whether there are units that TeX and XeTeX don't have. -/
@[inline] private def hasPdfTeXUnits : TexM Bool := return (← eTeXMode.get) && !(← isXeTeX.get)

/-- §455. Reads a unit that is an internal dimension or depends on the font, and multiplies by it, if one comes next. -/
private def scanInternalUnit (mu : Bool) (f : Scaled) : Proc Bool := proc do
  let value ← curVal.get
  getNonBlank
  let cmd ← curCmd.get
  if cmd >= minInternal && cmd <= maxInternal then
    if mu then
      scanSomethingInternal muVal false
      coerceGlue
      if (← curValLevel.get) != muVal then muError
    else scanSomethingInternal dimenVal false
    multiply value (← curVal.get)
  else
    backInput
    if mu then return false
    if ← scanKeyword "em" then
      let unit ← quad (← curFont.get)
      scanOptionalSpace
      multiply value unit
    else if ← scanKeyword "ex" then
      let unit ← xHeight (← curFont.get)
      scanOptionalSpace
      multiply value unit
    else if ← if ← hasPdfTeXUnits then scanKeyword "px" else pure false then
      let unit ← pdfPxDimen.get
      scanOptionalSpace
      multiply value unit
    else return false
where
  multiply (value unit : Int32) : Proc Bool := proc do
    curVal.set (← nxPlusY value unit (← xnOverD unit f 0x10000))
    return true

/-- §457, §458. Multiplies `curVal + f / 2¹⁶` by `num / denom`, and returns the new fraction. -/
private def convertUnit (f num denom : Int32) : Proc Scaled := proc do
  let value ← xnOverD (← curVal.get) num denom
  let f := (num * f + 0x10000 * (← remainder.get)) / denom
  curVal.set (value + f / 0x10000)
  return f % 0x10000

/-- §458. Units of measure, as fractions of a point. -/
private def physicalUnits : List (String × Int32 × Int32) :=
  [("in", 7227, 100), ("pc", 12, 1), ("cm", 7227, 254), ("mm", 7227, 2540), ("bp", 7227, 7200), ("dd", 1238, 1157),
    ("cc", 14856, 1157)]

/-- The new didot point and cicero, which XeTeX does not have. -/
private def newDidotUnits : List (String × Int32 × Int32) := [("nd", 685, 642), ("nc", 1370, 107)]

/-- §457–§459. Reads a unit of measure, and multiplies by it. -/
private def scanPhysicalUnit (f : Scaled) : Proc Unit := proc do
  let mut f := f
  if ← scanKeyword "true" then
    prepareMag
    if (← mag.get) != 1000 then f := ← convertUnit f 1000 (← mag.get)
  if ← scanKeyword "pt" then return ← attachFraction f
  let isExtended ← hasPdfTeXUnits
  for (unit, num, denom) in if isExtended then physicalUnits ++ newDidotUnits else physicalUnits do
    if ← scanKeyword unit then return ← attachFraction (← convertUnit f num denom)
  if ← scanKeyword "sp" then return
  printErr "Illegal unit of measure ("
  print "pt inserted)"
  help #["Dimensions can be in units of em, ex, in, pt, pc,",
    if isExtended then "cm, mm, dd, cc, nd, nc, bp, or sp; but yours is a new one!"
    else "cm, mm, dd, cc, bp, or sp; but yours is a new one!",
    "I'll assume that you meant to say pt, for printer's points.",
    "To recover gracefully from this error, it's best to",
    "delete the erroneous units; e.g., type `2' to delete",
    "two letters. (See Chapter 27 of The TeXbook.)"]
  error
  attachFraction f

/-- §456. Reads the unit of math glue. -/
private def scanMathUnit (f : Scaled) : Proc Unit := proc do
  if !(← scanKeyword "mu") then
    printErr "Illegal unit of measure ("
    print "mu inserted)"
    help #["The unit of measurement in math glue must be mu.",
      "To recover gracefully from this error, it's best to",
      "delete the erroneous units; e.g., type `2' to delete",
      "two letters. (See Chapter 27 of The TeXbook.)"]
    error
  attachFraction f

/-- §448, §460. Gives a dimension its sign, or replaces it if it is out of range. -/
private def attachSign (negative : Bool) : Proc Unit := proc do
  if (← arithError.get) || abs (← curVal.get) >= 0x40000000 then
    printErr "Dimension too large"
    help #["I can't work with sizes bigger than about 19 feet.", "Continue and I'll use the largest value I can."]
    error
    curVal.set maxDimen
    arithError.set false
  if negative then curVal.modify (-·)

/-- §448. Reads the units of `curVal + f / 2¹⁶`. -/
private def scanUnits (mu inf negative : Bool) (f : Scaled) : Proc Unit := proc do
  let value ← curVal.get
  let negative := if value < 0 then !negative else negative
  if value < 0 then curVal.set (-value)
  if ← if inf then scanInfiniteUnit else pure false then
    attachFraction f
    scanOptionalSpace
  else if !(← scanInternalUnit mu f) then
    if mu then scanMathUnit f else scanPhysicalUnit f
    scanOptionalSpace
  attachSign negative

/-- §448. Reads the number before a unit into `curVal`, and returns its fraction. -/
@[inline] private def scanAmount : Proc Scaled := proc do
  backInput
  if isPoint (← curTok.get) then
    radix.set 10
    curVal.set 0
  else scanInt
  let t ← curTok.get
  if (← radix.get) == 10 && isPoint t then scanFraction else pure 0
where
  isPoint (t : Int32) : Bool := t == pointToken || t == continentalPointToken

/-- §448. Reads a dimension: in math units if `mu`, perhaps infinite if `inf`, and only its units if `shortcut`. -/
def scanDimen (mu inf shortcut : Bool) : Proc Unit := proc do
  arithError.set false
  curOrder.set normal
  if shortcut then scanUnits mu inf false 0
  else
    let negative ← scanSigns
    let cmd ← curCmd.get
    if cmd >= minInternal && cmd <= maxInternal then
      if ← fetchDimen mu then attachSign negative else scanUnits mu inf negative 0
    else scanUnits mu inf negative (← scanAmount)

/-- §448 -/
def scanNormalDimen : Proc Unit := scanDimen false false false

/-- Reads a number that can have a fraction, in multiples of 1/65536. A dimension counts in points. -/
def scanDecimal : Proc Unit := proc do
  arithError.set false
  let negative ← scanSigns
  let cmd ← curCmd.get
  let isInternal := cmd >= minInternal && cmd <= maxInternal
  if ← if isInternal then fetchDimen false else pure false then attachSign negative
  else
    let f ← if isInternal then pure 0 else scanAmount
    let value ← curVal.get
    curVal.set (abs value)
    attachFraction f
    attachSign (if value < 0 then !negative else negative)

/-- §461. Reads glue of level `glueVal` or `muVal`. -/
def scanGlue (level : Int32) : Proc Unit := proc do
  let mu := level == muVal
  let negative ← scanSigns
  let cmd ← curCmd.get
  if cmd >= minInternal && cmd <= maxInternal then
    scanSomethingInternal level negative
    let found ← curValLevel.get
    if found >= glueVal then
      if found != level then muError
      return
    if found == intVal then scanDimen mu false true
    else if mu then muError
  else
    backInput
    scanDimen mu false false
    if negative then curVal.modify (-·)
  let q ← newSpec zeroGlue
  setWidth q (← curVal.get)
  if ← scanKeyword "plus" then
    scanDimen mu true false
    setStretch q (← curVal.get)
    setStretchOrder q (← curOrder.get)
  if ← scanKeyword "minus" then
    scanDimen mu true false
    setShrink q (← curVal.get)
    setShrinkOrder q (← curOrder.get)
  curVal.set q

/-- §463. The thickness of a rule that does not give one: 0.4pt. -/
abbrev defaultRule : Scaled := 26214

/-- §463. Reads the dimensions of a rule, and returns it. -/
partial def scanRuleSpec : Proc Pointer := proc do
  let q ← newRule
  if (← curCmd.get) == vruleCmd then setWidth q defaultRule
  else
    setHeight q defaultRule
    setDepth q 0
  dimensions q
  return q
where
  dimensions (q : Pointer) : Proc Unit := proc do
    if ← scanKeyword "width" then
      scanNormalDimen
      setWidth q (← curVal.get)
      dimensions q
    else if ← scanKeyword "height" then
      scanNormalDimen
      setHeight q (← curVal.get)
      dimensions q
    else if ← scanKeyword "depth" then
      scanNormalDimen
      setDepth q (← curVal.get)
      dimensions q

end Tex.Engine
