import Tex.Engine.Files

/-!
# Starting values

A job starts with every cell zero, so only what differs from that is set here.
-/

namespace Tex.Engine

/-- §8. Gives the variables that a format does not save their first values. -/
def initializeVariables : Proc Unit := proc do
  interaction.set errorStopMode
  deletionsAllowed.set true
  setBoxAllowed.set true
  errorCount.set 0
  nestPtr.set 0
  maxNestStack.set 0
  mode.set vmode
  head.set (← contribHead)
  tail.set (← contribHead)
  prevDepth.set ignoreDepth
  modeLine.set 0
  prevGraf.set 0
  shownMode.set 0
  pageContents.set empty
  pageTail.set (← pageHead)
  lastGlue.set maxHalfword
  noNewControlSequence.set true
  savePtr.set 0
  curLevel.set levelOne
  curGroup.set bottomLevel
  curBoundary.set 0
  maxSaveStack.set 0
  for k in upTo 0 16 do readOpen.set k closed
  lastBop.set (-1)
  curS.set (-1)
  let size ← config (·.dviBufSize)
  halfBuf.set (size / 2)
  dviLimit.set size
  maxHyphChar.set 256

/-- §222–§250. Gives every entry of `eqtb` its first meaning. Those of characters that pdfTeX does not have stay zero. -/
private def initializeEquivalents : Proc Unit := proc do
  let fill (first last type level value : Int32) : TexM Unit := do
    for k in upTo first last do
      setEqKind k type level
      setEquiv k value
  let lastChar ← maxChar
  for base in [activeBase, singleBase] do fill base (base + lastChar) undefinedCsCmd levelZero null
  fill nullCs undefinedControlSequence undefinedCsCmd levelZero null
  fill glueBase (localBase - 1) glueRefCmd levelOne zeroGlue
  setGlueRefCount zeroGlue ((← glueRefCount zeroGlue) + localBase - glueBase)
  fill parShapePtr.loc parShapePtr.loc shapeRefCmd levelOne null
  fill outputRoutine.loc (boxBase - 1) undefinedCsCmd levelZero null
  fill boxBase (curFontLoc - 1) boxRefCmd levelOne null
  fill curFontLoc (catCodeBase - 1) dataCmd levelOne nullFont
  for base in [catCodeBase, lcCodeBase, ucCodeBase, sfCodeBase, mathCodeBase] do
    fill base (base + lastChar) dataCmd levelOne 0
  for k in upTo 0 lastChar do
    setEquiv (catCodeBase + k) otherCharCmd
    setEquiv (mathCodeBase + k) k
    setEquiv (sfCodeBase + k) 1000
    setEquiv (delCodeBase + k) (-1)
  setEquiv (delCodeBase + '.') 0
  setEquiv (catCodeBase + carriageReturn) carRetCmd
  setEquiv (catCodeBase + ' ') spacerCmd
  setEquiv (catCodeBase + '\\') escapeCmd
  setEquiv (catCodeBase + '%') commentCmd
  setEquiv (catCodeBase + invalidCode) invalidCharCmd
  setEquiv (catCodeBase + nullCode) ignoreCmd
  for k in upTo '0' '9' do setEquiv (mathCodeBase + k) (packMathCode varClass 0 k)
  for upperCase in upTo 'A' 'Z' do
    let lowerCase := upperCase + 'a' - 'A'
    for k in [upperCase, lowerCase] do
      setEquiv (catCodeBase + k) letterCmd
      setEquiv (mathCodeBase + k) (packMathCode varClass 1 k)
      setEquiv (lcCodeBase + k) lowerCase
      setEquiv (ucCodeBase + k) upperCase
    setEquiv (sfCodeBase + upperCase) 999
  mag.set 1000
  tolerance.set 10000
  hangAfter.set 1
  maxDeadCycles.set 25
  escapeChar.set '\\'
  endLineChar.set carriageReturn
  for size in [pdfIgnoredDimen, pdfFirstLineHeight, pdfLastLineDepth, pdfEachLineHeight, pdfEachLineDepth] do
    size.set ignoreDepth
  showStream.set (-1)

/-- §1336. Puts the primitives into the hash table, and a permanent copy of some of them out of its reach. -/
private def initializePrimitives : Proc Unit := proc do
  noNewControlSequence.set false
  for primitive in primitives do
    let p ← definePrimitive primitive
    let keep (copy : Pointer) : TexM Unit := do
      setText copy (← text p)
      copyEqtb copy p
    match primitive.name with
    | "par" =>
      parLoc.set p
      parToken.set (csTokenFlag + p)
    | "write" => writeLoc.set p
    | "endgroup" => keep frozenEndGroup
    | "relax" => keep frozenRelax
    | "fi" => keep frozenFi
    | "nullfont" => keep frozenNullFont
    | "cr" => keep frozenCr
    | "right" => keep frozenRight
    | _ => pure ()
  noNewControlSequence.set true

/-- Enters e-TeX's extended mode, which also has the primitives of pdfTeX or XeTeX. Their parameters get the values that they
have in a new pdfTeX or XeTeX. -/
def enterExtendedMode : Proc Unit := proc do
  eTeXMode.set true
  noNewControlSequence.set false
  for primitive in eTeXPrimitives ++ (← ownPrimitives) do discard (definePrimitive primitive)
  noNewControlSequence.set true
  if ← isXeTeX.get then
    xeTeXHyphenatableLength.set 63
    return
  let inch := 4736287
  for (param, value) in [(pdfCompressLevel, 9), (pdfDecimalDigits, 3), (pdfImageResolution, 72),
      (pdfMajorVersion, 1), (pdfMinorVersion, 4), (pdfGamma, 1000), (pdfImageGamma, 2200), (pdfImageHiColor, 1),
      (pdfHOrigin, inch), (pdfVOrigin, inch), (pdfPxDimen, 65782)] do param.set value

/-- §8. Sets up the tables that INITEX starts from and other jobs find in their format. -/
def initializeTables : Proc Unit := proc do
  isXeTeX.set (← config (·.isXeTeX))
  strPtr.set 0
  poolPtr.set 0
  makePermanentStrings
  initializeMemory
  setInfo (← omitTemplate) endTemplateToken
  setLink (← endSpan) (maxQuarterword + 1)
  setInfo (← endSpan) null
  setKind (← activeHead) 1 0
  setInfo ((← activeHead) + 1) maxHalfword
  setKind (← pageInsHead) 1 255
  setLink (← pageInsHead) (← pageInsHead)
  setKind (← pageHead) glueNode normal
  initializeEquivalents
  hashUsed.set (hashBase + (← config (·.hashSize)))
  csCount.set 0
  setEqKind frozenDontExpand dontExpandCmd levelZero
  setText frozenDontExpand (← stringNumber "notexpanded:")
  setEqKind frozenPrimitive dontExpandCmd levelZero
  setText frozenPrimitive (← stringNumber (← primitiveOfPrimitive))
  fontPtr.set nullFont
  fmemPtr.set 7
  fontName.set nullFont (← stringNumber "nullfont")
  fontArea.set nullFont emptyString
  hyphenChar.set nullFont '-'
  skewChar.set nullFont (-1)
  bcharLabel.set nullFont nonAddress
  fontBchar.set nullFont nonChar
  fontFalseBchar.set nullFont nonChar
  fontBc.set nullFont 1
  fontEc.set nullFont 0
  fontParams.set nullFont 7
  paramBase.set nullFont (-1)
  trieNotReady.set true
  setText frozenProtection (← stringNumber "inaccessible")
  formatIdent.set (← stringNumber " (INITEX)")
  setText endWrite (← stringNumber "endwrite")
  setEqKind endWrite outerCallCmd levelOne
  setEquiv endWrite null
  initializePrimitives
  let endTemplate ← stringNumber "endtemplate"
  setText frozenEndTemplate endTemplate
  setText frozenEndv endTemplate
  setEqKind frozenEndv endvCmd levelOne
  setEquiv frozenEndv (← nullList)
  setEqKind frozenEndTemplate endTemplateCmd levelOne
  setEquiv frozenEndTemplate (← nullList)
  initStrPtr.set (← strPtr.get)
  initPoolPtr.set (← poolPtr.get)

end Tex.Engine
