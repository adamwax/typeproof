import Tex.Engine.Codes

/-!
# Where everything is

`tex.web` declares its variables section by section. Here they are together, because each one is a fixed range of
the cells of the `Memory`: the globals, then the tables whose capacity is a constant, then `mem`, whose size the `Config`
decides, and last the tables that only INITEX needs.
-/

namespace Tex.Engine

layout from 0
  /-- §30. The first unused position in `buffer`, and the end of the line just read. -/
  (first last maxBufStack : Int32)
  /-- §39 -/
  (poolPtr strPtr initPoolPtr initStrPtr : Int32)
  /-- §54. Where to print, how many characters were printed, and how long the current lines are. -/
  (selector tally termOffset fileOffset : Int32)
  /-- §54. Thresholds for the pseudoprinting that `showContext` does. -/
  (trickCount firstCount : Int32)
  /-- §54. Digits of a number being printed or scanned, the least significant first. -/
  (dig : Int32[23])
  /-- §73–§79 -/
  (interaction history errorCount : Int32)
  (deletionsAllowed setBoxAllowed useErrHelp : Bool)
  /-- §104 -/
  (arithError : Bool)
  (remainder : Int32)
  /-- §115–§124. The state of the two memory allocators. -/
  (tempPtr loMemMax hiMemMin varUsed dynUsed avail memEnd rover : Int32)
  /-- §173, §181 -/
  (fontInShortDisplay depthThreshold breadthMax : Int32)
  /-- §213 -/
  (nestPtr maxNestStack shownMode : Int32)
  /-- §213. `cur_list`. The two halves of `aux` are its `sc`, `int` or `rh` and its `lh`. -/
  (mode head tail prevGraf modeLine auxRight auxLeft eTeXAux : Int32)
  /-- §246 -/
  (oldSetting : Int32)
  /-- §256 -/
  (hashUsed csCount : Int32)
  (noNewControlSequence : Bool)
  /-- §271 -/
  (savePtr maxSaveStack curLevel curGroup curBoundary : Int32)
  /-- §286 -/
  (magSet : Int32)
  /-- §297 -/
  (curCmd curChr curCs curTok : Int32)
  /-- §301 -/
  (inputPtr maxInStack : Int32)
  /-- §302. `cur_input`. -/
  (state index start loc limit name : Int32)
  /-- §304 -/
  (inOpen openParens line : Int32)
  /-- §305 -/
  (scannerStatus warningIndex defRef : Int32)
  /-- §308–§310 -/
  (paramPtr maxParamStack alignState basePtr : Int32)
  /-- §333 -/
  (parLoc parToken : Int32)
  /-- §361 -/
  (forceEof : Bool)
  /-- §382 -/
  (curMark : Int32[5])
  /-- §387 -/
  (longState : Int32)
  /-- §388 -/
  (pstack : Int32[9])
  /-- §410, §438, §447 -/
  (curVal curValLevel radix curOrder : Int32)
  /-- §480 -/
  (readOpen : Int32[17])
  /-- §489, §493 -/
  (condPtr ifLimit curIf ifLine skipLine : Int32)
  /-- §512, §513 -/
  (curName curArea curExt areaDelimiter extDelimiter : Int32)
  /-- §527 -/
  (nameInProgress logOpened : Bool)
  (jobName : Int32)
  /-- §532 -/
  (outputFileName logName : Int32)
  /-- §549 -/
  (fmemPtr fontPtr : Int32)
  /-- §592 -/
  (totalPages maxV maxH maxPush lastBop deadCycles : Int32)
  (doingLeaders : Bool)
  (ruleHt ruleDp ruleWd : Int32)
  /-- §595 -/
  (halfBuf dviLimit dviPtr dviOffset dviGone : Int32)
  /-- §605, §616 -/
  (downPtr rightPtr dviH dviV curH curV dviF curS : Int32)
  /-- §646 -/
  (totalStretch totalShrink : Int32[4])
  (lastBadness adjustTail packBeginLine : Int32)
  /-- What `\vadjust pre` puts before a line, a display or a row: the first and last node, which are null if there is
  nothing. The second list collects it from the entries of a row. -/
  (preAdjust preAdjustRow : Int32[2])
  /-- §719, §724 -/
  (curMlist curStyle curSize curMu : Int32)
  (mlistPenalties : Bool)
  (curF curC curI : Int32)
  /-- §770 -/
  (curAlign curSpan curLoop alignPtr curHead curTail : Int32)
  /-- §814, §821 -/
  (justBox passive printedNode passNumber : Int32)
  /-- §823. Entry 1 is the width, entries 2 to 5 the stretch of each order, and entry 6 the shrink. Entries 7 and 8 are how
  much wider and how much narrower the characters can become. -/
  (activeWidth curActiveWidth background breakWidth : Int32[9])
  /-- §825, §828 -/
  (noShrinkErrorYet secondPass finalPass : Bool)
  (curP threshold : Int32)
  /-- §833. Indexed by fitness class. -/
  (minimalDemerits bestPlace bestPlLine : Int32[4])
  (minimumDemerits : Int32)
  /-- §839. Entries 1, 7 and 8 are for the text that a break in the discretionary at `curP` puts before it. -/
  (discWidth : Int32[9])
  /-- §847 -/
  (easyLine lastSpecialLine firstWidth secondWidth firstIndent secondIndent : Int32)
  /-- §872 -/
  (bestBet fewestDemerits bestLine actualLooseness lineDiff : Int32)
  /-- §892, §900 -/
  (hn ha hb hf hyfChar curLang initCurLang lHyf rHyf initLHyf initRHyf hyfBchar initList hyphenPassed : Int32)
  (initLig initLft : Bool)
  /-- §907 -/
  (curL curR curQ ligStack : Int32)
  (ligaturePresent lftHit rtHit : Bool)
  /-- §926, §943, §947, §950 -/
  (hyphCount trieOpPtr triePtr trieMax : Int32)
  /-- A number above those of all letters that are in the patterns. In pdfTeX it is always 256. -/
  (maxHyphChar : Int32)
  (trieNotReady : Bool)
  /-- §971 -/
  (bestHeightPlusDepth : Int32)
  /-- §980 -/
  (pageTail pageContents pageMaxDepth bestPageBreak leastPageCost bestSize : Int32)
  /-- §982 -/
  (pageSoFar : Int32[8])
  (lastGlue lastPenalty lastKern insertPenalties : Int32)
  /-- §989 -/
  (outputActive : Bool)
  /-- §1032 -/
  (mainF mainI mainJ mainK mainP mainS bchar falseBchar : Int32)
  (cancelBoundary insDisc : Bool)
  /-- The `\XeTeXcharclass` of the last character, and what counts as the class before the next one. -/
  (spaceClass prevClass : Int32)
  /-- Whether `\XeTeXinterchartoks` is on for the current run of characters. -/
  (checksClasses : Bool)
  /-- Whether `\pdfprependkern` or `\pdfappendkern` is on for the current run of characters. -/
  (hasCharacterKerns : Bool)
  /-- §1074, §1266 -/
  (curBox afterToken : Int32)
  /-- §1281 -/
  (longHelpSeen : Bool)
  /-- §1299 -/
  (formatIdent : Int32)
  /-- §1342, §1345. Nonzero for each `\write` stream that is open; 16 and 17 never are. -/
  (writeOpen : Int32[18])
  (writeLoc : Int32)
  /-- Whether this is e-TeX's extended mode, in which its primitives exist. -/
  (eTeXMode : Bool)
  /-- Whether this is XeTeX, whose characters are those of Unicode. Otherwise it is pdfTeX. -/
  (isXeTeX : Bool)
  /-- The roots of the sparse arrays, by the type of what they hold. -/
  (saRoot : Int32[8])
  /-- The sparse array elements to restore at the end of the group at level `saLevel`. -/
  (saChain saLevel : Int32)
  /-- The files that `\scantokens` is reading, the innermost first. -/
  (pseudoFiles : Int32)
  /-- How deep expansions are nested. -/
  (expandDepthCount : Int32)
  /-- Whether the name of a control sequence is being read, for `\ifincsname`. -/
  (isInCsName : Bool)
  /-- The quotation mark that is open in the file name that is being read, -1 in braces, or 0; and whether the last name that
  was read had any. -/
  (nameQuote : Int32)
  (isNameQuoted : Bool)
  /-- What `\savingvdiscards` keeps: the last and the first node from the page builder, and the first from `\vsplit`. -/
  (discPtr : Int32[4])
  /-- §982 -/
  (lastNodeType : Int32)
  /-- The ends that are missing for the text directions that started, the innermost first; how many did not match; and
  whether text now runs from right to left. -/
  (lrPtr lrProblems curDir : Int32)
  /-- §819. For `\lastlinefit`: the size of active nodes, the glue that fills the last line and its infinite stretch,
  and how much each best line lacks or has too much, with its finite stretch or shrink. -/
  (doLastLineFit : Bool)
  (activeSize lastLineFill : Int32)
  (fillWidth : Int32[3])
  (bestPlShort bestPlGlue : Int32[4])
  /-- §891, §950. Where the hyphenation codes of the current language start in `trie`, and where those of all do. -/
  (hyphIndex hyphStart : Int32)
  /-- What the operands from `pdfTeXVersionCode` on of `lastItemCmd` give. -/
  (pdfItems : Int32[14])
  /-- Whether pages go to a PDF rather than a DVI file, as those of XeTeX always do. `\pdfoutput` decides that when the first one
  is shipped out. -/
  (isPdfOutput : Bool)
  /-- The place on the paper from which the coordinates of the page that is being shipped out count. -/
  (paperH paperV : Int32)
  /-- How many tables `fontCodes` has. -/
  (codeTables : Int32)
  /-- Whether characters in the margin count when breaks are chosen. -/
  (countsProtrusion : Bool)
  /-- The last character before the present place in the paragraph, or null if something else comes after it; and how many
  passive nodes there were then. -/
  (lastCharacter breaksBefore : Int32)
  /-- The last character of a line that ends at `curP`, and the largest `serial` of a break that comes before it. -/
  (endCharacter endSerial : Int32)
  /-- Whether the characters can become wider or narrower when breaks are chosen, and the size of delta nodes, which are
  larger then. -/
  (countsExpansion : Bool)
  (deltaSize : Int32)
  /-- In what steps the characters of the paragraph become wider or narrower, and how much at most in each direction. These
  are in thousandths, and 0 as long as no font has said so. -/
  (paragraphStep paragraphStretch paragraphShrink : Int32)
  /-- Whether the pages say where everything on them was read. -/
  (marksSources : Bool)
  /-- The place where the current line starts, 0 if it is not from a file of the project, or `ownSource` if the job has
  written the file. -/
  (curSource : Int32)
  /-- The word of `mem` that the last token was in. It is null for a token from a line, whose place is that of this word. -/
  (lastToken : Int32)
  /-- The last active character that the author wrote, and its place. -/
  (lastActive lastActivePlace : Int32)
  /-- Whether what is printed of token lists keeps where they were read, because it will be read again. -/
  (keepsOrigins : Bool)
  /-- Where the next thing on the page was read, unless a `Mark.source` says something else, and the first place that is not
  on the same line. -/
  (nextPlace lineLimit : Int32)
  /-- Whether the job writes a SyncTeX file. -/
  (writesSynctex : Bool)
  /-- The number of the file being read, or 0 if the input is from no file, and how many files have a number. -/
  (curFile syncFiles : Int32)
  /-- How many records the SyncTeX file has, where its last part starts, and where the page that is being shipped out
  does, which is 0 if there is none. -/
  (syncCount syncAnchor syncPage : Int32)
  /-- How many forms are being shipped out, one in the other. -/
  (syncForms : Int32)
  /-- Whether the SyncTeX file says how to read its numbers, and whether it has any boxes. -/
  (hasSyncSettings hasSyncBoxes : Bool)
  /-- The last node that SyncTeX has seen, its source and its place, and whether it is a kern without a record. -/
  (syncNode syncFile syncLine syncH syncV : Int32)
  (isKernWaiting : Bool)
  /-- How often the job still passes by before it calls `Env.watch?`. It is 0 if there is nothing to call. -/
  (untilWatch : Int32)
then globalsEnd

example : globalsEnd.toNat ≤ globalCells := by decide

layout from 2048
  /-- §30. The lines being read, from the outermost file to the innermost. -/
  (buffer : Int32[200001])
  /-- §39. The start of each string in `strPool`; the string being built starts at `strStart.get strPtr`. -/
  (strStart : Int32[600001])
  /-- §39. The characters of all strings, four to a cell. -/
  (strPool : Int32[1800000])
  /-- §54 -/
  (trickBuf : Int32[256])
  /-- §213. Suspended semantic levels, eight cells each, in the order of `mode` to `eTeXAux`. -/
  (nest : Int32[8 * 1001])
  /-- §253. Two cells to an entry, encoded like a word of `mem`; the integer regions use only the right half. -/
  (eqtb : Int32[2 * 9600000])
  /-- §253. How far the levels of the entries from `intBase` on, which are integers and dimensions, are above `levelOne`. -/
  (xeqLevel : Int32[1120000])
  /-- §256. Two cells to an entry, `text` and `next`, starting at `hashBase`. -/
  (hash : Int32[2 * 690000])
  /-- §271. Two cells to an entry. -/
  (saveStack : Int32[2 * 200001])
  /-- §301. Suspended input levels, eight cells each, in the order of `state` to `name`. -/
  (inputStack : Int32[8 * 10001])
  /-- For each input level, the place that its tokens count as read at if they have none of their own. -/
  (levelPlaces : Int32[10001])
  /-- §304. For each open file, the line that was being read before in the file around it, and the two numbers of that. -/
  (lineStack fileStack sourceStack : Int32[256])
  /-- For each open file, whether `\everyeof` has been read, and the group and conditional it started in. -/
  (eofSeen grpStack ifStack : Int32[256])
  /-- §308 -/
  (paramStack : Int32[20010])
  /-- §549, §550. `fontCells` cells to a font; see `FontField`. -/
  (fonts : Int32[64 * 9001])
  /-- What pdfTeX's primitives say about the characters of fonts, 256 cells to a table. The tables count from 1. -/
  (fontCodes : Int32[256 * 4096])
  /-- Fonts that `expandedFont` has found. An entry has a number for the font and the change that were asked for, and the font. -/
  (knownFonts : Int32[2 * 512])
  /-- §549. Widths, heights, kerns, parameters and other data of all fonts, one cell to a word. -/
  (fontInfo : Int32[8000000])
  /-- §595 -/
  (dviBuf : Int32[16400])
  /-- §921. Two cells to an entry: `trie_link`, and `trie_op` over `trie_char`. -/
  (trie : Int32[2 * 1100001])
  (hyfDistance hyfNum hyfNext : Int32[35112])
  (opStart : Int32[256])
  /-- §926 -/
  (hyphWord hyphList : Int32[8192])
  /-- §892, §900. The word that is being hyphenated. In pdfTeX it has no more than 63 letters. -/
  (hc : Int32[4099])
  (hu hyf : Int32[4098])
  /-- Where the characters in `hu` were read. -/
  (huPlaces : Int32[4098])
  /-- §943. `trieOpHash` holds `trie_op_hash[k]` at `k + trieOpSize`. -/
  (trieOpHash : Int32[70223])
  (trieOpLang trieOpVal : Int32[35112])
  (trieUsed : Int32[256])
  /-- For each character in `buffer`, at which byte of its line it starts. That is only so in XeTeX, if the job wants to know
  where everything was read. -/
  (columns : Int32[200001])
  /-- For each word of `mem`, where what it has comes from, if the job wants to know. -/
  (places : Int32[5000001])
then memAt

example : 2 * eqtbEnd.toNatClampNeg ≤ eqtb.size ∧ (eqtbEnd - intBase).toNatClampNeg ≤ xeqLevel.size := by decide

/-- How many cells each font has in `fonts`. -/
abbrev fontCells : UInt32 := 64

example : fonts.size = fontCells.toNat * 9001 := by decide

example : places.size = ({} : Config).memMax.toNatClampNeg + 1 := by decide

/-- One of the values stored for every font. -/
structure FontField where
  offset : UInt32

namespace FontField
@[always_inline, inline] def get (x : FontField) (f : Int32) : TexM Int32 :=
  readCell (fonts.base + fontCells * f.toUInt32 + x.offset)
@[always_inline, inline] def set (x : FontField) (f v : Int32) : TexM Unit :=
  writeCell (fonts.base + fontCells * f.toUInt32 + x.offset) v
end FontField

/-- §549 -/
abbrev fontCheck : FontField := ⟨0⟩
abbrev fontSize : FontField := ⟨1⟩
abbrev fontDsize : FontField := ⟨2⟩
abbrev fontParams : FontField := ⟨3⟩
abbrev fontName : FontField := ⟨4⟩
abbrev fontArea : FontField := ⟨5⟩
abbrev fontBc : FontField := ⟨6⟩
abbrev fontEc : FontField := ⟨7⟩
abbrev fontGlue : FontField := ⟨8⟩
/-- §549. Nonzero once the font is defined in the DVI file. -/
abbrev fontUsed : FontField := ⟨9⟩
abbrev hyphenChar : FontField := ⟨10⟩
abbrev skewChar : FontField := ⟨11⟩
abbrev bcharLabel : FontField := ⟨12⟩
abbrev fontBchar : FontField := ⟨13⟩
abbrev fontFalseBchar : FontField := ⟨14⟩
/-- §550 -/
abbrev charBase : FontField := ⟨15⟩
abbrev widthBase : FontField := ⟨16⟩
abbrev heightBase : FontField := ⟨17⟩
abbrev depthBase : FontField := ⟨18⟩
abbrev italicBase : FontField := ⟨19⟩
abbrev ligKernBase : FontField := ⟨20⟩
abbrev kernBase : FontField := ⟨21⟩
abbrev extenBase : FontField := ⟨22⟩
abbrev paramBase : FontField := ⟨23⟩
/-- For a letterspaced font, the font that its characters are from, and how far each is from where it would start there.
Other fonts have `nullFont` here. -/
abbrev spacedFont : FontField := ⟨24⟩
abbrev letterShift : FontField := ⟨25⟩
/-- The number of the table in `fontCodes` for the code `lpCode`, or 0. Those for the next seven codes follow. -/
abbrev lpTable : FontField := ⟨26⟩
/-- In what steps the characters of a font can become wider or narrower, in thousandths, or 0 if `\pdffontexpand` has not
been used on it; and the fonts that have them as wide and as narrow as possible, if they can change in that direction. -/
abbrev expandStep : FontField := ⟨34⟩
abbrev widestFont : FontField := ⟨35⟩
abbrev narrowestFont : FontField := ⟨36⟩
/-- For a font that has the characters of another one with a different width: that font, and how much wider they are, in
thousandths. -/
abbrev originalFont : FontField := ⟨37⟩
abbrev expansion : FontField := ⟨38⟩
/-- The first of the fonts that have been made from a font like that, and in these the next one. -/
abbrev nextExpanded : FontField := ⟨39⟩
/-- 1 for an OpenType font, or 2 if it is one for mathematics. XeTeX sets its words as a whole, so it has no characters for the
rest of the engine. -/
abbrev openType : FontField := ⟨40⟩
@[inline] def isOpenType (f : Int32) : TexM Bool := return (← openType.get f) != 0
@[inline] def isMathFont (f : Int32) : TexM Bool := return (← openType.get f) == 2

/-! ## The table of equivalents -/

/-- §221. The value of an entry: a pointer, a small code, an integer or a dimension. -/
@[always_inline, inline] def equiv (p : Pointer) : TexM Int32 := readCell (eqtb.base + 2 * p.toUInt32)
@[always_inline, inline] def setEquiv (p : Pointer) (v : Int32) : TexM Unit :=
  writeCell (eqtb.base + 2 * p.toUInt32) v

/-- An entry of `eqtb` that has a name of its own. -/
structure Param where
  loc : Pointer

namespace Param
@[always_inline, inline] def get (p : Param) : TexM Int32 := equiv p.loc
@[always_inline, inline] def set (p : Param) (v : Int32) : TexM Unit := setEquiv p.loc v
@[always_inline, inline] def modify (p : Param) (f : Int32 → Int32) : TexM Unit := do p.set (f (← p.get))
end Param

open Lean in
/-- `parameters intBase a b` declares the `eqtb` entries `a` at `intBase` and `b` at `intBase + 1`. Their names without
capitals are in `intBase.names`. -/
macro doc:(docComment)? "parameters " base:ident names:ident* : command => do
  let mut commands := #[]
  let mut code := 0
  for name in names do
    commands := commands.push (← `($[$doc:docComment]? abbrev $name : Param := ⟨$base + $(quote code)⟩))
    code := code + 1
  let list := mkIdentFrom base (base.getId ++ `names)
  let plain := names.toList.map (·.getId.toString.toLower)
  return ⟨mkNullNode (commands.push (← `(noncomputable def $list : List String := $(quote plain))))⟩

/-- §224 -/
parameters glueBase
  lineSkip baselineSkip parSkip aboveDisplaySkip belowDisplaySkip aboveDisplayShortSkip belowDisplayShortSkip
  leftSkip rightSkip topSkip splitTopSkip tabSkip spaceSkip xspaceSkip parFillSkip thinMuSkip medMuSkip thickMuSkip
parameters xeTeXGlueBase xeTeXLinebreakSkip

/-- §230 -/
parameters localBase
  parShapePtr outputRoutine everyPar everyMath everyDisplay everyHbox everyVbox everyJob everyCr errHelp
parameters eTeXToksBase everyEof
parameters pdfTeXToksBase pdfPageAttr pdfPageResources pdfPagesAttr pdfPkMode
/-- What `\XeTeXinterchartoks` stands for. Its token lists are in a sparse array. -/
parameters xeTeXToksBase xeTeXInterCharToks
/-- §230. Arrays of penalties, in the format of `parShapePtr`. -/
parameters eTeXPenaltiesBase interLinePenalties clubPenalties widowPenalties displayWidowPenalties

/-- §230. The current font outside math mode. -/
parameters curFontLoc curFont

/-- §236 -/
parameters intBase
  pretolerance tolerance linePenalty hyphenPenalty exHyphenPenalty clubPenalty widowPenalty displayWidowPenalty
  brokenPenalty binOpPenalty relPenalty preDisplayPenalty postDisplayPenalty interLinePenalty doubleHyphenDemerits
  finalHyphenDemerits adjDemerits mag delimiterFactor looseness time day month year showBoxBreadth showBoxDepth
  hbadness vbadness pausing tracingOnline tracingMacros tracingStats tracingParagraphs tracingPages tracingOutput
  tracingLostChars tracingCommands tracingRestores ucHyph outputPenalty maxDeadCycles hangAfter floatingPenalty
  globalDefs curFam escapeChar defaultHyphenChar defaultSkewChar endLineChar newLineChar language leftHyphenMin
  rightHyphenMin holdingInserts errorContextLines
parameters eTeXIntBase
  tracingAssigns tracingGroups tracingIfs tracingScanTokens tracingNesting preDisplayDirection lastLineFit
  savingVdiscards savingHyphCodes texxetState
parameters pdfTeXIntBase
  ignorePrimitiveError parTokenContext pdfAdjustInterwordGlue pdfAdjustSpacing pdfAppendKern pdfCompressLevel
  pdfDecimalDigits pdfDraftMode pdfForcePageBox pdfGamma pdfGenToUnicode pdfImageApplyGamma pdfImageGamma
  pdfImageHiColor pdfImageResolution pdfInclusionCopyFonts pdfInclusionErrorLevel pdfInfoOmitDate pdfMajorVersion
  pdfMinorVersion pdfMoveChars pdfObjCompressLevel pdfOmitCharset pdfOmitInfoDict pdfOmitProcset
  pdfOptionAlwaysUsePdfPageBox pdfOptionPdfInclusionErrorLevel pdfOutput pdfPageBox pdfPkResolution pdfPrependKern
  pdfProtrudeChars pdfPtexUseUnderscore pdfSuppressPtexInfo pdfSuppressWarningDupDest pdfSuppressWarningDupMap
  pdfSuppressWarningPageGroup pdfTracingFonts pdfUniqueResname showStream synctex tracingStackLevels
/-- The last three have no primitive of their own: how `\XeTeXdefaultencoding` says that new files are read, the name of that
encoding, and the language of `\XeTeXlinebreaklocale`, which are strings. -/
parameters xeTeXIntBase
  xeTeXLinebreakPenalty suppressFontNotFoundError xeTeXDashBreak xeTeXUpwards xeTeXUseGlyphMetrics xeTeXInterCharTokens
  xeTeXInputNormalization xeTeXTracingFonts xeTeXInterwordSpaceShaping xeTeXGenerateActualText
  xeTeXHyphenatableLength xeTeXDefaultInputMode xeTeXDefaultInputEncoding xeTeXLinebreakLocale

/-- §247 -/
parameters dimenBase
  parIndent mathSurround lineSkipLimit hsize vsize maxDepth splitMaxDepth boxMaxDepth hfuzz vfuzz
  delimiterShortfall nullDelimiterSpace scriptSpace preDisplaySize displayWidth displayIndent overfullRule
  hangIndent hOffset vOffset emergencyStretch
parameters pdfTeXDimenBase
  pdfDestMargin pdfEachLineDepth pdfEachLineHeight pdfFirstLineHeight pdfHOrigin pdfIgnoredDimen pdfLastLineDepth
  pdfLinkMargin pdfPageHeight pdfPageWidth pdfPxDimen pdfThreadMargin pdfVOrigin

example : errorContextLines.loc + 1 = eTeXIntBase ∧ texxetState.loc + 1 = pdfTeXIntBase
    ∧ tracingStackLevels.loc + 1 = xeTeXIntBase ∧ xeTeXLinebreakLocale.loc + 1 = countBase
    ∧ emergencyStretch.loc + 1 = pdfTeXDimenBase ∧ pdfVOrigin.loc + 1 = scaledBase := by decide
example : thickMuSkip.loc + 1 = xeTeXGlueBase ∧ xeTeXLinebreakSkip.loc + 1 = skipBase
    ∧ errHelp.loc + 1 = eTeXToksBase ∧ everyEof.loc + 1 = pdfTeXToksBase ∧ pdfPkMode.loc + 1 = xeTeXToksBase
    ∧ xeTeXInterCharToks.loc + 1 = toksBase ∧ displayWidowPenalties.loc + 1 = boxBase := by decide
/-- §307. `beginTokenList` finds the parameter for a type of token list by its distance from `outputText`. -/
example : everyEofText - outputText = everyEof.loc - outputRoutine.loc := by decide

/-! ## Values derived from the configuration -/

/-- The first position of `strPool` that may not be used, `pool_size` in `tex.web`. -/
@[always_inline, inline] def poolSize : TexM Int32 := return (← initPoolPtr.get) + (← config (·.poolSize))

end Tex.Engine
