import Tex.Engine.Memory

/-!
# The numbers pdfTeX's primitives have here

Only the numbers of conditionals are pdfTeX's own, because `\currentiftype` shows them.
-/

namespace Tex.Engine

/-- §416. Integers that `lastItemCmd` fetches. -/
codes 32
  pdfTeXVersionCode pdfLastObjCode pdfLastXformCode pdfLastXimageCode pdfLastXimagePagesCode
  pdfLastXimageColorDepthCode pdfLastAnnotCode pdfLastLinkCode pdfLastXposCode pdfLastYposCode pdfRetvalCode
  pdfElapsedTimeCode pdfShellEscapeCode pdfRandomSeedCode
/-- §468 -/
codes 7
  pdfTeXRevisionCode pdfTeXBannerCode expandedCode pdfStrCmpCode pdfEscapeStringCode pdfEscapeNameCode
  pdfEscapeHexCode pdfUnescapeHexCode pdfCreationDateCode pdfFileModDateCode pdfFileSizeCode pdfFileDumpCode
  pdfMdFiveSumCode pdfMatchCode pdfLastMatchCode pdfFontNameCode pdfFontObjNumCode pdfFontSizeCode pdfPageRefCode
  pdfXformNameCode pdfXimageBboxCode pdfInsertHtCode pdfUniformDeviateCode pdfNormalDeviateCode
  pdfColorstackInitCode leftMarginKernCode rightMarginKernCode
/-- §487 -/
codes 20 ifInCsNameCode ifPdfPrimitiveCode ifPdfAbsNumCode ifPdfAbsDimCode
/-- §1253. Integers for the characters of a font, of which the first eight have a table in `fontCodes`; and
`\pdfnoligatures`. -/
codes 2 lpCode rpCode efCode knBsCode stBsCode shBsCode knBcCode knAcCode tagCode noLigaturesCode

/--
§1341. Extensions. Those up to `pdfInterwordSpaceOffNode` are also the subtypes of the whatsit nodes that they append.
-/
codes 6
  pdfLiteralNode pdfColorstackNode pdfSetmatrixNode pdfSaveNode pdfRestoreNode pdfRefObjNode pdfRefXformNode
  pdfRefXimageNode pdfAnnotNode pdfStartLinkNode pdfEndLinkNode pdfDestNode pdfThreadNode pdfStartThreadNode
  pdfEndThreadNode pdfSavePosNode pdfFakeSpaceNode pdfRunningLinkOffNode pdfRunningLinkOnNode
  pdfInterwordSpaceOnNode pdfInterwordSpaceOffNode
  pdfObjCode pdfXformCode pdfXimageCode pdfOutlineCode pdfInfoCode pdfCatalogCode pdfNamesCode pdfTrailerCode
  pdfTrailerIdCode pdfFontAttrCode pdfFontExpandCode pdfIncludeCharsCode pdfMapFileCode pdfMapLineCode
  pdfGlyphToUnicodeCode pdfNoBuiltinToUnicodeCode pdfResetTimerCode pdfSetRandomSeedCode pdfSpaceFontCode
  parTokenNameCode

/-- §155. The type of a kern that puts part of a character into the margin, its subtypes and its size. -/
abbrev marginKernNode : Int32 := 40
codes 0 leftSide rightSide
abbrev marginKernSize : Int32 := 3

/-- The character that a kern like that belongs to. As in a ligature, it has only a font and a number. -/
@[always_inline, inline] def marginChar (p : Pointer) : Pointer := p + 2

/-! ## Whatsit nodes

A node that takes up room has its width, depth and height where a box has them. -/

/-- Where a `\pdfliteral` puts the origin. -/
codes 0 literalOrigin literalPage literalDirect
/-- What is added to that if the text is expanded only when the page is shipped out. -/
abbrev lateLiteral : Int32 := 4
/-- What a `\pdfcolorstack` does. -/
codes 0 colorSet colorPush colorPop colorCurrent

/-- The operators of a `\pdfliteral`, the entry of a color stack or the coefficients of a `\pdfsetmatrix`. -/
field pdfText := right 1
field literalMode := left 1
/-- Four times the number of the color stack, plus what to do. -/
field colorAction := left 1
/-- The number of the object that a node is or refers to. -/
field pdfObject := right 4
/-- The text of a `\pdfannot`, or the `attr` of a link or thread, or null. -/
field pdfAttributes := right 5
/-- The action of a link. -/
field linkAction := left 5
/-- The destination or thread: a token list if `idIsName` is 1, and otherwise a number. -/
field pdfId := right 4
field idIsName := b1 4
field destKind := b0 4
/-- The zoom of `xyz` in thousandths, or null. -/
field destZoom := right 5
/-- The object of the structure element after `struct`, or 0. -/
field destElement := left 5

/-- Kinds of destination. -/
codes 0 destXyz destFit destFitH destFitV destFitR destFitB destFitBH destFitBV

/-- What a click does. -/
codes 0 actionGoto actionPage actionUser actionThread

/-- How many nodes refer to an action, less one. -/
field actionRefCount := right 0
field actionKind := b0 0
/-- 0 if a new window was not mentioned, 1 for `newwindow` and 2 for `nonewwindow`. -/
field actionWindow := b1 0
/-- The file as a token list, or null. -/
field actionFile := left 1
/-- The destination, as in `pdfId`; or the number of the page. -/
field actionId := right 1
field actionIsName := left 2
/-- The view of a page, or the text of a `user` action. -/
field actionText := right 2
/-- What follows `struct`: a token list if `actionElementKind` is 1, and a number if it is 2. -/
field actionElement := right 3
field actionElementKind := left 3
abbrev actionNodeSize : Int32 := 4

/-- How many words a whatsit node has. XeTeX's are those above `parTokenNameCode`. -/
def whatsitSize (kind : Int32) : Int32 :=
  if kind == openNode then openNodeSize
  else if kind <= languageNode || kind == pdfLiteralNode || kind == pdfColorstackNode || kind == pdfSetmatrixNode
      then writeNodeSize
  else if kind == pdfRefObjNode || kind == pdfRefXformNode || kind == pdfRefXimageNode then 5
  else if kind == pdfAnnotNode || kind == pdfStartLinkNode || kind == pdfDestNode || kind == pdfThreadNode
      || kind == pdfStartThreadNode || kind > parTokenNameCode then 6
  else writeNodeSize

/-- Whether a whatsit takes up room like a box, as all of XeTeX's do. -/
@[inline] def hasSize (kind : Int32) : Bool :=
  kind == pdfRefXformNode || kind == pdfRefXimageNode || kind > parTokenNameCode

/-- Whether node `p`, which is not a character node, is a whatsit that takes up room like a box. -/
@[inline] def isSizedWhatsit (p : Pointer) : TexM Bool := return (← type p) == whatsitNode && hasSize (← subtype p)

/-- Whether node `p`, which is neither a character nor a box with something in it, leaves no trace on the page. The search
for the character at the end of a line goes past such nodes. Glue only counts as nothing if it is TeX's own zero glue, and
the kerns of a font and of `\pdfprependkern` and `\pdfappendkern` always do. XeTeX stops at each whatsit. -/
def isInvisible (p : Pointer) : Proc Bool := proc do
  let t ← type p
  if t == glueNode then return (← gluePtr p) == zeroGlue
  if t == kernNode then
    let kind ← subtype p
    return kind == normal || kind == characterKern || (← width p) == 0
  if t == mathNode then return (← width p) == 0
  if t == hlistNode then return (← listPtr p) == null && (← width p) == 0 && (← height p) == 0 && (← depth p) == 0
  if t == discNode then return (← preBreak p) == null && (← postBreak p) == null && (← replaceCount p) == 0
  if t == whatsitNode then return !hasSize (← subtype p) && !(← isXeTeX.get)
  return t == penaltyNode || t == insNode || t == markNode || t == adjustNode

end Tex.Engine
