import Pdf.Measure
import Tex.PdfTeX.Conversions
import Tex.PdfTeX.Expansion
import Tex.PdfTeX.Shipping

/-!
# pdfTeX's commands

Some append a whatsit, which `Shipping.lean` carries out when its page is shipped out. The others change what the PDF
writer gets when the job ends.
-/

namespace Tex.Engine

open PdfTex (Extras FontMapChange ImagePage PageBox)

private def changeExtras (change : Extras → Extras) : TexM Unit :=
  changePdfState fun state => { state with extras := change state.extras }

/-- Reads a text after a keyword, which is empty if the keyword is missing. -/
private def scanOptionalText (keyword : String) : TexM ByteArray := do
  if ← scanKeyword keyword then scanPdfText else return .empty

/-! ## Whatsits -/

/-- Makes one of pdfTeX's whatsits. -/
private def newPdfWhatsit (kind : Int32) : Proc Pointer := proc do
  let size := whatsitSize kind
  let p ← getNode size
  for k in upTo 1 (size - 1) do
    setLeft (p + k) 0
    setRight (p + k) 0
  setKind p whatsitNode kind
  return p

/-- Dimensions that macros give to something, which are `nullFlag` if they don't. -/
private structure Size where
  width : Scaled := nullFlag
  height : Scaled := nullFlag
  depth : Scaled := nullFlag
deriving Inhabited

/-- Reads dimensions in any order. If one comes twice, the last one counts. -/
private partial def scanSize (size : Size := {}) : TexM Size := do
  let some k ← scanKeywords ["width", "height", "depth"] | return size
  scanNormalDimen
  let x ← curVal.get
  scanSize (if k == 0 then { size with width := x } else if k == 1 then { size with height := x }
    else { size with depth := x })

private def setSize (p : Pointer) (size : Size) : TexM Unit := do
  setWidth p size.width
  setHeight p size.height
  setDepth p size.depth

private def literalWhatsit : Proc Pointer := proc do
  let isLate ← scanKeyword "shipout"
  let mode ← if ← scanKeyword "direct" then pure literalDirect
    else if ← scanKeyword "page" then pure literalPage else pure literalOrigin
  let text ← scanTokenList isLate
  let p ← newPdfWhatsit pdfLiteralNode
  setPdfText p text
  setLiteralMode p (if isLate then mode + lateLiteral else mode)
  return p

/-- Reads the number of a color stack, which is 0 if there is no such stack. -/
private def scanColorStack : Proc Int32 := proc do
  scanInt
  let n ← curVal.get
  let count := (← pdfState).colorStacks.size
  if n < 0 then
    printErr "Invalid negative color stack number"
    help #["I'll use default color stack 0 here.", "Proceed, with fingers crossed."]
  else if n.toNatClampNeg >= count then
    printErr "Unknown color stack number "
    printInt n
    help #["Allocate and initialize a color stack with \\pdfcolorstackinit.", "I'll use default color stack 0 here.",
      "Proceed, with fingers crossed."]
  else return n
  error
  return 0

/-- Returns null if the command says nothing to do. -/
private def colorWhatsit : Proc Pointer := proc do
  let n ← scanColorStack
  let some action ← scanKeywords ["set", "push", "pop", "current"]
    | printErr "Color stack action is missing"
      help #["The expected actions for \\pdfcolorstack:", "    set, push, pop, current", "I'll ignore the color stack command."]
      error
      return null
  let action := Int32.ofNat action
  let text ← if action <= colorPush then scanTokenList else pure null
  let p ← newPdfWhatsit pdfColorstackNode
  setPdfText p text
  setColorAction p (4 * n + action)
  return p

/-- Reads the number of an object, form or image. Returns null if there is none. -/
private def referenceWhatsit (kind : Int32) : Proc Pointer := proc do
  scanInt
  let object ← curVal.get
  let state ← pdfState
  let sized? := if kind == pdfRefXformNode then state.forms.find? (Int32.ofNat ·.object == object)
    else if kind == pdfRefXimageNode then state.images.find? (Int32.ofNat ·.object == object) else none
  if if kind == pdfRefObjNode then object < 1 || object > Int32.ofNat state.extras.objectCount else sized?.isNone then
    pdfError "ext1" "cannot find referenced object"
    return null
  let p ← newPdfWhatsit kind
  notePlace (p + 1)
  if let some sized := sized? then setSize p ⟨sized.width, sized.height, sized.depth⟩
  setPdfObject p object
  return p

/-- Reads the number of an object after `useobjnum`, or takes a new one. -/
private def scanObject : Proc Int32 := proc do
  if !(← scanKeyword "useobjnum") then return Int32.ofNat (← newObject)
  scanInt
  let object ← curVal.get
  if object >= 1 && object <= Int32.ofNat (← pdfState).extras.objectCount then return object
  pdfError "ext1" "invalid object number"
  return Int32.ofNat (← newObject)

/-- Reserves an object for later if a keyword says so. The operand `item` of `lastItemCmd` then gives its number. -/
private def isReservation (item : Int32) : Proc Bool := proc do
  if !(← scanKeyword "reserveobjnum") then return false
  scanOptionalSpace
  setPdfItem item (Int32.ofNat (← newObject))
  return true

/-- Returns null if the command only reserves an object. -/
private def annotationWhatsit : Proc Pointer := proc do
  if ← isReservation pdfLastAnnotCode then return null
  let object ← scanObject
  let size ← scanSize
  let text ← scanTokenList
  let p ← newPdfWhatsit pdfAnnotNode
  setSize p size
  setPdfObject p object
  setPdfAttributes p text
  setPdfItem pdfLastAnnotCode object
  return p

private def linkWhatsit : Proc Pointer := proc do
  let size ← scanSize
  let attributes ← if ← scanKeyword "attr" then scanTokenList else pure null
  let action ← newAction
  let object := Int32.ofNat (← newObject)
  let p ← newPdfWhatsit pdfStartLinkNode
  setSize p size
  setPdfAttributes p attributes
  setLinkAction p action
  setPdfObject p object
  setPdfItem pdfLastLinkCode object
  return p

/-- Returns null if there is such a destination already. -/
private def destinationWhatsit : Proc Pointer := proc do
  let element ← if ← scanKeyword "struct" then scanPositive "struct identifier" else pure 0
  let (isName, id) ← scanIdentifier
  let kind? ← scanKeywords ["xyz", "fitr", "fitbh", "fitbv", "fitb", "fith", "fitv", "fit"]
  if kind?.isNone then pdfError "ext1" "destination type missing"
  let kind := #[destXyz, destFitR, destFitBH, destFitBV, destFitB, destFitH, destFitV].getD (kind?.getD 7) destFit
  let mut zoom := null
  let mut size : Size := {}
  if kind == destXyz then
    if ← scanKeyword "zoom" then
      scanInt
      zoom ← curVal.get
  else if kind == destFitR then size ← scanSize
  scanOptionalSpace
  if ← isDuplicate (← targetOf isName id) (element != 0) then
    if isName then deleteTokenRef id
    return null
  let p ← newPdfWhatsit pdfDestNode
  setSize p size
  setPdfId p id
  setIdIsName p (if isName then 1 else 0)
  setDestKind p kind
  setDestZoom p zoom
  setDestElement p element
  return p

private def threadWhatsit (kind : Int32) : Proc Pointer := proc do
  let size ← scanSize
  let attributes ← if ← scanKeyword "attr" then scanTokenList else pure null
  let (isName, id) ← scanIdentifier
  let p ← newPdfWhatsit kind
  setSize p size
  setPdfAttributes p attributes
  setPdfId p id
  setIdIsName p (if isName then 1 else 0)
  return p

/-- Reads what a command appends to the current list, which is null if there is nothing to append. -/
private def scanPdfWhatsit (kind : Int32) : Proc Pointer := proc do
  if kind == pdfLiteralNode then literalWhatsit
  else if kind == pdfColorstackNode then colorWhatsit
  else if kind == pdfSetmatrixNode then
    let text ← scanTokenList
    let p ← newPdfWhatsit kind
    setPdfText p text
    return p
  else if kind == pdfRefObjNode || kind == pdfRefXformNode || kind == pdfRefXimageNode then referenceWhatsit kind
  else if kind == pdfAnnotNode then annotationWhatsit
  else if kind == pdfStartLinkNode then linkWhatsit
  else if kind == pdfDestNode then destinationWhatsit
  else if kind == pdfThreadNode || kind == pdfStartThreadNode then threadWhatsit kind
  else newPdfWhatsit kind

/-- Carries out a command that appends a whatsit. -/
private def appendPdfWhatsit (kind : Int32) : Proc Unit := proc do
  let isMisplaced := (kind == pdfStartLinkNode || kind == pdfEndLinkNode) && abs (← mode.get) == vmode
  if isMisplaced then
    let name := if kind == pdfStartLinkNode then "pdfstartlink" else "pdfendlink"
    pdfError "ext1" s!"\\{name} cannot be used in vertical mode"
  let p ← scanPdfWhatsit kind
  if p == null then return
  if isMisplaced then flushNodeList p else tailAppend p

/-! ## Objects, forms and images -/

/-- Reads the number of an object that macros reserved for `\pdfobj`, or takes a new one. -/
private def scanReservedObject : TexM Nat := do
  if ← scanKeyword "useobjnum" then
    scanInt
    let object := (← curVal.get).toNatClampNeg
    let state ← pdfState
    if object >= 1 && object <= state.extras.objectCount && !state.filledObjects.contains object then return object
    warnAbout "\\pdfobj" "invalid object number being ignored"
    setPdfItem pdfRetvalCode (-1)
  newObject

/-- Carries out `\pdfobj`. The object goes to the PDF at once if `isImmediate`, and otherwise when `\pdfrefobj` refers to
it. -/
private def makeObject (isImmediate : Bool) : Proc Unit := proc do
  if ← isReservation pdfLastObjCode then return
  let number ← scanReservedObject
  let stream ← if ← scanKeyword "stream" then some <$> scanOptionalText "attr" else pure none
  let file? ← if ← scanKeyword "file" then some <$> scanPdfFile else pure none
  let content ← match file? with
    | none => scanPdfText
    | some file => do
      if let some bytes ← readBytes file then pure bytes
      else
        pdfError "ext5" s!"cannot open file `{file}' for embedding"
        pure .empty
  let object : PdfTex.RawObject := { number, content, stream, file? }
  changePdfState fun state => { state with filledObjects := state.filledObjects.insert number }
  if isImmediate then
    checkVersion
    let compress := (← pdfCompressLevel.get) > 0
    changeExtras fun e => { e with objects := e.objects.push { object with compress } }
    nameFiles
  else changePdfState fun state => { state with waitingObjects := state.waitingObjects.insert number object }
  setPdfItem pdfLastObjCode (Int32.ofNat number)

/-- Carries out `\pdfxform`, which takes a box out of its register. -/
private def makeForm : Proc Unit := proc do
  let attributes ← scanOptionalText "attr"
  let resources ← scanOptionalText "resources"
  scanRegisterNum
  let n ← curVal.get
  let box ← fetchBox n
  if box == null then return ← pdfError "ext1" "\\pdfxform cannot be used with a void box"
  changeBox n null
  let object ← newObject
  let sized : PdfTex.Sized := { object, width := ← width box, height := ← height box, depth := ← depth box }
  changePdfState fun state => { state with
    forms := state.forms.push sized
    waitingForms := state.waitingForms.insert object { object, box, attributes, resources } }
  setPdfItem pdfLastXformCode (Int32.ofNat object)

/-- How large an image becomes. Dimensions that macros don't give follow from the others, so that the image keeps its
proportion of width to height with depth. -/
private def scaledImage (measure : Pdf.Measure) (size : Size) : Size :=
  let (across, down) := measure.proportion
  let scale (x : Int) (num den : Nat) : Int := if den == 0 then 0 else (2 * x * num + den) / (2 * den)
  let depth := if isRunning size.depth then 0 else size.depth
  if isRunning size.width && isRunning size.height && isRunning size.depth then
    ⟨Int32.ofInt measure.width, Int32.ofInt measure.height, 0⟩
  else if isRunning size.width then
    let height := if isRunning size.height then Int32.ofInt measure.height - depth else size.height
    ⟨Int32.ofInt (scale (height + depth).toInt across down), height, depth⟩
  else
    let height := if isRunning size.height then Int32.ofInt (scale size.width.toInt down across) - depth else size.height
    ⟨size.width, height, depth⟩

/-- Which box of a page `\pdfximage` takes, by a keyword or else by the parameters. -/
private def scanPageBox : TexM PageBox := do
  let asked ← match ← scanKeywords ["mediabox", "cropbox", "bleedbox", "trimbox", "artbox"] with
    | some k => pure (Int32.ofNat k + 1)
    | none => pdfPageBox.get
  let k := ([← pdfForcePageBox.get, ← pdfOptionAlwaysUsePdfPageBox.get].find? (· > 0)).getD asked
  return if k < 1 then .crop else #[.media, .crop, .bleed, .trim, .art].getD (k.toNatClampNeg - 1) .crop

/-- Reads an image and measures it. -/
private def readImage (file : String) (page : ImagePage) (box : PageBox) :
    TexM (Except String (ByteArray × Pdf.Measure)) := do
  let some data ← readBytes file | return .error s!"cannot find image file {file}"
  let resolution := (← pdfImageResolution.get).toNatClampNeg
  match Pdf.measure data page box (if resolution == 0 then 72 else resolution) with
  | .ok measure => return .ok (data, measure)
  | .error problem => return .error s!"file {file}: {problem}"

/-- Complains about a PDF of a later version than that of the output, as far as macros want that. -/
private def checkIncludedVersion (file : String) (major minor : Nat) : Proc Unit := proc do
  let level ← pdfInclusionErrorLevel.get
  let lastMajor := (← pdfMajorVersion.get).toNatClampNeg
  let lastMinor := (← pdfMinorVersion.get).toNatClampNeg
  if level < 0 || major < lastMajor || major == lastMajor && minor <= lastMinor then return
  let message := aboutIncluded file
    ++ s!"found PDF version <{major}.{minor}>, but at most version <{lastMajor}.{lastMinor}> allowed"
  if level > 0 then pdfFailure message else warnAbout "" message

/-- Carries out `\pdfximage`. The image goes to the PDF when something refers to it, or at once if `isImmediate`. One that
cannot be read ends a job of pdfTeX's. Here it leaves a square inch empty, or as much as macros ask for. -/
private def makeImage (isImmediate : Bool) : Proc Unit := proc do
  let size ← scanSize
  let attributes ← scanOptionalText "attr"
  let page : ImagePage ← if ← scanKeyword "named" then .name <$> scanPdfText
    else if ← scanKeyword "page" then do
      scanInt
      pure (.number (← curVal.get).toNatClampNeg)
    else pure (.number 1)
  let colorSpace ← if ← scanKeyword "colorspace" then do
      scanInt
      pure (some (← curVal.get).toNatClampNeg)
    else pure none
  let box ← scanPageBox
  let file ← scanPdfFile
  checkVersion
  let object ← newObject
  let measure : Pdf.Measure ← match ← readImage file page box with
    | .error problem => do
      printErr s!"pdfTeX error (image): {problem}"
      help #[]
      error
      let inch := Pdf.Measure.ofPixels 1 1
      pure { width := inch, height := inch }
    | .ok (data, measure) => do
      let file := (← ((← env).files.pathInTexLive file).toBaseIO).toOption.getD file
      if let some (major, minor) := measure.version? then checkIncludedVersion file major minor
      if measure.isGroup then changePdfState fun state => { state with groupedPages := state.groupedPages.insert object }
      if measure.isClear then changePdfState fun state => { state with
        clearPictures := state.clearPictures.insert object, awaitsGroup := state.awaitsGroup || isImmediate }
      let hasDeepColors := (← pdfImageHiColor.get) != 0 && ((← pdfMajorVersion.get) > 1 || (← pdfMinorVersion.get) > 4)
      let isCopied := measure.isCopied && (← pdfImageApplyGamma.get) <= 0 && (measure.colorDepth < 16 || hasDeepColors)
      let pagesBefore := (← (← env).pages.get).size
      let image : PdfTex.Image := { object, file, data, page, box, attributes, colorSpace, isImmediate, isCopied, pagesBefore }
      if isImmediate then
        changeExtras fun e => { e with images := e.images.push image }
        nameFiles
      else changePdfState fun state => { state with waitingImages := state.waitingImages.insert object image }
      pure measure
  let { width, height, depth } := scaledImage measure size
  changePdfState fun state => { state with
    images := state.images.push { object, width, height, depth }
    imageBoxes := state.imageBoxes.push (measure.corners.map Int32.ofInt) }
  setPdfItem pdfLastXimageCode (Int32.ofNat object)
  setPdfItem pdfLastXimagePagesCode (Int32.ofNat measure.pages)
  setPdfItem pdfLastXimageColorDepthCode (Int32.ofNat measure.colorDepth)

/-! ## Entries of the document -/

private def addOutline : Proc Unit := proc do
  let attributes ← scanOptionalText "attr"
  let action ← readAction
  let count ← if ← scanKeyword "count" then do
      scanInt
      curVal.get
    else pure 0
  let title ← scanPdfText
  checkVersion
  changeExtras fun e => { e with outlines := e.outlines.push { action, count := count.toInt, title, attributes } }

/-- Adds to entries for a dictionary in the PDF. -/
private def addEntries (entries more : ByteArray) : ByteArray := if entries.isEmpty then more else entries.push 10 ++ more

private def addToCatalog : Proc Unit := proc do
  let text ← scanPdfText
  changeExtras fun e => { e with catalog := addEntries e.catalog text }
  if ← scanKeyword "openaction" then
    if (← pdfState).extras.openAction.isSome then pdfError "ext1" "duplicate of openaction"
    let action ← readAction
    changeExtras fun e => { e with openAction := e.openAction.or (some action) }

/-- Reads the name of a glyph and the code points of the characters that it stands for, in hexadecimal. A single one that does not
exist leaves the glyph without a meaning. -/
private def mapGlyph : Proc Unit := proc do
  let name := decode (← scanPdfText)
  let characters := (decode (← scanPdfText)).trimAscii.copy
  let isHex (c : Char) : Bool := c.isDigit || c >= 'A' && c <= 'F' || c == ' '
  if name.isEmpty || name == ".notdef" || characters.isEmpty || !characters.all isHex then
    warnAbout "" s!"pdftex: ToUnicode: invalid parameter(s): `{name}' => `{characters}'"
  else
    let tooLarge? := (Pdf.GlyphNames.hexadecimal? characters).filter (· > 0x10ffff)
    if let some value := tooLarge? then
      warnAbout "" s!"pdftex: ToUnicode: value out of range [0,10FFFF]: {(String.ofList (Nat.toDigits 16 value)).toUpper}"
    changeExtras fun e => { e with glyphToUnicode := e.glyphToUnicode.push (name, if tooLarge?.isSome then "" else characters) }

/-- Reads how much wider and narrower the characters of font `f` can become, and in what steps. Unless `autoexpand`
follows, pdfTeX looks for metric files of such fonts, which TeX Live does not have; then the characters stay as they are. -/
private def scanExpansion (f : Int32) : Proc Unit := proc do
  let complain (message : String) : Proc Unit := pdfError "font expansion" message
  scanOptionalEquals
  scanInt
  let stretch := max 0 (min 1000 (← curVal.get))
  scanInt
  let shrink := max 0 (min 500 (← curVal.get))
  scanInt
  let step := max 0 (min 100 (← curVal.get))
  if step == 0 then complain "invalid step"
  let stretch := stretch - stretch % step
  let shrink := shrink - shrink % step
  if stretch == 0 && shrink == 0 then complain "invalid limit(s)"
  let isAuto ← scanKeyword "autoexpand"
  if isAuto then scanOptionalSpace
  let known ← expandStep.get f
  if known != 0 then
    let differs (what : String) : Proc Unit := complain s!"font has been expanded with different {what}"
    if step != known then differs "expansion step"
    if stretch != (← expansion.get (← widestFont.get f)) then differs "stretch limit"
    if -shrink != (← expansion.get (← narrowestFont.get f)) then differs "shrink limit"
    if !isAuto then differs "auto expansion value"
  else
    if (← fontUsed.get f) != 0 then warnAbout "font expansion" "font should be expanded before its first use"
    if isAuto then allowExpansion f stretch shrink step
    else
      let name := decode (← stringBytes (← fontName.get f))
      for (sign, limit) in [("+", stretch), ("-", shrink)] do
        if limit != 0 then
          let name ← stringNumber s!"{name}{sign}{limit}"
          discard (readFontInfo nullCs name (← fontArea.get f) (← fontSize.get f))

/-- Reads a font and what `chr` says about it. -/
private def doFontCommand (chr : Int32) : Proc Unit := proc do
  let f ← if chr == pdfIncludeCharsCode then (·.1) <$> scanNamedFont
    else scanRealFont (if chr == pdfFontExpandCode then "font expansion" else "font")
  let change (change : PdfTex.FontExtras → PdfTex.FontExtras) : TexM Unit := changePdfState fun state =>
    let extras := state.fontExtras.getD f.toNatClampNeg {}
    { state with fontExtras := state.fontExtras.insert f.toNatClampNeg (change extras) }
  if chr == pdfFontAttrCode then
    let attributes ← scanPdfText
    change ({ · with attributes })
  else if chr == pdfIncludeCharsCode then
    let more ← scanPdfText
    change fun extras => { extras with characters := extras.characters ++ more }
  else if chr == pdfNoBuiltinToUnicodeCode then change ({ · with hasToUnicode := false })
  else scanExpansion f

/-! ## All of them -/

/-- Whether pdfTeX's command `chr` does something for a DVI file too. -/
private def isForDvi (chr : Int32) : Bool :=
  [pdfSavePosNode, pdfFontExpandCode, pdfGlyphToUnicodeCode, pdfResetTimerCode, pdfSetRandomSeedCode, parTokenNameCode].contains chr

/-- Ends the job if the command `chr` needs a PDF and the output is none. A command about the whole document only gives a
warning, and then this returns `false`. -/
private def isAllowed (chr : Int32) : Proc Bool := proc do
  if (← pdfOutput.get) > 0 || isForDvi chr then return true
  let place := s!"\\{(← primitiveName? extensionCmd chr).getD ""}"
  let problem := "not allowed in DVI mode (\\pdfoutput <= 0)"
  if [pdfInfoCode, pdfCatalogCode, pdfTrailerCode, pdfTrailerIdCode].contains chr then
    warnAbout place s!"{problem}; ignoring it"
  else pdfError place problem
  return false

private def carryOut (chr : Int32) : Proc Unit := proc do
  if chr <= pdfInterwordSpaceOffNode then appendPdfWhatsit chr
  else if chr == pdfObjCode then makeObject false
  else if chr == pdfXformCode then makeForm
  else if chr == pdfXimageCode then makeImage false
  else if chr == pdfOutlineCode then addOutline
  else if chr == pdfCatalogCode then addToCatalog
  else if chr == pdfInfoCode then
    let text ← scanPdfText
    changeExtras fun e => { e with info := addEntries e.info text }
  else if chr == pdfNamesCode then
    let text ← scanPdfText
    changeExtras fun e => { e with names := addEntries e.names text }
  else if chr == pdfTrailerCode then
    let text ← scanPdfText
    changeExtras fun e => { e with trailer := addEntries e.trailer text }
  else if chr == pdfTrailerIdCode then
    let text ← scanPdfText
    changePdfState fun state => { state with trailerId := some (state.trailerId.getD .empty ++ text) }
  else if chr == pdfMapFileCode then
    let argument := decode (← scanPdfText)
    changeExtras fun e => { e with fontMap := e.fontMap.push (.file argument) }
  else if chr == pdfMapLineCode then
    let argument := decode (← scanPdfText)
    changeExtras fun e => { e with fontMap := e.fontMap.push (.line argument) }
  else if chr == pdfGlyphToUnicodeCode then mapGlyph
  else if chr == pdfResetTimerCode then
    let now ← IO.monoMsNow
    changePdfState ({ · with timerStart := now })
  else if chr == pdfSpaceFontCode then
    let spaceFont := decode (← scanPdfText)
    changeExtras ({ · with spaceFont })
  else if chr == pdfSetRandomSeedCode then
    scanInt
    seedRandoms (← curVal.get)
  else if chr == parTokenNameCode then
    getToken
    let cs ← curCs.get
    if cs == 0 then backError
    else
      parLoc.set cs
      parToken.set (← curTok.get)
  else doFontCommand chr

/-- Carries out a command of pdfTeX that extends TeX. -/
def doPdfExtension (chr : Int32) : Proc Unit := proc do
  if ← isAllowed chr then carryOut chr
  else
    let state ← pdfState
    carryOut chr
    changePdfState fun _ => state

/-- Carries out the command at once if it has an immediate form, and returns whether it has one. A form still has to be
shipped out. -/
def doImmediatePdfExtension (chr : Int32) : Proc Bool := proc do
  if chr != pdfObjCode && chr != pdfXimageCode && chr != pdfXformCode then return false
  discard (isAllowed chr)
  if chr == pdfObjCode then makeObject true
  else if chr == pdfXimageCode then makeImage true
  else
    makeForm
    let object := (← pdfItems.get (pdfLastXformCode - pdfTeXVersionCode)).toNatClampNeg
    let pagesBefore? := some (← (← env).pages.get).size
    changePdfState fun state =>
      match state.waitingForms[object]? with
      | some form => { state with waitingForms := state.waitingForms.erase object, neededForms := [{ form with pagesBefore? }] }
      | none => state
  return true

end Tex.Engine
