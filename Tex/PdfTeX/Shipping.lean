import Pdf.Syntax
import Tex.Engine.Synctex
import Tex.Engine.Whatsits
import Tex.PdfTeX.Actions
import Tex.PdfTeX.Output

/-!
# Shipping out pdfTeX's whatsits

Operators and colors become marks on the page. Annotations, links and destinations are kept next to the marks, as
rectangles and points on the paper that follow what `\pdfsetmatrix` did to the page.
-/

namespace Tex.PdfTex

/-- What two transforms do one after the other. -/
def Transform.andThen (first second : Transform) : Transform := {
  a := second.a * first.a + second.c * first.b
  b := second.b * first.a + second.d * first.b
  c := second.a * first.c + second.c * first.d
  d := second.b * first.c + second.d * first.d
  e := second.a * first.e + second.c * first.f + second.e
  f := second.b * first.e + second.d * first.f + second.f }

def Transform.move (transform : Transform) (x y : Tex.Scaled) : Tex.Scaled × Tex.Scaled :=
  let { a, b, c, d, e, f } := transform
  let x := Float.ofInt x
  let y := Float.ofInt y
  ((a * x + c * y + e).round.toInt64.toInt, (b * x + d * y + f).round.toInt64.toInt)

/-- The smallest upright rectangle around what a transform makes of an area. -/
def Area.moved (area : Area) (transform : Transform) : Area :=
  let { left, top, right, bottom } := area
  let (x, y) := transform.move left top
  [transform.move right top, transform.move left bottom, transform.move right bottom].foldl
    (init := { left := x, top := y, right := x, bottom := y }) fun area (x, y) =>
      { left := min area.left x, top := min area.top y, right := max area.right x, bottom := max area.bottom y }

end Tex.PdfTex

namespace Tex.Engine

open PdfTex (Area Annotation ColorStack ColorState OpenLink Target Transform)

/-- A box that is being shipped out. -/
structure Enclosure where
  box : Pointer
  isVertical : Bool
  leftEdge : Scaled
  /-- The baseline of an hbox, or the top edge of a vbox. -/
  line : Scaled

/-! ## Operators -/

/-- Adds operators for which the origin is at (`curH`, `curV`). -/
private def addLiteral (content : ByteArray) : TexM Unit := do
  addMark (.literal (← onPaperH (← curH.get)) (← onPaperV (← curV.get)) content)

private def outLiteral (p : Pointer) : Proc Unit := proc do
  let mode ← literalMode p
  let content ← if mode < lateLiteral then textOf (← pdfText p) else expandedText p
  let mode := mode % lateLiteral
  if mode == literalPage then addMark (.pageLiteral content)
  else if mode == literalDirect then addMark (.directLiteral content)
  else addLiteral content

/-! ## Colors -/

private def addColor (stack : ColorStack) (color : ByteArray) : TexM Unit := do
  if color.isEmpty then return
  if stack.isDirect then addMark (.directLiteral color) else addLiteral color

/-- Adds the colors that a page takes over from the one before. -/
def startColors : Proc Unit := proc do
  for stack in (← pdfState).colorStacks do
    if stack.isForPages && stack.onPages.current != PdfTex.black then addColor stack stack.onPages.current

private def outColor (p : Pointer) : Proc Unit := proc do
  let action ← colorAction p
  let n := (action / 4).toNatClampNeg
  let action := action % 4
  let { colorStacks, isInForm, .. } ← pdfState
  let some stack := colorStacks[n]? | return
  let state := if isInForm then stack.inForms else stack.onPages
  let state : ColorState ←
    if action == colorSet then pure { state with current := ← textOf (← pdfText p) }
    else if action == colorPush then pure { current := ← textOf (← pdfText p), saved := state.current :: state.saved }
    else if action == colorCurrent then pure state
    else match state.saved with
      | current :: saved => pure { current, saved }
      | [] => return ← warnAbout "" s!"pdftex: pop empty color {if isInForm then "form" else "page"} stack {n}"
  let changed := if isInForm then { stack with inForms := state } else { stack with onPages := state }
  changePdfState fun state => { state with colorStacks := state.colorStacks.setIfInBounds n changed }
  addColor stack state.current

/-! ## Matrices -/

/-- Reads numbers as they stand in a PDF, with blanks between them. -/
private def numbers (text : ByteArray) (count position : Nat) : List Float :=
  match count with
  | 0 => []
  | count + 1 =>
    match Pdf.Syntax.number? text (Pdf.Syntax.skipSpace text position) with
    | some (number, next) => number.toFloat?.getD 0 :: numbers text count next
    | none => []

private def outMatrix (p : Pointer) : Proc Unit := proc do
  let text ← textOf (← pdfText p)
  let [a, b, c, d] := numbers text 4 0 | pdfError "\\pdfsetmatrix" "Unrecognized format."
  let x := Float.ofInt (← onPaperH (← curH.get))
  let y := Float.ofInt (← onPaperV (← curV.get))
  let here : Transform := { a, b := -b, c := -c, d, e := x - a * x + c * y, f := y + b * x - d * y }
  changePdfState fun state => { state with transform? := some (state.transform?.elim here here.andThen) }
  addLiteral (text ++ " 0 0 cm".toUTF8)

private def outSave : Proc Unit := proc do
  let x ← onPaperH (← curH.get)
  let y ← onPaperV (← curV.get)
  changePdfState fun state => { state with savedTransforms := (x, y, state.transform?) :: state.savedTransforms }
  addMark (.literal x y "q".toUTF8)

private def outRestore : Proc Unit := proc do
  let (x, y, transform?) :: rest := (← pdfState).savedTransforms
    | warnAbout "" "pdftex: \\pdfrestore: missing \\pdfsave"
  let right := (← onPaperH (← curH.get)) - x
  let down := (← onPaperV (← curV.get)) - y
  if right != 0 || down != 0 then warnAbout "" s!"pdftex: Misplaced \\pdfrestore by ({right}sp, {down}sp)"
  changePdfState fun state => { state with transform?, savedTransforms := rest }
  addMark (.literal x y "Q".toUTF8)

/-! ## Rectangles -/

/-- The rectangle of something at (`curH`, `curV`), whose running dimensions are up to the box that it is in. -/
private def areaIn (enclosure : Enclosure) (across up down : Scaled) : TexM Area := do
  let { box, isVertical, leftEdge, line } := enclosure
  let h ← curH.get
  let v ← curV.get
  let above ← height box
  let ceiling := if isVertical then line else line - above
  let floor := ceiling + above + (← depth box)
  let edge := leftEdge + (← width box)
  let right := if isRunning across then edge else h + across
  let top := if isRunning up then ceiling else v - up
  let bottom := if isRunning down then floor else v + down
  return { left := ← onPaperH h, top := ← onPaperV top, right := ← onPaperH right, bottom := ← onPaperV bottom }

/-- Where the page now shows an area, with a margin around it. -/
private def shown (area : Area) (margin : Scaled) : TexM Area := do
  let { left, top, right, bottom } := (← pdfState).transform?.elim area area.moved
  let margin := margin.toInt
  return { left := left - margin, top := top - margin, right := right + margin, bottom := bottom + margin }

/-- The number for an annotation, which has to be a new one if the box with its whatsit is shipped out again. -/
private def annotationObject (object : Nat) : TexM Nat := do
  if (← pdfState).filledObjects.contains object then return ← newObject
  changePdfState fun state => { state with filledObjects := state.filledObjects.insert object }
  return object

/-- Puts an annotation where the page now shows an area. -/
private def place (area : Area) (margin : Scaled) (annotation : Annotation) : TexM Annotation := do
  let { left, top, right, bottom } ← shown area margin
  return { annotation with x := left, y := bottom, width := right - left, height := bottom - top }

private def outAnnotation (enclosure : Enclosure) (p : Pointer) : Proc Unit := proc do
  let object ← annotationObject (← pdfObject p).toNatClampNeg
  let attributes ← parameterText (← pdfAttributes p)
  let area ← areaIn enclosure (← width p) (← height p) (← depth p)
  let annotation ← place area 0 { object, x := 0, y := 0, width := 0, height := 0, attributes }
  changePdfState fun state => { state with annotations := state.annotations.push annotation }

/-! ## Links -/

/-- Adds an annotation for the part of a link from `curH` to the end of a box. -/
private def addPart (enclosure : Enclosure) (link : OpenLink) (object : Nat) : TexM OpenLink := do
  let { attributes, action, .. } := link
  let area ← areaIn enclosure link.width link.height link.depth
  let annotation ← place area (← pdfLinkMargin.get)
    { object, x := 0, y := 0, width := 0, height := 0, attributes, action := some action }
  (← env).pdf.modifyGet fun state =>
    ({ link with part := some (state.annotations.size, area) },
      { state with annotations := state.annotations.push annotation })

private def startLink (enclosure : Enclosure) (p : Pointer) : Proc Unit := proc do
  let object ← annotationObject (← pdfObject p).toNatClampNeg
  let link ← addPart enclosure (object := object) {
    level := ← curS.get, width := ← width p, height := ← height p, depth := ← depth p
    attributes := ← parameterText (← pdfAttributes p), action := ← actionOf (← linkAction p) }
  changePdfState fun state => { state with openLinks := link :: state.openLinks }

/-- Goes on with the links that started in a box as deep as the hbox that starts here. -/
def continueLinks (enclosure : Enclosure) : Proc Unit := proc do
  let { openLinks, areLinksRunning, isInForm, .. } ← pdfState
  if openLinks.isEmpty || isInForm || (← doingLeaders.get) then return
  let level ← curS.get
  let openLinks ← openLinks.reverse.mapM fun link => do
    if link.level != level then return link
    else if areLinksRunning && isRunning link.width then addPart enclosure link (← newObject)
    else return { link with part := none }
  changePdfState ({ · with openLinks := openLinks.reverse })

/-- Lets a link of running width end here. On a transformed page pdfTeX adds the margin on the right twice. -/
private def endLink : Proc Unit := proc do
  let link :: rest := (← pdfState).openLinks
    | pdfError "ext4" "pdf_link_stack empty, \\pdfendlink used without \\pdfstartlink?"
  if link.level != (← curS.get) then
    warnAbout "" "\\pdfendlink ended up in different nesting level than \\pdfstartlink"
  if let (true, some (n, area)) := (isRunning link.width, link.part) then
    let { annotations, transform?, .. } ← pdfState
    if let some annotation := annotations[n]? then
      let margin ← pdfLinkMargin.get
      let right ← onPaperH ((← curH.get) + margin)
      let annotation ← if transform?.isSome then place { area with right } margin annotation
        else pure { annotation with width := right - annotation.x }
      changePdfState fun state => { state with annotations := state.annotations.setIfInBounds n annotation }
  changePdfState ({ · with openLinks := rest })

/-! ## Destinations -/

/-- Whether a page has a destination of that name already. Those in the document's structure count apart from the others.
Macros can suppress the warning about it. -/
def isDuplicate (target : Target) (isInStructure : Bool) : Proc Bool := proc do
  let { destinationNames, elementObjects, filledObjects, .. } ← pdfState
  let name := target.describe
  let isKnown := if isInStructure then elementObjects[name]?.any filledObjects.contains else destinationNames.contains name
  if !isKnown then return false
  if (← pdfSuppressWarningDupDest.get) <= 0 then
    warnAbout "ext4" s!"destination with the same identifier ({target.describe}) has been already used, duplicate ignored"
    showContext
  return true

/-- Adds a destination here. Only on a transformed page does pdfTeX move one that is a place, and not an area, by the margin. -/
private def outDestination (enclosure : Enclosure) (p : Pointer) : Proc Unit := proc do
  let target ← targetOf ((← idIsName p) == 1) (← pdfId p)
  let element := (← destElement p).toNatClampNeg
  if ← isDuplicate target (element != 0) then return
  let kind ← destKind p
  let view : PdfTex.View ←
    if kind == destXyz then
      let zoom := (← destZoom p).toNatClampNeg
      pure (.xyz (if zoom == 0 then none else some zoom))
    else if kind == destFitR then
      let area ← areaIn enclosure (← width p) (← height p) (← depth p)
      let { left, top, right, bottom } ← shown area (← pdfDestMargin.get)
      pure (.fitR left bottom (right - left) (bottom - top))
    else if kind == destFitH then pure .fitH
    else if kind == destFitV then pure .fitV
    else if kind == destFitB then pure .fitB
    else if kind == destFitBH then pure .fitBH
    else if kind == destFitBV then pure .fitBV
    else pure .fit
  let x ← onPaperH (← curH.get)
  let y ← onPaperV (← curV.get)
  let margin := (← pdfDestMargin.get).toInt
  let (x, y) := (← pdfState).transform?.elim (x, y) fun transform =>
    let (x, y) := transform.move x y
    (x - margin, y - margin)
  let name := target.describe
  if element == 0 then
    changePdfState fun state => { state with
      destinations := state.destinations.push { target, x, y, view }
      destinationNames := state.destinationNames.insert name }
  else
    let object ← elementObject name
    changePdfState fun state => { state with
      destinations := state.destinations.push { target, x, y, view, element? := some (object, element) }
      filledObjects := state.filledObjects.insert object }

/-! ## Hidden spaces -/

private def outHiddenSpaces (isOn : Bool) : Proc Unit := proc do
  changePdfState ({ · with hasHiddenSpaces := isOn })
  addMark (.hiddenSpaces isOn)

/-- Lets the gaps between words have hidden spaces on a page or in a form if they had them in the one before. -/
def startHiddenSpaces : Proc Unit := proc do
  if (← pdfState).hasHiddenSpaces then addMark (.hiddenSpaces true)

/-! ## All of them -/

/-- Lets the PDF have an object, an image or a form, now that something in it refers to that. -/
private def need (object : Nat) : TexM Unit := do
  let compress := (← pdfCompressLevel.get) > 0
  changePdfState fun state =>
    if let some raw := state.waitingObjects[object]? then { state with
      waitingObjects := state.waitingObjects.erase object
      extras.objects := state.extras.objects.push { raw with compress } }
    else if let some image := state.waitingImages[object]? then { state with
      waitingImages := state.waitingImages.erase object
      extras.images := state.extras.images.push image }
    else if let some form := state.waitingForms[object]? then { state with
      waitingForms := state.waitingForms.erase object
      neededForms := state.neededForms ++ [form] }
    else state

/-- Carries out the whatsit `p`, which is one of pdfTeX's and has its reference point at (`curH`, `curV`). -/
def outPdfWhatsit (enclosure : Enclosure) (p : Pointer) : Proc Unit := proc do
  let kind ← subtype p
  if !(← isPdfOutput.get) && kind != pdfSavePosNode then pdfError "ext4" "pdf node ended up in DVI mode"
  if kind == pdfLiteralNode then outLiteral p
  else if kind == pdfColorstackNode then outColor p
  else if kind == pdfSetmatrixNode then outMatrix p
  else if kind == pdfSaveNode then outSave
  else if kind == pdfRestoreNode then outRestore
  else if kind == pdfRefObjNode || hasSize kind then
    let object := (← pdfObject p).toNatClampNeg
    need object
    let x ← onPaperH (← curH.get)
    let y ← onPaperV (← curV.get)
    if kind == pdfRefXformNode then
      if ← writesSynctex.get then recordForm (Int32.ofNat object)
      if ← marksSources.get then markSource (p + 1)
      addMark (.form object x y)
    else if kind == pdfRefXimageNode then
      let depth ← depth p
      if ← marksSources.get then markSource (p + 1)
      addMark (.image object x (y + depth.toInt) (← width p).toInt ((← height p) + depth).toInt)
      let { clearPictures, groupedPages, .. } ← pdfState
      if clearPictures.contains object || groupedPages.contains object then changePdfState ({ · with awaitsGroup := true })
  else if kind == pdfSavePosNode then
    setPdfItem pdfLastXposCode (Int32.ofInt (← onPaperH (← curH.get)))
    setPdfItem pdfLastYposCode (Int32.ofInt ((← pdfState).pageHeight - (← onPaperV (← curV.get))))
  else if kind == pdfRunningLinkOffNode || kind == pdfRunningLinkOnNode then
    changePdfState ({ · with areLinksRunning := kind == pdfRunningLinkOnNode })
  else if kind == pdfFakeSpaceNode then addMark (.hiddenSpace (← onPaperH (← curH.get)) (← onPaperV (← curV.get)))
  else if kind == pdfInterwordSpaceOnNode || kind == pdfInterwordSpaceOffNode then
    outHiddenSpaces (kind == pdfInterwordSpaceOnNode)
  else if ← doingLeaders.get then return
  else if kind == pdfAnnotNode || kind == pdfStartLinkNode || kind == pdfEndLinkNode || kind == pdfDestNode then
    if (← pdfState).isInForm then
      let what := if kind == pdfAnnotNode then "annotations" else if kind == pdfDestNode then "destinations"
        else "link annotations"
      pdfError "ext4" s!"{what} cannot be inside an XForm"
    else if kind == pdfAnnotNode then outAnnotation enclosure p
    else if kind == pdfStartLinkNode then startLink enclosure p
    else if kind == pdfEndLinkNode then endLink
    else outDestination enclosure p
  else warnIgnored kind

/-! ## Pages and forms -/

/-- Takes the marks that were made on a page or form, and magnifies them. The point at `origin` on both axes stays where
it is. -/
def takeMarks (origin : Tex.Scaled) : TexM (Array Mark) := do
  let { savedTransforms, .. } ← pdfState
  if !savedTransforms.isEmpty then
    pdfFailure s!"pdftex: {savedTransforms.length} unmatched \\pdfsave after page shipout"
  changePdfState ({ · with transform? := none })
  let marks ← (← env).marks.swap #[]
  let mag ← magSet.get
  return if mag == 1000 then marks else marks.map (magnifyMark mag origin)

/-- Takes the annotations and destinations that were made on a page, and magnifies them like its marks. Links come last, so
that they are on top of the others. -/
def takeAnnotations (origin : Tex.Scaled) : TexM (Array Annotation × Array PdfTex.Destination) := do
  let { annotations, destinations, .. } ← pdfState
  let (links, others) := annotations.partition (·.action.isSome)
  let annotations := others ++ links
  changePdfState fun state => { state with
    annotations := #[], destinations := #[], openLinks := state.openLinks.map ({ · with part := none }) }
  let mag ← magSet.get
  if mag == 1000 then return (annotations, destinations)
  let point := magnifyPoint mag origin
  return (annotations.map fun a => { a with
      x := point a.x, y := point a.y, width := magnify mag a.width, height := magnify mag a.height },
    destinations.map fun d => { d with
      x := point d.x, y := point d.y
      view := match d.view with
        | .fitR x y width height => .fitR (point x) (point y) (magnify mag width) (magnify mag height)
        | view => view })

end Tex.Engine
