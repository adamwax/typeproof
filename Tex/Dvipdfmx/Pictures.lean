import Pdf.Measure
import Tex.Dvipdfmx.Links

/-!
# Images and forms
-/

namespace Tex.Dvipdfmx

open Engine (TexM addMark changePdfState)
open Pdf (Matrix Rectangle)

/-! ## Drawing -/

/-- Draws an image or a form, given its number and its area in PDF points. -/
def draw (number : Nat) (isForm : Bool) (natural : Rectangle) (placement : Placement) : SpecialM Unit := do
  let { width?, height?, depth?, across, up, matrix, box?, isCut, .. } := placement
  let { x, y, .. } ← read
  /- The mark of an image has its origin at the lower left corner, while a page of a PDF can start elsewhere. -/
  let (left, low) := if isForm then (0, 0) else (natural.left, natural.low)
  let asked := box?.getD natural
  let part : Rectangle := {
    left := asked.left - left, low := asked.low - low, right := asked.right - left, high := asked.high - low }
  let total? := if height?.isNone && depth?.isNone then none else some (height?.getD 0 + depth?.getD 0)
  let (across, up) := match width?.map (· / part.width), total?.map (· / part.height) with
    | some across, some up => (across, up)
    | some scale, none | none, some scale => (scale, scale)
    | none, none => (across, up)
  let start := if box?.isSome then Matrix.translate (-part.left) (-part.low) else Matrix.translate left low
  let lowered := Matrix.translate 0 (if isForm then 0 else -(depth?.getD 0))
  let matrix := start * Matrix.scale across up * lowered * matrix
  let mark (x y : Tex.Scaled) (across up : Float) : SpecialM Mark := do
    if isForm then return .form number x y
    return .image number x y (← toScaled (natural.width * across)) (← toScaled (natural.height * up))
  let isPlain := matrix.b == 0 && matrix.c == 0 && if isForm then matrix.a == 1 && matrix.d == 1 else matrix.a > 0 && matrix.d > 0
  let isCut := isCut && box?.any (· != natural)
  if isPlain && !isCut then addMark (← mark (x + (← toScaled matrix.e)) (y - (← toScaled matrix.f)) matrix.a matrix.d)
  else
    let edge := if isCut then [part.left, part.low, part.width, part.height].foldl (init := " ".toUTF8)
      (fun out value => (Pdf.Serialize.object (real value) out).push 32) ++ "re W n".toUTF8 else .empty
    addMark (.literal x y ("q ".toUTF8 ++ matrixOperator matrix ++ edge))
    addMark (← mark x y 1 1)
    addMark (.literal x y "Q".toUTF8)
  cover (← onPaper (part.transform matrix))
  if isForm then showAnnotations number matrix
where
  /-- Puts the annotations of a form onto the page. Each time after the first, they are new objects. -/
  showAnnotations (number : Nat) (matrix : Matrix) : SpecialM Unit := do
    let some annotations := (← specials).formAnnotations[number]? | return
    for { annotation, isLink } in annotations do
      let left ← toPoints annotation.x
      let low ← toPoints (-annotation.y)
      let area : Rectangle := {
        left, low, right := left + (← toPoints annotation.width), high := low + (← toPoints annotation.height) }
      let { left, top, right, bottom } ← shown (← onPaper (area.transform matrix))
      putAnnotation { annotation with x := left, y := bottom, width := right - left, height := bottom - top } isLink
    let next ← annotations.mapM fun { annotation, isLink } =>
      return { annotation := { annotation with object := ← Engine.newObject }, isLink }
    changeSpecials fun state => { state with formAnnotations := state.formAnnotations.insert number next }

/-! ## Images -/

/-- The object of an image and its area. The PDF has each image only once. -/
private def loadImage (file : String) (page : Int) (box : PdfTex.PageBox) (attributes : ByteArray) :
    TexM (Except String (Nat × Rectangle)) := do
  if page < 0 then return .error s!"Invalid page number: {page}"
  let page := max 1 page.toNat
  let boxNumber : Nat := match box with | .media => 0 | .crop => 1 | .bleed => 2 | .trim => 3 | .art => 4
  let key := s!"{page} {boxNumber} {Pdf.Syntax.latin1 attributes} {file}"
  if let some known := (← specials).images[key]? then return .ok known
  let some data ← Engine.readBytes file | return .error s!"Could not find file: {file}"
  match Pdf.imageArea data page box with
  | .error problem => return .error s!"{file}: {problem}"
  | .ok area =>
    let object ← Engine.newObject
    let file := (← ((← Engine.env).files.pathInTexLive file).toBaseIO).toOption.getD file
    let pagesBefore := (← (← Engine.env).pages.get).size
    let data := (Pdf.Bmp.toPng? data).getD data
    let image : PdfTex.Image := { object, file, data, page := .number page, box, attributes, pagesBefore }
    changePdfState fun state => { state with extras.images := state.extras.images.push image }
    changeSpecials fun state => { state with images := state.images.insert key (object, area) }
    return .ok (object, area)

/-- Carries out `pdf:image`. -/
def addImage : SpecialM Unit := do
  let name? ← readName?
  let placement ← readPlacement
  let file := Engine.decode (← readString)
  let entries ← readDict?
  match ← loadImage file placement.page placement.pageBox (Pdf.Serialize.items entries .empty) with
  | .error problem => throw s!"Image inclusion failed. {problem}"
  | .ok (number, area) =>
    if let some name := name? then
      if !(← specials).objects.contains name then
        changeSpecials fun state => { state with
          objects := state.objects.insert name { number, meaning := .drawing false area, isClosed := true } }
      else warn s!"Object @{name} already defined."
    if !placement.isHidden then draw number false area placement

/-! ## Forms -/

/-- Carries out `pdf:bxobj`. What comes now belongs to a form rather than to the page. -/
def beginForm : SpecialM Unit := do
  let name ← readName
  let { width?, height?, depth?, box?, .. } ← readPlacement
  if (← specials).objects[name]?.any (!·.meaning matches .unknown) then throw s!"Object @{name} already defined."
  let area := box?.getD { left := 0, low := -(depth?.getD 0), right := width?.getD 0, high := height?.getD 0 }
  let { x, y, .. } ← read
  let marks ← (← Engine.env).marks.swap #[]
  let { annotations, .. } ← Engine.pdfState
  changePdfState ({ · with annotations := #[] })
  changeSpecials fun state =>
    let { resources, graphics, savedGraphics, openForms, links, .. } := state
    let form : OpenForm := { name, x, y, area, marks, annotations, links, resources, graphics, savedGraphics }
    { state with
      openForms := form :: openForms, resources := {}, graphics := { graphics with transform? := none }, savedGraphics := []
      links := #[]
      link? := state.link?.map ({ · with isInside := false, seen := 0 }) }
  showColors

/-- A mark on a form, whose upper left corner was at a place on the page. -/
private def moved (left top : Tex.Scaled) : Mark → Mark
  | .glyph font code x y => .glyph font code (x - left) (y - top)
  | .word font x y word => .word font (x - left) (y - top) word
  | .rule x y width height => .rule (x - left) (y - top) width height
  | .literal x y content => .literal (x - left) (y - top) content
  | .special x y content => .special (x - left) (y - top) content
  | .image object x y width height => .image object (x - left) (y - top) width height
  | .form object x y => .form object (x - left) (y - top)
  | .hiddenSpace x y => .hiddenSpace (x - left) (y - top)
  | mark => mark

/-- Carries out `pdf:exobj`. -/
def endForm : SpecialM Unit := do
  let form :: openForms := (← specials).openForms | throw "Tried to close a nonexistent form XObject."
  let { name, x, y, area, marks := pageMarks, resources, graphics, savedGraphics, .. } := form
  let attributes ← readDict?
  endGraphics
  let marks ← (← Engine.env).marks.swap pageMarks
  let { left, low, right, high } := area
  let mag ← Engine.magSet.get
  let place := moved (x + (← toScaled left)) (y - (← toScaled high))
  let object ← objectNumber name
  let matrix : Pdf.Dict := ⟨#[("Matrix", .array #[1, 0, 0, 1, real left, real low])]⟩
  let width := Engine.magnify mag ((← toScaled right) - (← toScaled left))
  let height := Engine.magnify mag ((← toScaled high) - (← toScaled low))
  let page : Page := {
    width, height, marks := marks.map fun mark => Engine.magnifyMark mag 0 (place mark)
    attributes := Pdf.Serialize.items attributes (Pdf.Serialize.items matrix .empty)
    resources := Pdf.Serialize.items (← specials).resources .empty }
  changePdfState fun state => { state with extras.forms := state.extras.forms.push { object, page } }
  let count := pageMarks.size
  let isLink := (← specials).links.contains
  let annotations := (← Engine.pdfState).annotations.mapIdx fun k annotation =>
    { annotation := { annotation with x := annotation.x - x, y := annotation.y - y }, isLink := isLink k }
  changePdfState ({ · with annotations := form.annotations })
  changeSpecials fun state => { state with
    openForms, resources, graphics, savedGraphics, links := form.links
    formAnnotations := if annotations.isEmpty then state.formAnnotations else state.formAnnotations.insert object annotations
    objects := state.objects.insert name { number := object, meaning := .drawing true area, isClosed := true }
    link? := state.link?.map ({ · with isInside := true, seen := count }) }
  showColors

/-- Carries out `pdf:uxobj`. A form can come later than its first use, but until then nothing is known of its size. -/
def useDrawing : SpecialM Unit := do
  let name ← readName
  let placement ← readPlacement
  let number ← objectNumber name
  match (← specials).objects[name]?.elim .unknown (·.meaning) with
  | .drawing isForm area => draw number isForm area placement
  | .unknown =>
    let nowhere : Rectangle := { left := 0, low := 0, right := 0, high := 0 }
    draw number true nowhere { placement with width? := none, height? := none, depth? := none }
  | _ => throw s!"Specified XObject doesn't exist: {name}"

end Tex.Dvipdfmx
