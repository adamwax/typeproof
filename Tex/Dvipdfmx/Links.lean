import Tex.Dvipdfmx.Objects
import Tex.XeTeX.Words

/-!
# Annotations and links

A link covers the characters and images between `pdf:bann` and `pdf:eann`, and with `dvipdfmx:catch_phantom` also the space
between them. In each line it's an annotation of its own. As for `xdvipdfmx`, a line is a box with as many boxes around it as the
one where the link started.
-/

namespace Tex.Dvipdfmx

open Engine (TexM changePdfState)
open Pdf (Dict)
open PdfTex (Area)

/-- What an annotation on the page has in the PDF besides its area, which the page decides. -/
private def attributesOf (entries : Dict) : ByteArray :=
  Pdf.Serialize.items ⟨entries.entries.filter fun (key, _) => key != "Type" && key != "Rect"⟩ .empty

/-- Adds an annotation to the page. -/
def putAnnotation (annotation : PdfTex.Annotation) (isLink : Bool) : TexM Unit := do
  let position := (← Engine.pdfState).annotations.size
  changePdfState fun state => { state with annotations := state.annotations.push annotation }
  if isLink then changeSpecials fun state => { state with links := state.links.push position }

private def addAnnotationAt (area : Area) (object : Nat) (entries : Dict) (isLink : Bool := false) : TexM Unit := do
  let { left, top, right, bottom } := area
  putAnnotation {
    object, x := left, y := bottom, width := right - left, height := bottom - top, attributes := attributesOf entries } isLink

/-- Where the page now shows an area. -/
def shown (area : Area) : TexM Area := return (← specials).graphics.transform?.elim area area.moved

/-- An area measured in PDF points from the place of the `\special`, as it is on the paper. -/
def onPaper (rectangle : Pdf.Rectangle) : SpecialM Area := do
  let { x, y, .. } ← read
  let { left, low, right, high } := rectangle
  return { left := x + (← toScaled left), top := y - (← toScaled high), right := x + (← toScaled right), bottom := y - (← toScaled low) }

/-- The object for an annotation, which macros can refer to by its name if it has one. -/
private def readAnnotationObject? : SpecialM (Option Nat) := do
  (← readName?).mapM fun name => do
    define name .annotation
    objectNumber name

/-- Carries out `pdf:ann`. -/
def addAnnotation : SpecialM Unit := do
  let object? ← readAnnotationObject?
  let { width?, height?, depth?, box?, .. } ← readPlacement
  let entries ← readTextDict
  let area ← onPaper (box?.getD { left := 0, low := -(depth?.getD 0), right := width?.getD 0, high := height?.getD 0 })
  addAnnotationAt (← shown area) (← object?.elim Engine.newObject pure) entries

/-! ## Links -/

/-- The area of a character or word. -/
private def areaOf? (mark : Mark) : TexM (Option Area) := do
  match mark with
  | .glyph font code x y =>
    let f := Int32.ofNat font
    let info ← Engine.charInfo f code.toUInt32.toInt32
    let sizes := Engine.heightDepth info
    return some { left := x, top := y - (← Engine.charHeight f sizes).toInt, right := x + (← Engine.charWidth f info).toInt
                  bottom := y + (← Engine.charDepth f sizes).toInt }
  | .word index x y { width, .. } =>
    let some f := (← Engine.xeTeXState).usedFonts[index]? | return none
    let some { font, .. } ← Engine.openedFont? f | return none
    let (ascent, descent) := font.face.lineMeasures
    return some { left := x, top := y - font.length ascent, right := x + width, bottom := y - font.length descent }
  | _ => return none

private def Area.around (first second : Area) : Area := {
  left := min first.left second.left, top := min first.top second.top
  right := max first.right second.right, bottom := max first.bottom second.bottom }

private def changeLink (change : OpenLink → OpenLink) : TexM Unit :=
  changeSpecials fun state => { state with link? := state.link?.map change }

/-- Adds an area, as the page shows it, to what the open link covers. -/
def cover (area : Area) : TexM Unit := do
  let { link?, areLinksOn, .. } ← specials
  if areLinksOn && link?.any (·.isInside) then
    let area ← shown area
    changeLink fun link => { link with area? := some (link.area?.elim area (Area.around area)) }

/-- Lets the open link cover the way from `start` to `stop`, if macros want that. -/
def coverWay (start stop : Engine.Scaled) : TexM Unit := do
  let some { height?, depth } := (← specials).strut? | return
  if start == stop then return
  let y ← Engine.onPaperV (← Engine.dviV.get)
  let height ← height?.getDM (return (← Engine.fontSize.get (← Engine.dviF.get)).toInt)
  cover { left := ← Engine.onPaperH (min start stop), top := y - height, right := ← Engine.onPaperH (max start stop), bottom := y + depth }

/-- Lets the open link cover what has come onto the page since the last time. -/
def coverMarks : TexM Unit := do
  let some { seen, .. } := (← specials).link? | return
  let marks := (← (← Engine.env).marks.get).extract seen
  for mark in marks do
    if let some area ← areaOf? mark then cover area
  changeLink ({ · with seen := seen + marks.size })

/-- Makes an annotation for what the open link covers in this box. -/
private def endPart : TexM Unit := do
  coverMarks
  let some { area? := some area, object?, entries, .. } := (← specials).link? | return
  addAnnotationAt area (← object?.elim Engine.newObject pure) entries (isLink := true)
  changeLink ({ · with area? := none, object? := none })

/-- Carries out `pdf:bann`. -/
def beginLink : SpecialM Unit := do
  if (← specials).link?.isSome then throw "Can't begin an annotation when one is pending."
  let object? ← readAnnotationObject?
  let entries ← readTextDict
  let link : OpenLink := { entries, object?, level := ← Engine.curS.get, seen := (← (← Engine.env).marks.get).size }
  changeSpecials ({ · with link? := some link })

/-- Carries out `pdf:eann`. -/
def endLink : SpecialM Unit := do
  if (← specials).link?.isNone then throw "Tried to end an annotation without starting one!"
  endPart
  changeSpecials ({ · with link? := none })

/-- Carries out `pdf:link` and `pdf:nolink`, between which nothing belongs to the open link. -/
def switchLinks (areOn : Bool) : TexM Unit := do
  coverMarks
  changeSpecials ({ · with areLinksOn := areOn })

/-- Carries out `dvipdfmx:catch_phantom`, which says whether links also cover the way between the things on the page. -/
def setStrut : SpecialM Unit := do
  let isOn ← match ← readWord with
    | "true" => pure true
    | "false" => pure false
    | _ => throw "A boolean value expected but not found..."
  changeSpecials ({ · with strut? := if isOn then some {} else none })
  let { height?, depth?, .. } ← readPlacement
  if isOn && (height?.isSome || depth?.isSome) then
    let height? := some (← toScaled (height?.getD 0))
    let depth ← toScaled (depth?.getD 0)
    changeSpecials ({ · with strut? := some { height?, depth } })

/-- Notes that a box starts in which the open link may go on. -/
def enterBox : TexM Unit := do
  if (← specials).link?.any (·.level == (← Engine.curS.get)) then
    coverMarks
    changeLink ({ · with isInside := true })

/-- Notes that a box ends, and with it perhaps a line of the open link. -/
def leaveBox : TexM Unit := do
  if (← specials).link?.any (·.level == (← Engine.curS.get)) then
    endPart
    changeLink ({ · with isInside := false })

/-- Notes that the page ends. -/
def leavePage : TexM Unit := do
  endPart
  changeLink ({ · with isInside := false, seen := 0 })
  let { links, linkMargin, .. } ← specials
  let margin ← toScaled linkMargin
  let grown (link : PdfTex.Annotation) : PdfTex.Annotation := { link with
    x := link.x - margin, y := link.y + margin, width := link.width + 2 * margin, height := link.height + 2 * margin }
  changePdfState fun state => { state with
    annotations := links.foldl (init := state.annotations) fun annotations position => annotations.modify position grown }
  changeSpecials ({ · with links := #[] })

end Tex.Dvipdfmx
