import Pdf.Measure
import Ps.Machine

/-!
# Links and bookmarks

`hyperref` and other packages have PostScript tell the PDF with `pdfmark` what links there are, where they lead, and what stands in the list of
bookmarks. The document then has all that as if pdfTeX's commands had made it.
-/

namespace Dvips

open Pdf (Dict Object)
open Pdf.Serialize (items object text)
open Ps (Note)
open Tex (Scaled)
open Tex.PdfTex (Action Annotation Destination Extras Outline Target View)

/-! ## As macros write it for pdfTeX -/

/-- The content of a string. Otherwise, `<` would begin one in hexadecimal. -/
private def raw (bytes : ByteArray) : ByteArray :=
  let string := Pdf.Serialize.string bytes .empty
  let content := string.extract 1 (string.size - 1)
  if Pdf.Syntax.byteAt content 0 == '<'.toUInt8 then text "\\" .empty ++ content else content

private def bytesOf (name : String) : ByteArray := ⟨(name.toList.map (·.toNat.toUInt8)).toArray⟩

/-- Where a mark on a page leads: to a destination with a name, or to a page, of which it says what to show. -/
private def target (entries : Dict) (page : Nat) : Target :=
  match entries.get "Dest" with
  | .name name => .name (raw (bytesOf name))
  | .string name => .name (raw name)
  | _ =>
    let index := match entries.get "Page" with
      | .name "Next" => page + 1
      | .name "Prev" => page - 1
      | number => number.toNat?.elim page (· - 1)
    let view := (entries.get "View").toItems
    let view := object (.array (if view.isEmpty then #[.name "XYZ", .null, .null, .null] else view)) .empty
    .page index (view.extract 1 (view.size - 1))

/-- What a mark does if somebody clicks on it. -/
private def action? (entries : Dict) (page : Nat) : Option Action :=
  let isLeading := ["Dest", "Page", "View"].any entries.contains
  match entries.get "Action" with
  | .dict action =>
    /- The first PDFs called the kind of an action so. Names in our PDFs are strings. -/
    let action := action.entries.map fun (key, value) => (if key == "Subtype" then "S" else key, match key, value with
      | "D", .name name => .string (bytesOf name)
      | _, value => value)
    some (.user (object (.dict ⟨action⟩) .empty))
  | .name "GoToR" => some (.goto (target entries page) (file := (entries.get "File").toBytes?.map raw))
  | _ => if isLeading then some (.goto (target entries page)) else none

/-- What programs say of something. Later words count more. -/
private def said (notes : Array Note) (isMeant : Note → Bool) : Dict :=
  (notes.filter isMeant).foldl (init := {}) fun all note => note.entries.entries.foldl (init := all) fun all (key, value) => all.insert key value

private def colored (entries : Dict) : Dict :=
  match entries.get "Color" with
  | .null => entries
  | color => entries.insert "C" color

/-! ## Pages -/

/-- Links and comments. Everything else that can lie on a page, such as the fields of a form, takes objects that programs give names to. -/
private def kindsOfAnnotation : List String :=
  ["Link", "Text", "FreeText", "Highlight", "Underline", "Squiggly", "StrikeOut", "Line", "Square", "Circle"]

private def annotation? (index : Nat) (page : Tex.Page) (note : Note) : Option Annotation := do
  let { kind := "ANN", entries, .. } := note | none
  let { left, low, right, high } ← Pdf.Rectangle.ofFloats? ((entries.get "Rect").toItems.filterMap (·.toFloat?))
  let subtype := (entries.get "Subtype").toName?.getD "Text"
  guard (kindsOfAnnotation.contains subtype)
  let kind := Pdf.Serialize.name subtype (text " /Subtype " .empty)
  let entries := colored entries
  let length := Pdf.Measure.ofPoints
  return {
    object := 0, x := length left, y := page.height - length low, width := length (right - left), height := length (high - low)
    attributes := items (entries.without ["Rect", "Subtype", "Color", "Action", "Dest", "Page", "View", "File", "SrcPg"]) .empty
    action := match action? entries index with
      | some (.user content) => some (.user (text " /A " kind ++ content))
      | none => some (.user kind)
      | action => action }

private def destination? (page : Tex.Page) (note : Note) : Option Destination := do
  let { kind := "DEST", entries, .. } := note | none
  let .name name := target (entries.only ["Dest"]) 0 | none
  let view := (entries.get "View").toItems
  let number? (place : Nat) : Option Float := (view.getD place .null).toFloat?
  let x (place : Nat) : Scaled := (number? place).elim 0 Pdf.Measure.ofPoints
  let y (place : Nat) : Scaled := (number? place).elim 0 (page.height - Pdf.Measure.ofPoints ·)
  let to (x y : Scaled) (view : View) : Destination := { target := .name name, x, y, view }
  return match view.getD 0 .null with
    | .name "Fit" => to 0 0 .fit
    | .name "FitB" => to 0 0 .fitB
    | .name "FitH" => to 0 (y 1) .fitH
    | .name "FitBH" => to 0 (y 1) .fitBH
    | .name "FitV" => to (x 1) 0 .fitV
    | .name "FitBV" => to (x 1) 0 .fitBV
    | .name "FitR" => to 0 0 (.fitR (x 1) (y 2) (x 3 - x 1) (y 2 - y 4))
    | _ => to (x 1) (y 2) (.xyz (((number? 3).filter (· > 0)).map fun zoom => (zoom * 1000).round.toUInt64.toNat))

/-- Adds what programs tell the PDF about a page. The annotations get the numbers of objects after `last`. -/
def addLinks (page : Tex.Page) (index : Nat) (notes : Array Note) (last : Nat) : Tex.Page :=
  let annotations := notes.filterMap (annotation? index page)
  let attributes := said notes fun note => note.kind == "PAGE" || note.subject? == some "ThisPage"
  { page with
    annotations := page.annotations ++ annotations.mapIdx fun place annotation => { annotation with object := last + 1 + place }
    destinations := page.destinations ++ notes.filterMap (destination? page), attributes := items attributes page.attributes }

/-! ## The document -/

private def outline? (note : Note) : Option Outline := do
  let { kind := "OUT", entries, .. } := note | none
  return {
    action := (action? entries 0).getD (.user .empty), count := (entries.get "Count").toInt?.getD 0
    title := raw ((entries.get "Title").toBytes?.getD .empty), attributes := items ((colored entries).only ["C", "F"]) .empty }

/-- Adds what programs tell the PDF about the whole document. -/
def addDetails (extras : Extras) (notes : Array Note) : Extras :=
  let start := said notes (·.kind == "DOCVIEW")
  /- Forms and layers would lack all that they consist of, because programs refer to it by names. -/
  let catalog := ((said notes (·.subject? == some "Catalog")).merge (start.only ["PageMode"])).without ["AcroForm", "OCProperties"]
  /- They count on another program to make the PDF. -/
  let info := (said notes fun note => note.kind == "DOCINFO" || note.subject? == some "DocInfo").without ["Producer"]
  { extras with
    outlines := extras.outlines ++ notes.filterMap outline?, openAction := (action? start 0).or extras.openAction
    info := items info extras.info, catalog := items catalog extras.catalog
    pagesAttributes := items (said notes (·.kind == "PAGES")) extras.pagesAttributes }

end Dvips
