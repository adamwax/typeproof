import Pdf.LostLetters
import Svg.Draw
import Svg.Latex
import Svg.Write

/-!
# Converting drawings

Turns an SVG file into a PDF, and into a file with its texts if LaTeX is to set them. What comes out only depends on the files that
go in and on what is asked for.
-/

namespace Svg

open Pdf (Matrix Rectangle)

/-- What is asked for. -/
structure Request where
  /-- Whether the page ends where the drawing does, and not where the file says. -/
  isCropped : Bool := false
  /-- Whether LaTeX sets the texts. -/
  hasLatex : Bool := false
  /-- Whether the pictures between the texts are pages of their own. Otherwise one page has all of them, below the texts. -/
  hasPages : Bool := true

/-- What has come of a drawing. -/
structure Converted where
  pdf : ByteArray
  /-- The file for LaTeX, given the name of the PDF. -/
  latex : String → String

/-- Puts all pictures before all texts. -/
private def flattened (layers : Array Layer) : Array Layer :=
  let items := layers.flatMap fun | .picture items => items | .text _ => #[]
  #[.picture items] ++ layers.filter (· matches .text _)

/-- What to tell the author about letters that no font has. -/
private def aboutBoxes (letters : Array String) (drawing : String) : Array Pdf.Embed.Remark :=
  let (stand, them) := if letters.size == 1 then ("a box stands", "it") else ("boxes stand", "them")
  if letters.isEmpty then #[] else #[{
    text := s!"no installed font has {Pdf.LostLetters.enumerate letters}, so {stand} for {them}"
    advice := s!"Upload one that has {them}, and name it in the drawing", drawing }]

/-- Notes which files are asked for. -/
private def noting (noted : IO.Ref Pdf.Embed.Ingredients) (files : Tex.FileAccess) : Tex.FileAccess := { files with
  read := fun name => do
    let file? ← files.read name
    noted.modify fun noted => if file?.isSome then { noted with found := noted.found.push name }
      else { noted with missing := noted.missing.push name }
    return file?
  ownFiles := fun endings => do
    noted.modify fun noted => { noted with endings := noted.endings ++ endings }
    files.ownFiles endings }

/-- Converts a drawing, or says why that is not possible. The PDF also says what the drawing asks for, also if that is in vain. -/
def convert (files : Tex.FileAccess) (drawing : String) (file : ByteArray) (request : Request) :
    IO (Except String Converted) := ExceptT.run do
  let noted ← IO.mkRef {}
  let files := noting noted files
  let root ← parse file
  let (width, height) := sizeOf root
  let points := 0.75
  let matrix : Matrix := { a := points, d := -points, f := points * height }
  let library ← Font.OpenType.Library.make files
  /- A large drawing gets smaller in a document, so it takes fewer pixels for each point. -/
  let density := max (4 / 3) (min 8 (2400 / (points * max width height)))
  let { hasLatex, hasPages, .. } := request
  let (items, { fonts, images, parts, remarks, boxes, .. }) ← ((drawFile root drawing 0 0 width height false).run
      { source := {}, matrix, viewport := (width, height), forLatex := hasLatex, hasParts := hasLatex && hasPages }).run
    { library, read := files.read, density }
  let remarks := remarks ++ aboutBoxes (boxes.filterMap Pdf.LostLetters.written?) drawing
  let page : Rectangle := { left := 0, low := 0, right := points * width, high := points * height }
  /- TeX can't have lengths over 16383 points. In a chart that's old, the mark for today can be as far away as that. -/
  let isUsable (area : Rectangle) : Bool := min area.width area.height > 0.001 && max area.width area.height < 16000
  let area := if request.isCropped then ((Area.ofItems items).filter isUsable).getD page else page
  let layers := if hasLatex then layersOf items else #[.picture items]
  let layers := if hasPages then layers else flattened layers
  /- A document only hears the remarks of a PDF that it shows, even if there is nothing in that. -/
  let isHeard := remarks.isEmpty || layers.any (· matches .picture _)
  let layers := if isHeard then layers else #[.picture #[]] ++ layers
  let pages := layers.filterMap fun | .picture items => some (items, area) | .text _ => none
  let pages := (if pages.isEmpty then #[(#[], area)] else pages) ++ parts.map fun { items, area, .. } => (items, area)
  let { found, missing, endings } ← noted.get
  let once (names : Array String) : Array String := names.toList.eraseDups.toArray
  let pdf := write drawing pages fonts images remarks { found := once found, missing := once missing, endings := once endings }
  return { pdf, latex := Latex.file layers area parts }

end Svg
