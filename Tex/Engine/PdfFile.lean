import Tex.Engine.ShipOut
import Tex.PdfTeX.Conversions
import Tex.WordGap

/-!
# The PDF file

The pages and what pdfTeX's primitives made go to a writer that the program supplies.
-/

namespace Tex.Engine

/-- The fonts of the job. A font's index is its number, so the first one is `\nullfont`. -/
private def fontsInUse : TexM (Array FontUse) := do
  let mag ← magSet.get
  let { fontExtras, .. } ← pdfState
  let mut fonts := #[]
  for f in upTo nullFont (← fontPtr.get) do
    let original ← originalFont.get f
    let original := if original == nullFont then f else original
    fonts := fonts.push {
      name := decode (← stringBytes (← fontName.get original)), size := magnify mag (← fontSize.get f).toInt
      expansion := (← expansion.get f).toInt
      shortGap? := (shortGap? (← space f).toInt).map (magnify mag)
      extras := fontExtras.getD original.toNatClampNeg {} }
  return fonts

/-- The OpenType fonts that something on the pages is in. -/
private def wordFontsInUse : TexM (Array WordFont) := do
  let mag ← magSet.get
  let mut data : Std.HashMap String ByteArray := {}
  let mut fonts := #[]
  for f in (← xeTeXState).usedFonts do
    let some { font, file, number, .. } ← openedFont? f | continue
    if !data.contains file then data := data.insert file ((← readBytes file).getD .empty)
    fonts := fonts.push { file, data := data.getD file .empty, number, size := magnify mag font.size, options := font.options }
  return fonts

/-- All that the job has typeset. -/
private def typesetDocument : TexM Document := do
  if ← isXeTeX.get then Dvipdfmx.finish
  let state ← pdfState
  let pages := (← (← env).pages.get).mapIdx fun k page => { page with object := state.pageObjects.getD (k + 1) 0 }
  let pagesAttributes := state.extras.pagesAttributes ++ (← parameterText (← pdfPagesAttr.get))
  let generateToUnicode := (← pdfGenToUnicode.get) > 0 || (← isXeTeX.get)
  let date ← creationDate
  let seed := state.trailerId.getD (date.toUTF8 ++ (← stringBytes (← jobName.get)))
  let mag ← magSet.get
  let dviMagnification? := if ← isPdfOutput.get then none else some mag.toNatClampNeg
  let sources := (← (← env).sources.get).map (·.path)
  return { fonts := ← fontsInUse, wordFonts := ← wordFontsInUse, pages, sources, dviMagnification?, extras := { state.extras with
    pagesAttributes, generateToUnicode
    date := if (← pdfInfoOmitDate.get) == 0 then some date else none
    id := if seed.isEmpty then .empty else PdfTex.md5 seed } }

/-- pgf lists what its pictures need of a page, such as transparent colours, in three objects that all pages share. It writes them at the end
of the document. Until then, macros have the numbers of the objects and the lists. -/
private def listsOfPgf : List (String × String) := [
  ("pgf@sys@pdf@extgs@objnum", "pgf@sys@pgf@resource@list@extgs"),
  ("pgf@sys@pdf@pattern@objnum", "pgf@sys@pgf@resource@list@patterns"),
  ("pgf@sys@pdf@colrospaces@objnum", "pgf@sys@pgf@resource@list@colorspaces")]

/-- What a macro without parameters stands for. -/
private def macroText? (name : String) : TexM (Option ByteArray) := do
  let some p ← knownName? name | return none
  if (← eqType p) != callCmd then return none
  return some (← textOf (← link (← equiv p)))

private def writeListsOfPgf : TexM Unit := do
  for (numberName, listName) in listsOfPgf do
    let some number := (← macroText? numberName).bind (decode · |>.toNat?) | continue
    if (← pdfState).filledObjects.contains number then continue
    let some list ← macroText? listName | continue
    changePdfState fun state => { state with
      extras.objects := state.extras.objects.push { number, content := "<<".toUTF8 ++ list ++ ">>".toUTF8 } }

/-- Adds the letters that TeX fonts do not have, in the order of the source, where those of words were read that OpenType fonts do not have, and what
has come from which files of the source. -/
private def withLostLetters (document : Document) : TexM Document := do
  let { sources, packagePlaces, lostLetters, letterPlaces, .. } ← env
  let sources ← sources.get
  let placeOf (place : SourcePlace) : MarkPlace := let { file, line, column, .. } := place.byte sources; { file, line, column }
  let order := compareLex (compareOn LostLetter.place) (compareLex (compareOn LostLetter.char) (compareOn LostLetter.font))
  let lostLetters := ((← lostLetters.get).toArray.qsort fun a b => (order a b).isLT).map fun { font, char, place, isMath } =>
    { font := font.toNatClampNeg, char := char.toUInt32, place := placeOf place, isMath }
  let letterPlaces := (← letterPlaces.get).fold (init := {}) fun known (char, word, offset) place =>
    let { file, line, column } := placeOf word
    known.insert (char, { file, line, column := column + offset }) (placeOf place)
  let packagePlaces := (← packagePlaces.get).fold (init := {}) fun known place origins =>
    known.insert (placeOf place) ((origins.toArray.qsort (· < ·)).map placeOf)
  return { document with lostLetters, letterPlaces, packagePlaces, openers := sources.map (placeOf ·.opener) }

/-- What the job has typeset so far, while it is still under way. -/
def documentSoFar : TexM Document := do
  let { pages, pdf, specials, .. } ← env
  let (pagesNow, pdfNow, specialsNow) := (← pages.get, ← pdf.get, ← specials.get)
  writeListsOfPgf
  let document ← typesetDocument
  -- Macros can still add to the objects that this has completed.
  pages.set pagesNow
  pdf.set pdfNow
  specials.set specialsNow
  return document

/-- Where the links and the outline of a document lead inside it, without repetitions. -/
private def targets (document : Document) : Array PdfTex.Target := Id.run do
  let { pages, extras, .. } := document
  let links := pages.flatMap fun page => page.annotations.filterMap (·.action)
  let mut found := #[]
  let mut seen : Std.HashSet String := {}
  for action in links ++ extras.outlines.map (·.action) ++ extras.openAction.toArray do
    if let .goto target none .. := action then
      if !seen.contains target.describe then
        seen := seen.insert target.describe
        found := found.push target
  return found

/-- Warns about destinations that links lead to but no page has, and puts them on the first page. -/
private def withMissingDestinations (document : Document) : TexM Document := do
  let { destinationNames, elementObjects, filledObjects, .. } ← pdfState
  let mut missing := #[]
  for target in (targets document).reverse do
    if let .page n _ := target then
      if n < document.pages.size then continue
      warnAbout "dest" s!"{target.describe} has been referenced but does not exist!"
    else
      if destinationNames.contains target.describe then continue
      warnAbout "dest" s!"{target.describe} has been referenced but does not exist, replaced by a fixed one"
      missing := missing.push { target, x := 0, y := 0, view := .fit }
    printLn
  for (name, object) in elementObjects.toArray.qsort (·.2 > ·.2) do
    if !filledObjects.contains object then
      warnAbout "structure dest" s!"{name} has been referenced but does not exist" (startsLine := false)
      printLn
  return { document with pages := document.pages.modify 0 fun page =>
    { page with destinations := page.destinations ++ missing } }

/-- Writes the PDF file, if there are pages and a writer for them, and reports how long it is if the pages don't also go
to a DVI file. -/
def finishPdfFile : Proc Unit := proc do
  let document ← typesetDocument
  let some writePdf := (← env).writePdf? | return
  if document.pages.isEmpty then
    let { objects, images, forms, .. } := document.extras
    if !images.isEmpty || !forms.isEmpty || objects.any (·.stream.isSome) then
      warnAbout "" "pdftex: dangling objects discarded, no output file produced."
    return
  if (← isPdfOutput.get) && (← pdfState).settled?.any (·.draftMode > 0) then
    return ← warnAbout "" "\\pdfdraftmode enabled, not changing output pdf"
  let document ← withLostLetters (← withMissingDestinations document)
  match ← (writePdf document).toBaseIO with
  | .error problem => printNl s!"! The PDF file cannot be written: {problem}"
  | .ok (bytes, complaints) =>
    for complaint in complaints do if complaint.contains '\n' then printLines complaint else printNl complaint
    let name := s!"{decode (← stringBytes (← jobName.get))}.pdf"
    let isWritten ← writeBytes name bytes
    if (← isPdfOutput.get) || !isWritten then
      let count := document.pages.size
      let size := if ← isXeTeX.get then "" else s!", {bytes.size} bytes"
      printNl (if isWritten then s!"Output written on {name} ({count} page{if count == 1 then "" else "s"}{size})."
        else s!"! {name} cannot be written.")

end Tex.Engine
