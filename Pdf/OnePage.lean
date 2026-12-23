import Pdf.Write

/-!
# A page by itself

While someone types, the page with that place is a small PDF of its own, which takes the place of the one in the whole PDF. It has what
the page needs of the document. Its links lead to other pages by names, or by the numbers of these pages, which count from 0.
-/

namespace Pdf.OnePage

open Tex (Document Mark)
open Tex.PdfTex (Action Target)

/-! ## What a page needs -/

/-- Where the bytes in front of a position start that `accept` takes. -/
private def skipBack (accept : UInt8 → Bool) (raw : ByteArray) : (position : Nat) → Nat
  | 0 => 0
  | position + 1 => if accept (Syntax.byteAt raw position) then skipBack accept raw position else position + 1

/-- The objects that a raw text refers to, such as 12 in `12 0 R`. -/
def references (raw : ByteArray) : List Nat := Id.run do
  let mut found := []
  for index in [4:raw.size] do
    if Syntax.byteAt raw index == 'R'.toUInt8 && !Syntax.isRegular (Syntax.byteAt raw (index + 1)) then
      let generationEnd := skipBack Syntax.isSpace raw index
      let generation := skipBack Syntax.isDigit raw generationEnd
      let numberEnd := skipBack Syntax.isSpace raw generation
      let number := skipBack Syntax.isDigit raw numberEnd
      if number < numberEnd && numberEnd < generation && generation < generationEnd && generationEnd < index then
        found := ((Syntax.natural? raw number).elim 0 (·.1)) :: found
  return found

/-- What pages can need of the last whole PDF. -/
structure Last where
  /-- Where links with a number lead. -/
  numbered : Std.HashMap Nat Object := {}
  /-- All objects that macros have made. Some get their content only at the end of the document, such as the one in which pgf lists
  transparent colours. -/
  objects : Std.HashMap Nat Tex.PdfTex.RawObject := {}
  /-- The hashes of all texts that can refer to objects. If one of these texts has changed, its numbers can stand for others. -/
  texts : Std.HashSet UInt64 := {}

/-- What there is to refer to. -/
private structure Objects where
  raw : Std.HashMap Nat Tex.PdfTex.RawObject
  images : Std.HashMap Nat Tex.PdfTex.Image
  forms : Std.HashMap Nat Tex.PdfTex.Form
  last : Last

/-- What a page needs of a document, each once. -/
private structure Needs where
  fonts : Array Nat := #[]
  wordFonts : Array Nat := #[]
  sources : Array Nat := #[]
  objects : Std.HashSet Nat := {}
  /-- Objects without content, as they are in the last whole PDF. -/
  completed : Array Tex.PdfTex.RawObject := #[]

private def add (known : Array Nat) (number : Nat) : Array Nat := if known.contains number then known else known.push number

/-- Adds what a mark needs, apart from images and forms. -/
private def Needs.addMark (needs : Needs) : Mark → Needs
  | .glyph font .. => { needs with fonts := add needs.fonts font }
  | .word font .. => { needs with wordFonts := add needs.wordFonts font }
  | .source file .. => { needs with sources := add needs.sources file }
  | _ => needs

private def drawn (marks : Array Mark) : List Nat :=
  marks.foldl (init := []) fun found mark => match mark with
    | .image object .. | .form object .. => object :: found
    | _ => found

/-- The objects that a raw text refers to, each with whether it stands for the same in the last whole PDF. -/
private def Last.referredTo (last : Last) (raw : ByteArray) : List (Nat × Bool) :=
  let isKnown := last.texts.contains (hash raw)
  (references raw).map (·, isKnown)

/-- Adds some objects with all that they need in turn. -/
private partial def Needs.addObjects (needs : Needs) (objects : Objects) : List (Nat × Bool) → Needs
  | [] => needs
  | (object, isKnown) :: rest =>
    if needs.objects.contains object then needs.addObjects objects rest
    else
      let needs := { needs with objects := needs.objects.insert object }
      if let some { page, .. } := objects.forms[object]? then
        (page.marks.foldl Needs.addMark needs).addObjects objects <|
          (drawn page.marks).map (·, false) ++ objects.last.referredTo page.attributes ++ objects.last.referredTo page.resources ++ rest
      else if let some { attributes, colorSpace, .. } := objects.images[object]? then
        needs.addObjects objects (colorSpace.toList.map (·, false) ++ objects.last.referredTo attributes ++ rest)
      else if let some { content, stream, .. } := objects.raw[object]? then
        needs.addObjects objects (objects.last.referredTo (stream.getD content) ++ rest)
      else if let some raw := if isKnown then objects.last.objects[object]? else none then
        { needs with completed := needs.completed.push raw }.addObjects objects (objects.last.referredTo (raw.stream.getD raw.content) ++ rest)
      else needs.addObjects objects rest

/-! ## Links -/

/-- The destinations of a document that have numbers, as links from elsewhere write them. -/
private def numbered (document : Document) : Std.HashMap Nat Object :=
  document.pages.zipIdx.foldl (init := {}) fun found (page, index) =>
    page.destinations.foldl (init := found) fun found destination => match destination.target, Write.destination page 0 destination with
      | .number number, .array place => found.insertIfNew number (.array (place.set! 0 (.int index)))
      | _, _ => found

/-- What a link does. Where it would refer to another page or to a destination there, it gives the number of that page. -/
private def link (numbered : Std.HashMap Nat Object) (action : Action) : Action :=
  let leadTo (place : ByteArray) : Action :=
    .user (Serialize.text " >>" (Serialize.text "/Subtype /Link /A << /S /GoTo /D " .empty ++ place))
  match action with
  | .goto (.page index view) none .. =>
    leadTo (((Serialize.natural index (Serialize.text "[" .empty)).push 32 ++ view).push ']'.toUInt8)
  | .goto (.number number) none .. => leadTo (Serialize.object (numbered.getD number .null) .empty)
  | action => action

/-- A page with links as they have to be in a PDF of its own. Nothing leads there by way of its destinations. -/
def alone (last : Last) (page : Tex.Page) : Tex.Page := { page with
  destinations := #[]
  annotations := page.annotations.map fun annotation => { annotation with action := annotation.action.map (link last.numbered) } }

/-! ## The page -/

/-- What pages can need of a whole PDF. -/
def Last.ofDocument (document : Document) : Last :=
  let { fonts, pages, extras, .. } := document
  let ofPage (page : Tex.Page) : List ByteArray := page.attributes :: page.resources :: page.annotations.toList.map (·.attributes)
  let texts := extras.pagesAttributes :: extras.catalog :: pages.toList.flatMap ofPage ++ extras.forms.toList.flatMap (ofPage ·.page) ++
    extras.images.toList.map (·.attributes) ++ fonts.toList.map (·.extras.attributes) ++
    extras.objects.toList.map fun { content, stream, .. } => stream.getD content
  { numbered := OnePage.numbered document, objects := .ofArray (extras.objects.map fun object => (object.number, object)), texts := .ofList (texts.map hash) }

/-- The last page of a document as a document of its own. -/
def ofLast (document : Document) (last : Last) : Document :=
  let { fonts, wordFonts, sources, dviMagnification?, extras, .. } := document
  let page := document.pages.back?.getD default
  let texts := page.annotations.foldl (init := [page.attributes, page.resources, extras.pagesAttributes, extras.catalog])
    fun texts { attributes, action, .. } => match action with
      | some (.user content) => content :: attributes :: texts
      | _ => attributes :: texts
  let roots := (drawn page.marks).map (·, false) ++ texts.flatMap last.referredTo
  -- Packages like cmap give a font a map to its text.
  let ofFonts (needs : Needs) := needs.fonts.toList.flatMap fun font => last.referredTo (fonts[font]?.elim .empty (·.extras.attributes))
  let needs := page.marks.foldl Needs.addMark {}
  let needs := if roots.isEmpty && (ofFonts needs).isEmpty then needs else
    let objects : Objects := {
      raw := .ofArray (extras.objects.map fun object => (object.number, object))
      images := .ofArray (extras.images.map fun image => (image.object, image))
      forms := .ofArray (extras.forms.map fun form => (form.object, form))
      last }
    let needs := needs.addObjects objects roots
    needs.addObjects objects (ofFonts needs)
  let wordFontPlaces := needs.wordFonts.zipIdx.foldl (init := Array.replicate wordFonts.size 0) fun places (old, new) =>
    places.setIfInBounds old new
  -- A file can come up twice if it has changed since the job started to read it.
  let paths := needs.sources.map (sources.getD · "")
  let files := paths.toList.eraseDups.toArray
  let filePlaces := (needs.sources.zip paths).foldl (init := Array.replicate sources.size 0) fun places (old, path) =>
    places.setIfInBounds old ((files.idxOf? path).getD 0)
  let renumbered (page : Tex.Page) : Tex.Page := { alone last page with
    marks := page.marks.map fun mark => match mark with
      | .word font x y word => .word (wordFontPlaces.getD font 0) x y word
      | .source file line column => .source (filePlaces.getD file 0) line column
      | mark => mark }
  { -- A font keeps its place, since the PDF's name for it has that number, and macros can have written the name into the page.
    fonts := fonts.mapIdx fun font use => if needs.fonts.contains font then use else { use with extras.characters := .empty }
    wordFonts := needs.wordFonts.map (wordFonts.getD · default)
    pages := #[renumbered page], sources := files, dviMagnification?
    extras := { extras with
      -- The document may not have come to the number of an object from the last whole PDF yet.
      objectCount := needs.completed.foldl (max · ·.number) extras.objectCount
      objects := extras.objects.filter (needs.objects.contains ·.number) ++ needs.completed
      images := extras.images.filter (needs.objects.contains ·.object) |>.map ({ · with pagesBefore := 0 })
      forms := extras.forms.filter (needs.objects.contains ·.object) |>.map fun form => { form with page := renumbered form.page }
      outlines := #[], openAction := none, info := .empty, date := none, names := .empty, trailer := .empty, id := .empty } }

end Pdf.OnePage
