import Font.Virtual
import Pdf.Content
import Pdf.HiddenSpaces
import Pdf.IncludedFonts
import Pdf.Measure
import Pdf.PageGroups
import Pdf.WriteBitmaps
import Pdf.WriteWords

/-! Writing a typeset document as a PDF file. -/

namespace Pdf

namespace Write

open Tex.PdfTex (Action Target)

/-- Known entries followed by raw ones from macros. -/
def dictionary (entries : Dict) (raw : ByteArray) : ByteArray :=
  Serialize.text " >>" ((Serialize.items entries (Serialize.text "<<" .empty)).push 32 ++ raw)

/-- A length in PDF points. -/
def length (value : Tex.Scaled) : Object := .real { mantissa := Content.thousandths value, places := 3 }

/-- Reads the content of a string that macros wrote, which may be in hexadecimal and its brackets. -/
def rawString (raw : ByteArray) : ByteArray :=
  if Syntax.byteAt raw 0 == '<'.toUInt8 then (Syntax.hexString raw 1).1 else (Syntax.literalString raw 0).1

def isMentioned (raw : ByteArray) (key : String) : Bool := (find? raw key 0).isSome

/-- An entry for a dictionary whose raw entries from macros do not already have one. -/
def unlessMentioned (raw : ByteArray) (key : String) (value : Object) : Array (String × Object) :=
  if isMentioned raw s!"/{key}" then #[] else #[(key, value)]

/-- Where things are in the file, for whatever refers to them. -/
structure Places where
  /-- The object of each page. -/
  pages : Array Nat
  /-- The object of each destination that macros gave a number. -/
  numbered : Std.HashMap Nat Nat

def target (places : Places) (isOutside : Bool) : Target → ByteArray
  | .name name => Serialize.string (rawString name) .empty
  | .number number => Serialize.reference (places.numbered.getD number (places.pages.getD 0 0)) 0 .empty
  | .page index view =>
    let page := if isOutside then Serialize.natural index .empty
      else Serialize.reference (places.pages.getD index (places.pages.getD 0 0)) 0 .empty
    ((Serialize.text "[" .empty ++ page).push 32 ++ view).push ']'.toUInt8

/-- The dictionary of an action. Macros write raw ones in full. -/
def action (places : Places) : Action → ByteArray
  | .user content => content
  | .goto destination file newWindow element =>
    let out := Serialize.text s!"<< /S /{if file.isSome then "GoToR" else "GoTo"}" .empty
    let out := file.elim out fun file => Serialize.string (rawString file) (Serialize.text " /F " out)
    let out := newWindow.elim out fun newWindow => Serialize.text s!" /NewWindow {newWindow}" out
    let out := Serialize.text " /D " out ++ target places file.isSome destination
    Serialize.text " >>" (if element.isEmpty then out else Serialize.text " /SD " out ++ element)

def destination (page : Tex.Page) (number : Nat) (destination : Tex.PdfTex.Destination) : Object :=
  let left := length destination.x
  let top := length (page.height - destination.y)
  let view : Array Object := match destination.view with
    | .xyz zoom => #[.name "XYZ", left, top, zoom.elim .null fun zoom => .real { mantissa := zoom, places := 3 }]
    | .fit => #[.name "Fit"]
    | .fitH => #[.name "FitH", top]
    | .fitV => #[.name "FitV", left]
    | .fitB => #[.name "FitB"]
    | .fitBH => #[.name "FitBH", top]
    | .fitBV => #[.name "FitBV", left]
    | .fitR x y width height =>
      #[.name "FitR", length x, length (page.height - y), length (x + width), length (page.height - y + height)]
  .array (#[Object.ref (destination.element?.elim number (·.2)) 0] ++ view)

def annotation (places : Places) (page : Tex.Page) (annotation : Tex.PdfTex.Annotation) : BuildM Unit := do
  let { object, x, y, width, height, attributes, action := leads } := annotation
  let low := page.height - y
  let rectangle : Object := .array #[length x, length low, length (x + width), length (low + height)]
  let entries : Dict := ⟨#[("Type", .name "Annot"), ("Rect", rectangle)]⟩
  let raw := match leads with
    | none => attributes
    | some (.user entries) => attributes.push 32 ++ entries
    | some leads => Serialize.text " /Subtype /Link /A " attributes ++ action places leads
  put object (.plain (dictionary entries raw))

/-- What a page or form draws with. -/
structure Uses where
  fonts : Array Nat := #[]
  wordFonts : Array Nat := #[]
  drawables : Array Nat := #[]

/-- Pages and forms of the document as the writer sees them. -/
structure Plan where
  faces : Array Content.Face
  wordFaces : Array (Option Content.WordFace)
  /-- For each font of the document, the first one with the same outlines. -/
  shared : Array Nat
  /-- The object of each font that others share. -/
  fonts : Array Nat
  drawables : Std.HashMap Nat Content.Drawable
  /-- The objects that macros have written. -/
  objects : Array Tex.PdfTex.RawObject := #[]

/-- What a page draws with, given the first font with the same outlines for each one. -/
def uses (shared : Array Nat) (page : Tex.Page) : Uses :=
  page.marks.foldl (init := {}) fun uses mark =>
    match mark with
    | .glyph font .. =>
      let font := shared.getD font 0
      if uses.fonts.contains font then uses else { uses with fonts := uses.fonts.push font }
    | .word font .. => if uses.wordFonts.contains font then uses else { uses with wordFonts := uses.wordFonts.push font }
    | .image object .. | .form object .. =>
      if uses.drawables.contains object then uses else { uses with drawables := uses.drawables.push object }
    | _ => uses

/-- What a page or form draws with, as entries for its dictionary. Macros can have written some for the same key, which then have
to be in one dictionary with those from here. -/
def resources (plan : Plan) (page : Tex.Page) : ByteArray :=
  let { fonts, wordFonts, drawables } := uses plan.shared page
  let section_ (key : String) (resources : Array (String × Nat)) : Array (String × Object) :=
    let entries := resources.foldl (init := (⟨#[]⟩ : Dict)) fun entries (name, object) => entries.insert name (.ref object 0)
    if resources.isEmpty then #[] else #[(key, .dict entries)]
  let wordFaces := wordFonts.filterMap (plan.wordFaces.getD · none)
  let entries := section_ "Font" (fonts.map (fun font => ((plan.faces.getD font default).name, plan.fonts.getD font 0))
      ++ wordFaces.map fun face => (face.name, face.object))
    ++ section_ "XObject" (drawables.filterMap fun object => plan.drawables[object]?.map fun drawable => (drawable.name, object))
    ++ section_ "ExtGState" (wordFaces.filterMap (·.state?))
  if entries.all fun (key, _) => !isMentioned page.resources s!"/{key}" then dictionary ⟨entries⟩ page.resources
  else
    let read (raw : ByteArray) : Dict := (Syntax.object raw 0).toOption.elim {} (·.1.toDict)
    let known := read (dictionary {} page.resources)
    Serialize.object (.dict (entries.foldl (init := known) fun all (key, own) =>
      let others := match known.get key with
        | .ref number _ => (plan.objects.find? (·.number == number)).elim {} (read ·.content)
        | others => others.toDict
      all.insert key (.dict (own.toDict.merge others)))) .empty

/-- A stream that is compressed only if `\pdfcompresslevel` was more than 0 for it. -/
def stream (compress : Bool) (entries data : ByteArray) : Builder.Body :=
  if compress then Builder.deflated entries data else .stream entries data

def form (plan : Plan) (form : Tex.PdfTex.Form) : BuildM Unit := do
  let { object, page, .. } := form
  let entries : Dict := ⟨#[("Type", .name "XObject"), ("Subtype", .name "Form"), ("FormType", 1),
    ("BBox", .array #[0, 0, length page.width, length page.height])]⟩
  let entries := Serialize.text " /Resources " (Serialize.items entries .empty) ++ resources plan page
  put object (stream page.compress (entries.push 32 ++ page.attributes) (Content.ofPage plan.faces plan.wordFaces plan.drawables page))

/-- The transparency group that each page has to be. -/
def pageGroups (plan : Plan) (document : Tex.Document) : Array (Option Object) :=
  let drawn (page : Tex.Page) : Array Nat := (uses plan.shared page).drawables
  let { images, forms, .. } := document.extras
  let inForm : Std.HashMap Nat (Array Nat) := .ofList (forms.map fun form => (form.object, drawn form.page)).toList
  PageGroups.ofPages images forms (plan.drawables[·]?.elim .none (·.group)) (inForm[·]?) (document.pages.map drawn)

def page (plan : Plan) (places : Places) (page : Tex.Page) (number parent : Nat) (group : Option Object) : BuildM Unit := do
  let content ← add (stream page.compress .empty (Content.ofPage plan.faces plan.wordFaces plan.drawables page))
  let resources ← add (.plain (resources plan page))
  page.annotations.forM (annotation places page)
  let entries : Dict := ⟨#[("Type", .name "Page"), ("Parent", .ref parent 0), ("Contents", .ref content 0),
    ("Resources", .ref resources 0)]⟩
  let entries := if isMentioned page.attributes "/MediaBox" then entries
    else entries.insert "MediaBox" (.array #[0, 0, length page.width, length page.height])
  let entries := if page.annotations.isEmpty then entries
    else entries.insert "Annots" (.array (page.annotations.map fun annotation => .ref annotation.object 0))
  let entries := group.elim entries fun group => entries.merge ⟨unlessMentioned page.attributes "Group" group⟩
  put number (.plain (dictionary entries page.attributes))

/-- How many children each node of the file's trees has. -/
def branching : Nat := 16

/-- Builds the page tree over `leaves`. Returns its root and the parent of each page. -/
partial def pageTree (leaves : Array Nat) (attributes : ByteArray) : BuildM (Nat × Std.HashMap Nat Nat) := do
  let rec climb (level : Array (Nat × Nat)) (parents : Std.HashMap Nat Nat) (nodes : Array (Nat × Array (Nat × Nat))) :
      BuildM (Nat × Std.HashMap Nat Nat × Array (Nat × Array (Nat × Nat))) := do
    let mut above := #[]
    let mut parents := parents
    let mut nodes := nodes
    for group in [0:max 1 ((level.size + branching - 1) / branching)] do
      let kids := level.extract (group * branching) ((group + 1) * branching)
      let node ← reserve
      parents := kids.foldl (init := parents) fun parents (kid, _) => parents.insert kid node
      nodes := nodes.push (node, kids)
      above := above.push (node, kids.foldl (· + ·.2) 0)
    if above.size == 1 then return (above[0]!.1, parents, nodes) else climb above parents nodes
  let (root, parents, nodes) ← climb (leaves.map (·, 1)) {} #[]
  for (node, kids) in nodes do
    let entries : Dict := ⟨#[("Type", .name "Pages"), ("Count", (kids.foldl (· + ·.2) 0 : Nat)),
      ("Kids", .array (kids.map fun (kid, _) => .ref kid 0))]⟩
    let entries := parents[node]?.elim entries fun parent => entries.insert "Parent" (.ref parent 0)
    put node (.plain (dictionary entries (if node == root then attributes else .empty)))
  return (root, parents)

/-- Builds a name tree over entries sorted by name. -/
partial def nameTree (entries : Array (ByteArray × Object)) : BuildM Nat := do
  let limits (first last : ByteArray) : String × Object := ("Limits", .array #[.string first, .string last])
  let mut level := #[]
  for group in [0:(entries.size + branching - 1) / branching] do
    let names := entries.extract (group * branching) ((group + 1) * branching)
    let first := names[0]!.1
    let last := names.back!.1
    let node ← reserve
    putObject node (.dict ⟨#[limits first last, ("Names", .array (names.flatMap fun (name, value) => #[.string name, value]))]⟩)
    level := level.push (node, first, last)
  let rec climb (level : Array (Nat × ByteArray × ByteArray)) : BuildM Nat := do
    if level.size ≤ branching then
      let root ← reserve
      putObject root (.dict ⟨#[("Kids", .array (level.map fun (kid, _) => .ref kid 0))]⟩)
      return root
    let mut above := #[]
    for group in [0:(level.size + branching - 1) / branching] do
      let kids := level.extract (group * branching) ((group + 1) * branching)
      let first := kids[0]!.2.1
      let last := kids.back!.2.2
      let node ← reserve
      putObject node (.dict ⟨#[limits first last, ("Kids", .array (kids.map fun (kid, _) => .ref kid 0))]⟩)
      above := above.push (node, first, last)
    climb above
  climb level

/-- An outline item with the items under it. -/
inductive Branch where
  | item (item : Tex.PdfTex.Outline) (children : Array Branch)

/-- Takes `count` items off a list, each followed by as many children as it says it has. -/
def branches : (budget count : Nat) → List Tex.PdfTex.Outline → Array Branch → Array Branch × List Tex.PdfTex.Outline
  | budget + 1, count + 1, first :: rest, found =>
    let (children, rest) := branches budget first.count.natAbs rest #[]
    branches budget count rest (found.push (.item first children))
  | _, _, rest, found => (found, rest)

/-- What links an outline item to the first and last of those under it. -/
def ends (kids : Array Nat) (count : Int) : Array (String × Object) :=
  match kids[0]?, kids.back? with
  | some first, some last => #[("First", .ref first 0), ("Last", .ref last 0), ("Count", count)]
  | _, _ => #[]

/-- Writes the items under `parent`. Returns their objects, and how many items show when it is open. -/
partial def putBranches (places : Places) (parent : Nat) (items : Array Branch) : BuildM (Array Nat × Nat) := do
  let numbers ← items.mapM fun _ => reserve
  let link (key : String) (index : Nat) : Array (String × Object) :=
    numbers[index]?.elim #[] fun number => #[(key, .ref number 0)]
  let mut shown := items.size
  for h : index in [0:items.size] do
    let .item item children := items[index]
    let (kids, below) ← putBranches places numbers[index]! children
    let isOpen := item.count > 0
    if isOpen then shown := shown + below
    let entries := #[("Title", Object.string (rawString item.title)), ("Parent", .ref parent 0)]
      ++ (if index == 0 then #[] else link "Prev" (index - 1)) ++ link "Next" (index + 1)
      ++ ends kids (if isOpen then below else -below)
    let action := action places item.action
    let action := if action.isEmpty then action else (Serialize.text "/A " .empty ++ action).push 32
    put numbers[index]! (.plain (dictionary ⟨entries⟩ (action ++ item.attributes)))
  return (numbers, shown)

/-- Writes the outline, if there is one, and returns its root. -/
def outline (places : Places) (items : Array Tex.PdfTex.Outline) : BuildM (Option Nat) := do
  if items.isEmpty then return none
  let root ← reserve
  let (kids, shown) ← putBranches places root (branches (items.size + 1) items.size items.toList #[]).1
  putObject root (.dict ⟨#[("Type", Object.name "Outlines")] ++ ends kids shown⟩)
  return some root

/-- All that a document draws, on its pages and in its forms. -/
def drawings (document : Tex.Document) : Array Tex.Page := document.pages ++ document.extras.forms.map (·.page)

/-- Whether each font of a document has to be in the PDF. -/
def areUsed (document : Tex.Document) : Array Bool :=
  let isUsed := document.fonts.map (!·.extras.characters.isEmpty)
  (drawings document).foldl (init := isUsed) fun isUsed page =>
    page.marks.foldl (init := isUsed) fun isUsed mark =>
      if let .glyph font .. := mark then isUsed.setIfInBounds font true else isUsed

/-- For each font of a document, the one whose number is in the PDF's name for both. -/
def sharedFonts (document : Tex.Document) : Array Nat :=
  let used := document.fonts.zip (areUsed document)
  document.fonts.map fun { name, .. } =>
    let settled? := document.extras.fontNumbers.findSome? fun (other, number) => if other == name then some number else none
    (settled? <|> used.findIdx? fun (other, isUsed) => isUsed && other.name == name).getD 0

/-- The names of the fonts that a document needs. -/
def neededFonts (document : Tex.Document) : Array String :=
  let hidden := if (drawings document).any HiddenSpaces.isAsking then #[document.extras.spaceFont] else #[]
  (document.fonts.zip (areUsed document)).foldl (init := hidden) fun names (font, isUsed) =>
    if isUsed && !names.contains font.name then names.push font.name else names

/-- The codes that each font has to have glyphs for, counting fonts that share outlines as the first of them. -/
def usedCodes (document : Tex.Document) (shared : Array Nat) : Array (Array Nat) :=
  let flags := Array.replicate shared.size (ByteArray.mk (.replicate 256 0))
  let use (flags : Array ByteArray) (font : Nat) (code : UInt8) : Array ByteArray :=
    flags.modify (shared.getD font 0) (·.set! code.toNat 1)
  let flags := (drawings document).foldl (init := flags) fun flags page =>
    page.marks.foldl (init := flags) fun flags mark =>
      match mark with
      | .glyph font code .. => use flags font code
      | _ => flags
  let flags := document.fonts.zipIdx.foldl (init := flags) fun flags (font, index) =>
    font.extras.characters.foldl (init := flags) (use · index)
  flags.map fun flags => (Array.range 256).filter fun code => flags.get! code != 0

/-- What there is of the files of images. -/
structure ImageFiles where
  /-- PDFs by their paths. Pages of one PDF share what is remembered of it. -/
  importers : Std.HashMap String Embed.Importer := {}
  /-- The pictures of this document that had to be made. -/
  made : Embed.MadePictures := {}

/-- Embeds an image under the number that macros know it by. `known` has pictures from before. -/
def image (image : Tex.PdfTex.Image) (files : ImageFiles) (known : Embed.MadePictures) :
    BuildM (Option Content.Drawable × ImageFiles) := do
  let { object, file, data, page, box, attributes, colorSpace, .. } := image
  let name := s!"Im{object}"
  if Syntax.startsWith data 0 "%PDF" || (find? (data.extract 0 1024) "%PDF" 0).isSome then
    let importer? := files.importers[file]?.or ((File.ofBytes data).toOption.map fun file => { file })
    let some importer := importer? | return (none, files)
    let some leaf := Embed.findPage? importer.file page | return (none, files)
    let (group?, importer) ← (Embed.page importer.file leaf.dict box object attributes).run importer
    let (width, height) := Embed.pageSize importer.file leaf.dict box
    let size? := some (Measure.ofPoints width, Measure.ofPoints height)
    return (some { name, size?, group := group?.elim .none .page }, { files with importers := files.importers.insert file importer })
  if let .ok png := Png.ofBytes data then
    let drawable : Content.Drawable := { name, group := if png.hasOpacity then .picture else .none }
    if png.isPlain then
      modify (Embed.png png default object attributes colorSpace)
      return (some drawable, files)
    let key := hash data
    let picture := (known.find? key data).getD (.ofPng png)
    modify (Embed.png png picture object attributes colorSpace)
    return (some drawable, { files with made := files.made.insert key (data, picture) })
  match Jpeg.readHeader data with
  | .ok header =>
    modify (Embed.jpeg data header object attributes colorSpace)
    return (some { name }, files)
  | .error _ => return (none, files)

/-- What the author should know about some drawings. -/
structure Remark extends Embed.Remark where
  /-- The paths of the others that this is about, too. -/
  others : Array String := #[]
  /-- The file of the project and the line in it that show the first one, if that is known. -/
  place? : Option (String × Nat)

/-- Adds a remark on a drawing to those on others. -/
private def withRemark (remarks : Array Remark) (next : Remark) : Array Remark :=
  match remarks.findIdx? fun remark => remark.text == next.text && remark.advice == next.advice with
  | none => remarks.push next
  | some index => remarks.modify index fun remark =>
    if remark.drawing == next.drawing || remark.others.contains next.drawing then remark
    else { remark with others := remark.others.push next.drawing }

/-- Where the first of some images on the pages was asked for: a file of the project, and a line in it. -/
private def placeOf? (document : Tex.Document) (isMeant : Nat → Bool) : Option (String × Nat) :=
  (drawings document).findSome? fun { marks, .. } => Id.run do
    let mut place? := none
    for mark in marks do
      match mark with
      | .source file line _ => place? := if line == 0 then none else document.sources[file]?.map (·, line)
      | .image object .. => if place?.isSome && isMeant object then return place?
      | _ => pure ()
    return none

/-- Writes every object of a document, whose fonts `sources` has by name, except for those that it takes from a `whole` PDF. Returns the
entries of the file's trailer, the fonts of words, what others can take from this one, the pictures that had to be made if they are not
`known`, and what the PDFs in it say to the author. -/
def document (document : Tex.Document) (sources : Std.HashMap String FontSource) (whole : Whole) (known : Embed.MadePictures) :
    Embed.ImportM (ByteArray × Array (Option Content.WordFace) × Whole × Embed.MadePictures × Array Remark) := do
  let { fonts, pages, extras, .. } := document
  for _ in [0:extras.objectCount] do discard reserve
  let used := fonts.zip (areUsed document)
  let shared := sharedFonts document
  let codes := usedCodes document shared
  /- The object of each font, and whether it is still to be written. -/
  let objects ← (fonts.zip codes).mapM fun (font, codes) => do
    if codes.isEmpty then return (0, false)
    if let some (_, object) := extras.fontObjects.find? (·.1 == font.name) then return (object, true)
    if let some object ← whole.takeFont? (Whole.keyOf font sources[font.name]?) codes then return (object, false)
    return (← reserve, true)
  let mut drawables : Std.HashMap Nat Content.Drawable := {}
  let mut files : ImageFiles := {}
  for picture in extras.images do
    let mut drawable? ← whole.takePicture? picture
    if drawable?.isNone then (drawable?, files) ← image picture files known
    if let some drawable := drawable? then drawables := drawables.insert picture.object drawable
  for form in extras.forms do
    drawables := drawables.insert form.object { name := s!"Fm{form.object}", depth := form.depth }
  let faces : Array Content.Face := fonts.mapIdx fun index font => {
    name := s!"F{shared[index]!}", expansion := font.expansion
    size := .ofRatio (font.size * 25) 1644544 4
    widths := ⟨(sources[font.name]?.elim #[] FontSource.widths).map Decimal.toFloat⟩ }
  let wordFaces ← addWordFonts document.wordFonts (drawings document) fonts.size whole
  let plan : Plan := { faces, wordFaces, shared, fonts := objects.map (·.1), drawables, objects := extras.objects }
  extras.forms.forM fun picture => form plan picture
  let numbers ← pages.mapM fun page => if page.object == 0 then reserve else pure page.object
  let (root, parents) ← pageTree numbers extras.pagesAttributes
  let mut named : Array (ByteArray × Object) := #[]
  let mut numbered : Std.HashMap Nat Nat := {}
  for h : index in [0:pages.size] do
    for mark in pages[index].destinations do
      let place := destination pages[index] numbers[index]! mark
      match mark.element?, mark.target with
      | some (object, _), _ => putObject object place
      | none, .name name => named := named.push (rawString name, place)
      | none, .number number =>
        let object ← reserve
        putObject object place
        numbered := numbered.insertIfNew number object
      | none, .page .. => pure ()
  let places : Places := { pages := numbers, numbered }
  let groups := pageGroups plan document
  for h : index in [0:pages.size] do
    page plan places pages[index] numbers[index]! (parents.getD numbers[index]! root) groups[index]!
  let explained? := if extras.generateToUnicode then some (.ofList extras.glyphToUnicode.toList) else none
  let own := (fonts.zip (codes.zip objects)).filterMap fun (font, codes, _, isMissing) =>
    match sources[font.name]? with
    | some (.found source) => if isMissing then some (source, codes) else none
    | _ => none
  /- Each file once, in the order of the images. -/
  let (importers, _) := extras.images.foldl (init := (#[], files.importers)) fun (importers, files) { file, .. } =>
    files[file]?.elim (importers, files) fun importer => (importers.push (file, importer), files.erase file)
  let outlines ← IncludedFonts.put own (importers.map (·.2))
  for h : index in [0:objects.size] do
    let (object, isMissing) := objects[index]
    if isMissing then
      let { name, extras, .. } := fonts[index]!
      let ofOthers := used.findSome? fun (font, isUsed) =>
        if isUsed && font.name == name && !font.extras.attributes.isEmpty then some font.extras.attributes else none
      let attributes := if extras.attributes.isEmpty then ofOthers.getD .empty else extras.attributes
      let explained? := if extras.hasToUnicode && !isMentioned attributes "/ToUnicode" then explained? else none
      let entries ← match sources.getD name default with
        | .found font => embedFont font (outlines.getD (outlinesKey font) default) codes[index]! explained?
        | .bitmaps font => embedBitmaps font faces[index]!.name codes[index]!
        | .missing metrics _ => describeFont name metrics codes[index]!
      put object (.plain (dictionary entries attributes))
  for object in extras.objects do
    put object.number <| match object.stream with
      | none => .plain object.content
      | some entries => stream object.compress entries object.content
  let mut entries : Dict := ⟨#[("Type", .name "Catalog"), ("Pages", .ref root 0)]⟩
  if let some outline ← outline places extras.outlines then entries := entries.insert "Outlines" (.ref outline 0)
  let mut names : Dict := {}
  if !named.isEmpty then
    let tree ← nameTree (named.qsort fun a b => Syntax.latin1 a.1 < Syntax.latin1 b.1)
    names := names.insert "Dests" (.ref tree 0)
  if !names.isEmpty || !extras.names.isEmpty then
    let number ← add (.plain (dictionary names extras.names))
    entries := entries.insert "Names" (.ref number 0)
  let opening := extras.openAction.elim ByteArray.empty fun opening =>
    Serialize.text "/OpenAction " .empty ++ (action places opening).push 32
  let catalog ← add (.plain (dictionary entries (opening ++ extras.catalog)))
  let detail (key : String) (value : Object) := unlessMentioned extras.info key value
  let dates := extras.date.elim #[] fun date =>
    detail "CreationDate" (.string date.toUTF8) ++ detail "ModDate" (.string date.toUTF8)
  let details := detail "Producer" (.string "Typeproof".toUTF8) ++ detail "Creator" (.string "TeX".toUTF8) ++ dates
    ++ detail "Trapped" (.name "False")
  let info ← add (.plain (dictionary ⟨details⟩ extras.info))
  let id := if extras.id.isEmpty then #[]
    else unlessMentioned extras.trailer "ID" (.array #[.string extras.id, .string extras.id])
  whole.copy
  let trailer := (Serialize.items ⟨#[("Root", .ref catalog 0), ("Info", .ref info 0)] ++ id⟩ .empty).push 32 ++ extras.trailer
  let remarks := importers.foldl (init := #[]) fun remarks (name, importer) =>
    let place? := Thunk.mk fun _ =>
      placeOf? document fun object => extras.images.any fun image => image.object == object && image.file == name
    (Embed.remarks importer.file).foldl (init := remarks) fun remarks remark =>
      withRemark remarks { remark with place? := place?.get }
  return (trailer, wordFaces, {
    fonts := (fonts.zip (codes.zip objects)).foldl (init := {}) fun known (font, codes, object, _) =>
      if codes.isEmpty then known else known.insert (Whole.keyOf font sources[font.name]?) (object, codes)
    wordFonts := (document.wordFonts.zip wordFaces).foldl (init := {}) fun known (font, face?) =>
      face?.elim known (known.insert (Whole.keyOfWords font))
    pictures := extras.images.foldl (init := {}) fun known picture =>
      if picture.colorSpace.isSome then known
      else drawables[picture.object]?.elim known fun drawable => known.insert (Whole.nameOf picture) (picture.object, drawable) },
    files.made, remarks)

/-- Takes the glyphs out of words whose fonts are not in the PDF. -/
def withoutMissing (faces : Array (Option Content.WordFace)) (document : Tex.Document) : Tex.Document :=
  if faces.all (·.isSome) then document
  else
    let change (page : Tex.Page) : Tex.Page := { page with marks := page.marks.map fun mark => match mark with
      | .word font x y word => .word font x y (if (faces.getD font none).isSome then word else { word with glyphs := #[] })
      | _ => mark }
    let { pages, extras, .. } := document
    { document with
      pages := pages.map change
      extras := { extras with forms := extras.forms.map fun form => { form with page := change form.page } } }

end Write

structure Written where
  pdf : ByteArray
  /-- The document with just the glyphs that the PDF shows. It has some for virtual fonts and for hidden spaces that TeX did not
  put there, and none for words in fonts that a PDF cannot have. -/
  document : Tex.Document
  /-- What is missing. -/
  complaints : Array String
  /-- What the author should know about the pictures. -/
  remarks : Array Write.Remark
  /-- What pages of their own can take from it. -/
  whole : Whole
  /-- The pictures that had to be made, for the next PDF with the same files. -/
  made : Embed.MadePictures

/-- Writes a document as a PDF. Its hidden spaces have to be there already. `sources` has the fonts that text is set in by name, except
for those of words. If there is a `whole` PDF, this one takes from there what it can. `known` has pictures that an earlier PDF had to
make. -/
def write (document : Tex.Document) (sources : Std.HashMap String FontSource := {}) (whole : Whole := {}) (known : Embed.MadePictures := {}) :
    Written :=
  let { majorVersion, minorVersion, objectCompressLevel, .. } := document.extras
  let file := if whole.isNaming || !document.extras.images.isEmpty then whole.file.get else { objects := {}, trailer := {} }
  let (((trailer, wordFaces, stock, made, remarks), _), builder) := (Write.document document sources whole known).run { file } |>.run {}
  let pdf := builder.finish majorVersion minorVersion (objectCompressLevel != 0) trailer
  { pdf, document := Write.withoutMissing wordFaces document, complaints := builder.complaints, remarks, made
    whole := { stock with file := .mk fun _ => (File.ofBytes pdf).toOption.getD { objects := {}, trailer := {} } } }

/-- A document that has everything it takes to write it. -/
structure Prepared where
  /-- It has no virtual fonts any more. -/
  document : Tex.Document
  /-- The fonts that text is set in, by name. -/
  sources : Std.HashMap String FontSource := {}
  /-- What is wrong with its font maps. -/
  mapComplaints : Array String

namespace Prepared

/-- Finds the outlines of the fonts of a document, apart from those that are `known` already. -/
def find (files : Tex.FileAccess) (document : Tex.Document) (known : Std.HashMap String FontSource := {}) : IO Prepared := do
  let document ← Font.expandVirtualFonts files document
  let names := (Write.neededFonts document).filter (!known.contains ·)
  if names.isEmpty && !known.isEmpty then return { document, sources := known, mapComplaints := #[] }
  let (map, mapComplaints) ← Font.FontMap.load files document.extras.fontMap names
  let program? ← Font.remember (Font.FontMap.readFile files Font.Program.parse)
  let mut sources := known
  for name in names do
    match ← (map.openFont files name program?).run with
    | .ok font => sources := sources.insert name (.found font)
    | .error reason =>
      let metrics := (← files.read s!"{name}.tfm").bind fun tfm => (Font.Metrics.parse tfm).toOption
      sources := sources.insert name (.missing (metrics.getD default) reason)
  return { document, sources, mapComplaints }

/-- Has pictures made for fonts without outlines. Since these are for a single size, a font becomes one of its own in every size
but the first. -/
def addBitmaps (prepared : Prepared)
    (make? : (name : String) → Font.Metrics → (size : Tex.Scaled) → IO (Option (Except String Font.BitmapFont))) : IO Prepared := do
  let { document, sources, .. } := prepared
  let used := document.fonts.zip (Write.areUsed document)
  let mut made : Std.HashMap String FontSource := {}
  let mut fonts := #[]
  for (font, isUsed) in used, first in Write.sharedFonts document do
    let { name, size, .. } := font
    let some (.missing metrics reason) := if isUsed then sources[name]? else none
      | fonts := fonts.push font; continue
    let ownName := if document.fonts[first]!.size == size then name else s!"{name} at {size}"
    if !made.contains ownName then
      made := made.insert ownName (match ← make? name metrics size with
        | none => .missing metrics reason
        | some (.ok font) => .bitmaps font
        | some (.error reason) => .missing metrics reason)
    fonts := fonts.push { font with name := ownName }
  return { prepared with
    document := { document with fonts }
    sources := made.fold (init := sources) fun sources name source => sources.insert name source }

/-- What is missing. -/
def complaints (prepared : Prepared) : Array String :=
  let reasons := (Write.neededFonts prepared.document).filterMap fun name =>
    match prepared.sources.getD name default with
    | .found _ => none
    | .bitmaps font => font.complaint?
    | .missing _ reason => some reason
  prepared.mapComplaints ++ reasons

def write (prepared : Prepared) (whole : Whole := {}) (known : Embed.MadePictures := {}) : Written :=
  let { document, sources, .. } := prepared
  let written := Pdf.write (HiddenSpaces.fill document sources) sources whole known
  { written with complaints := prepared.complaints ++ written.complaints }

end Prepared

/-- Finds the outlines of the fonts of a document and writes it as a PDF. -/
def writeDocument (files : Tex.FileAccess) (document : Tex.Document) : IO Written :=
  return (← Prepared.find files document).write

end Pdf
