import Font.Type1.Viewer
import Pdf.PageTree
import Pdf.Procedural

/-! Opening a PDF and drawing its pages. -/

namespace Pdf

/-- What has been read of other files. A document that is typeset again still has most of its fonts and images, and to read them takes
longer than all else on a page. Each goes by the hash of everything that defines it. -/
structure Known where
  fonts : Std.HashMap UInt64 Face := {}
  images : Std.HashMap UInt64 Image := {}
  figures : Std.HashMap UInt64 Figure := {}

/-- What a page of a document takes from the rest of that if it comes in a file of its own. -/
structure Rest where
  /-- The index that the page has in the document. -/
  index : Nat := 0
  /-- Where names lead that the file does not have. -/
  named? : String → Option LinkTarget := fun _ => none
  /-- Data that the file leaves out, by its `hash`. -/
  stream? : UInt64 → Option ByteArray := fun _ => none

/-- An open PDF, ready to draw. Fonts are read when first used and kept for later pages. -/
structure Reader where
  file : File
  layers : Layers
  /-- What each object is when read as a font. -/
  faces : Std.HashMap Nat (Thunk Face)
  /-- Images and pictures that need not be read again. -/
  images : Std.HashMap UInt64 Image
  figures : Std.HashMap UInt64 Figure
  /-- Images with more pixels stay packed. -/
  mostUnpacked? : Option Nat
  pages : Array Leaf
  rest : Rest
  /-- The index in the document of the page that each object is. -/
  indexes : Std.HashMap Nat Nat
  /-- Destinations by name. -/
  destinations : Thunk (Std.HashMap String Object)

namespace Reader

/-- The hash of a font with everything that its dictionary refers to. -/
private def nameOf (file : File) (font : Object) : UInt64 := hash (file.follow 8 font)

/-- Whether the glyphs of a font are drawn like pages. Such a font needs the whole file, so nothing should keep it for longer. -/
private def isProcedural (file : File) (font : Object) : Bool :=
  (file.get (file.resolve font).toDict "Subtype").toName? == some "Type3"

def readFace (file : File) (id : Nat) (font : Object) : Face :=
  let face := Face.read Font.Type1.readOutlines file id (file.resolve font).toDict
  if isProcedural file font then face.withOutlines file else face

/-- Opens a PDF, or a page that comes without the `rest`. Those of its fonts, images and pictures that are `known` need not be read again.
Images with more pixels than `mostUnpacked?` stay packed. -/
def ofBytes (data : ByteArray) (known : Known := {}) (rest : Rest := {}) (mostUnpacked? : Option Nat := none) : Except String Reader := do
  let file ← File.ofBytes data rest.stream?
  let pages := file.pages
  if pages.isEmpty then throw "a PDF without pages"
  return {
    file, pages, rest, mostUnpacked?, layers := .ofFile file, images := known.images, figures := known.figures
    faces := file.objects.map fun number object => .mk fun _ =>
      let font := object.get
      let known? := if known.fonts.isEmpty || isProcedural file font then none else known.fonts[nameOf file font]?
      known?.elim (readFace file number font) ({ · with id := number })
    indexes := pages.size.fold (init := {}) fun index _ indexes => indexes.insertIfNew pages[index].object (rest.index + index)
    destinations := .mk fun _ => file.destinations }

def face (reader : Reader) (font : Object) : Face :=
  let direct (_ : Unit) := readFace reader.file 0 font
  match font with
  | .ref number _ => match reader.faces[number]? with
    | some face => face.get
    | none => direct ()
  | _ => direct ()

/-- Collects the objects that are fonts in some resources, or in those of the forms there. The set has the numbers of all that it has
looked at. -/
private def collectFonts (file : File) : (depth : Nat) → Dict → Std.HashSet Nat × Array Object → Std.HashSet Nat × Array Object
  | 0, _, found => found
  | depth + 1, resources, found =>
    let found := (file.getDict resources "Font").entries.foldl (init := found) fun (seen, fonts) (_, font) => match font with
      | .ref number _ => if seen.contains number then (seen, fonts) else (seen.insert number, fonts.push font)
      | _ => (seen, fonts)
    (file.getDict resources "XObject").entries.foldl (init := found) fun (seen, fonts) (_, form) => match form with
      | .ref number _ =>
        let dict := (file.resolve form).toDict
        if seen.contains number || (file.get dict "Subtype").toName? != some "Form" then (seen, fonts)
        else collectFonts file depth (file.getDict dict "Resources") (seen.insert number, fonts)
      | _ => (seen, fonts)

/-- The fonts of some pages, apart from those whose glyphs are drawn like pages, by what they are `known` by. -/
def fontsOf (reader : Reader) (pages : List Nat) : Std.HashMap UInt64 Face :=
  let { file, .. } := reader
  let (_, fonts) := pages.foldl (init := (({} : Std.HashSet Nat), #[])) fun found page =>
    collectFonts file 4 (file.getDict (reader.pages.getD page default).dict "Resources") found
  fonts.foldl (init := {}) fun known font =>
    if isProcedural file font then known else known.insert (nameOf file font) (reader.face font)

/-- Where a page's own space lies on its drawing. -/
structure Frame where
  width : Float
  height : Float
  place : Matrix

def frame (reader : Reader) (index : Nat) : Frame :=
  let { file, pages, .. } := reader
  let { dict, .. } := pages.getD index default
  let media := ((file.box? dict "MediaBox").filter fun box => box.width > 0 && box.height > 0).getD
    { left := 0, low := 0, right := 612, high := 792 }
  let box := (((file.box? dict "CropBox").map media.intersect).filter fun box => box.width > 0 && box.height > 0).getD media
  let unit := (file.get dict "UserUnit").toFloat?.getD 1
  let turns := file.quarterTurns dict
  let place : Matrix :=
    if turns == 1 then { a := 0, b := 1, c := 1, d := 0, e := -box.low, f := -box.left }
    else if turns == 2 then { a := -1, d := 1, e := box.right, f := -box.low }
    else if turns == 3 then { a := 0, b := -1, c := -1, d := 0, e := box.high, f := box.right }
    else { a := 1, d := -1, e := -box.left, f := box.high }
  let (width, height) := if turns % 2 == 1 then (box.height, box.width) else (box.width, box.height)
  { width := width * unit, height := height * unit, place := place * Matrix.scale unit unit }

/-- Follows a destination, given in full or by name, to a page and a height on it. -/
def destination? (reader : Reader) : (budget : Nat) → Object → Option LinkTarget
  | 0, _ => none
  | budget + 1, object =>
    let { file, rest := { index := first, named?, .. }, pages, .. } := reader
    let named (name : String) : Option LinkTarget := match reader.destinations.get[name]? with
      | some destination => reader.destination? budget destination
      | none => named? name
    match file.resolve object with
    | .string name => named (Syntax.latin1 name)
    | .name name => named name
    | .dict dict => reader.destination? budget (dict.get "D")
    | .array items => do
      let index ← match items.getD 0 .null with
        | .ref number _ => reader.indexes[number]?
        | page => page.toNat?
      let height := match file.resolve (items.getD 1 .null) with
        | .name "XYZ" => some 3
        | .name "FitH" | .name "FitBH" => some 2
        | .name "FitR" => some 5
        | _ => none
      let left := match file.resolve (items.getD 1 .null) with
        | .name "XYZ" | .name "FitR" => (file.resolve (items.getD 2 .null)).toFloat?.getD 0
        | _ => 0
      let top := do
        let top ← (file.resolve (items.getD (← height) .null)).toFloat?
        -- A page that is in another file most likely has the size of the one here.
        let own := if first ≤ index && index < first + pages.size then index - first else 0
        some ((reader.frame own).place.applyY left top)
      return .page index top
    | _ => none

/-- Where a name leads. -/
def named? (reader : Reader) (name : String) : Option LinkTarget := reader.destination? 9 (.name name)

/-- Where an annotation or an outline item leads. -/
def target? (reader : Reader) (dict : Dict) : Option LinkTarget :=
  let { file, .. } := reader
  let action := file.getDict dict "A"
  match file.get action "S" with
  | .name "URI" => (file.get action "URI").toBytes?.map fun uri => .uri ((String.fromUTF8? uri).getD (Syntax.latin1 uri))
  | .name "GoTo" => reader.destination? 8 (action.get "D")
  | _ => reader.destination? 8 (dict.get "Dest")

/-- Draws the appearance stream of an annotation, fitted to its rectangle. -/
def drawAppearance (reader : Reader) (run : Run) (context : Context) (annotation : Dict) (rectangle : Rectangle)
    (canvas : Canvas) : Canvas :=
  let { file, .. } := reader
  let appearance := match file.get (file.getDict annotation "AP") "N" with
    | .dict states => file.get states (((file.get annotation "AS").toName?).getD "Off")
    | appearance => appearance
  match appearance with
  | .stream dict _ =>
    let matrix := (Matrix.ofFloats? (file.getFloats dict "Matrix")).getD {}
    match (Rectangle.ofFloats? (file.getFloats dict "BBox")).map (·.transform matrix) with
    | some box =>
      if box.width ≤ 0 || box.height ≤ 0 then canvas
      else
        let fit := Matrix.translate (-box.left) (-box.low)
          * Matrix.scale (rectangle.width / box.width) (rectangle.height / box.height)
          * Matrix.translate rectangle.left rectangle.low
        canvas.nest (fit * canvas.graphics.matrix) fun canvas => canvas.runForm run context appearance
    | none => canvas
  | _ => canvas

/-- Draws the frame around a link, or the line under it, inside its rectangle. PDF gives links that say nothing of a
frame one, but other readers do not. -/
def drawBorder (reader : Reader) (annotation : Dict) (rectangle : Rectangle) (canvas : Canvas) : Canvas :=
  let { file, .. } := reader
  let border := file.getItems annotation "Border"
  let style := file.getDict annotation "BS"
  let kind := (file.get style "S").toName?.getD "S"
  let lengths (items : Array Object) : Array Float := items.map (·.toFloat?.getD 0)
  let (width, dash) :=
    if style.isEmpty then ((border.getD 2 .null).toFloat?.getD 0, lengths (border.getD 3 .null).toItems)
    else ((file.get style "W").toFloat?.getD 1,
      if kind != "D" then #[] else if style.contains "D" then lengths (file.getItems style "D") else #[3])
  if width ≤ 0 then canvas
  else
    let components := file.getFloats annotation "C"
    let color := match ColorSpace.ofCount? components.size with
      | some space => space.toColor components
      | none => {}
    let left := rectangle.left + width / 2
    let low := rectangle.low + width / 2
    let right := rectangle.right - width / 2
    let path : Path := if kind == "U" then #[.move rectangle.left low, .line rectangle.right low]
      else ({ left, low, right, high := rectangle.high - width / 2 } : Rectangle).path
    let matrix := canvas.graphics.matrix
    canvas.emit (.stroke (path.transform matrix) { width, dash, nib := { matrix with e := 0, f := 0 } } (.solid color))

/-- Draws an annotation, and keeps its place if it is a link. -/
def addAnnotation (reader : Reader) (run : Run) (context : Context) (annotation : Dict)
    (canvas : Canvas) (links : Array Link) : Canvas × Array Link :=
  let { file, .. } := reader
  let flags := (file.get annotation "F").toNat?.getD 0
  let isHidden := flags &&& 2 != 0 || flags &&& 32 != 0 || !reader.layers.shows (annotation.get "OC")
  match Rectangle.ofFloats? (file.getFloats annotation "Rect") with
  | none => (canvas, links)
  | some rectangle =>
    let isLink := (file.get annotation "Subtype").toName? == some "Link"
    let canvas :=
      if isHidden then canvas
      else if annotation.contains "AP" then reader.drawAppearance run context annotation rectangle canvas
      else if isLink then reader.drawBorder annotation rectangle canvas
      else canvas
    let links := match (if isLink then reader.target? annotation else none) with
      | some target =>
        let place := rectangle.transform canvas.graphics.matrix
        links.push { x := place.left, y := place.low, width := place.width, height := place.height, target }
      | none => links
    (canvas, links)

/-- How deeply forms, patterns, and glyphs may use one another. -/
def deepestNesting : Nat := 16

/-- Draws a page, counted from zero. -/
def draw (reader : Reader) (index : Nat) : Drawing :=
  let { file, pages, .. } := reader
  let { dict, .. } := pages.getD index default
  let { width, height, place } := reader.frame index
  let content := match file.get dict "Contents" with
    | .array parts => parts.foldl (init := ByteArray.empty) fun content part => (content ++ file.streamData part).push 10
    | content => file.streamData content
  let context : Context := {
    file, layers := reader.layers, face := reader.face, images := reader.images, figures := reader.figures
    mostUnpacked? := reader.mostUnpacked?, base := place
    resources := file.getDict dict "Resources", bounds := { left := 0, low := 0, right := width, high := height } }
  let run := Canvas.runStream deepestNesting
  let canvas := run context content { graphics := { matrix := place } }
  let canvas := { canvas with graphics := { matrix := place } }
  let (canvas, links) := (file.getItems dict "Annots").foldl (init := (canvas, #[])) fun (canvas, links) annotation =>
    reader.addAnnotation run context annotation.toDict canvas links
  let { commands, glyphs, images, text, pictures, figures, isWhole, .. } := canvas
  { width, height, links, commands, glyphs, images, text, pictures, figures, isWhole }

/-- Reads an outline item and those after it at its level. -/
def outlineItems (reader : Reader) : (depth : Nat) → Object → Std.HashSet Nat → Array OutlineItem × Std.HashSet Nat
  | 0, _, seen => (#[], seen)
  | depth + 1, first, seen => Id.run do
    let mut items := #[]
    let mut next := first
    let mut seen := seen
    while true do
      let .ref number _ := next | break
      if seen.contains number then break
      let dict := (reader.file.object number).toDict
      let (children, below) := reader.outlineItems depth (dict.get "First") (seen.insert number)
      seen := below
      items := items.push {
        title := CMap.textString ((reader.file.get dict "Title").toBytes?.getD .empty)
        target := reader.target? dict
        isOpen := (reader.file.get dict "Count").toInt?.getD 0 > 0
        children }
      next := dict.get "Next"
    return (items, seen)

/-- The document's table of contents, as the file gives it. -/
def outline (reader : Reader) : Array OutlineItem :=
  (reader.outlineItems File.deepestTree ((reader.file.getDict reader.file.catalog "Outlines").get "First") {}).1

end Reader

end Pdf
