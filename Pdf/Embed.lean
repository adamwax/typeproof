import Pdf.Builder
import Pdf.File
import Pdf.Geometry
import Pdf.Jpeg
import Pdf.PageTree
import Pdf.Png
import Tex.Page

/-! Putting images into a PDF: PNG and JPEG files, and pages of other PDFs. -/

namespace Pdf

open Write (BuildM reserve put)

/-- Rounds to a number that PDF can write. -/
def Decimal.ofFloat (value : Float) (places : Nat := 4) : Decimal :=
  { mantissa := (value * (10 ^ places : Nat).toFloat).round.toInt64.toInt, places }

namespace Embed

def real (value : Float) (places : Nat := 4) : Object := .real (.ofFloat value places)

def streamOf (dict : Dict) (data : ByteArray) : Builder.Body := .stream (Serialize.items dict .empty) data

/-- What the author should know about a drawing, such as a font that another one stands in for. -/
structure Remark where
  /-- A sentence without its full stop, so that others can say after it in which drawing that is. -/
  text : String
  /-- What there is to say after that sentence. -/
  advice : String := ""
  /-- The path of the drawing. -/
  drawing : String
  /-- Whether something may look other than its author wants it. -/
  isWarning : Bool := true
deriving BEq, Repr

/-- The keys in the information of a PDF under which our programs keep the remarks on the drawing that it was made from: warnings,
and others. That happens once, but every pass that shows the PDF should tell. -/
private def remarkKeys : List (String × Bool) := [("TypeproofRemarks", true), ("TypeproofNotes", false)]

/-- The entries for remarks in the information of a PDF. -/
def entriesOf (remarks : Array Remark) : Array (String × Object) :=
  remarkKeys.toArray.filterMap fun (key, isWarning) =>
    let own := remarks.filter (·.isWarning == isWarning)
    if own.isEmpty then none
    else some (key, .array (own.map fun { text, advice, drawing, .. } => .array (#[text, advice, drawing].map (.string ·.toUTF8))))

def remarks (file : File) : Array Remark :=
  let information := file.getDict file.trailer "Info"
  remarkKeys.toArray.flatMap fun (key, isWarning) => (file.getItems information key).filterMap fun
    | .array #[.string text, .string advice, .string drawing] => return {
      text := ← String.fromUTF8? text, advice := ← String.fromUTF8? advice, drawing := ← String.fromUTF8? drawing, isWarning }
    | _ => none

/-- The files that a PDF of a drawing was made from, besides the drawing itself. -/
structure Ingredients where
  found : Array String := #[]
  missing : Array String := #[]
  /-- Endings of names. Every file of the project with one of them counts. -/
  endings : Array String := #[]

private def ingredientsKey : String := "TypeproofIngredients"

/-- The entry for them in the information of a PDF, unless there are none. By that, others can tell whether the PDF is out of date. -/
def Ingredients.entries (ingredients : Ingredients) : Array (String × Object) :=
  let { found, missing, endings } := ingredients
  let lists := #[found, missing, endings]
  if lists.all (·.isEmpty) then #[] else #[(ingredientsKey, .array (lists.map fun names => .array (names.map (.string ·.toUTF8))))]

def ingredients? (file : File) : Option Ingredients :=
  let names (list : Object) : Array String := ((file.resolve list).toItems).filterMap fun
    | .string name => String.fromUTF8? name
    | _ => none
  match file.getItems (file.getDict file.trailer "Info") ingredientsKey with
  | #[found, missing, endings] => some { found := names found, missing := names missing, endings := names endings }
  | _ => none

/-- What the dictionary of every image has. -/
def pictureDict (width height bits : Nat) (space : Object) : Dict :=
  ⟨#[("Type", .name "XObject"), ("Subtype", .name "Image"), ("Width", width), ("Height", height),
    ("BitsPerComponent", bits), ("ColorSpace", space)]⟩

def deviceSpace : Nat → Object
  | 1 => .name "DeviceGray"
  | 4 => .name "DeviceCMYK"
  | _ => .name "DeviceRGB"

/-- The entries of a dictionary, and those that macros add to it as far as their keys are new. -/
def withAttributes (dict : Dict) (attributes : ByteArray) : ByteArray :=
  match Syntax.object (Serialize.text " >>" (Serialize.text "<< " .empty ++ attributes)) 0 with
  | .ok (.dict raw, _) => Serialize.items (dict.merge raw) .empty
  | _ => (Serialize.items dict .empty).push 32 ++ attributes

/-- Writes the picture numbered `number`, with raw entries from macros added to its dictionary. -/
def putPicture (number : Nat) (dict : Dict) (attributes data : ByteArray) (builder : Builder) : Builder :=
  builder.put number (.stream (withAttributes dict attributes) data)

/-- Makes one colour of a picture clear, given the samples of a PNG image that have it. -/
def leaveOut (color : Option ByteArray) (count scale : Nat) (dict : Dict) : Dict :=
  match color with
  | some color =>
    dict.insert "Mask" (.array ((Array.range (2 * count)).map fun index => .int (word16 color (index / 2 * 2) * scale)))
  | none => dict

/-- What a PDF has of a PNG image that it cannot take as it is. -/
structure MadePicture where
  /-- Bits in each sample, of colour and opacity alike. -/
  depth : Nat
  color : Builder.Packed
  opacity? : Option Builder.Packed
deriving Inhabited

namespace MadePicture

def ofPng (image : Png) : MadePicture :=
  let { depth, color, opacity, isCompressed } := image.unpack
  let pack (data : ByteArray) : Builder.Packed := if isCompressed then { data, isZipped := true } else .ofData data
  { depth, color := pack color, opacity? := opacity.map pack }

/-- How many bytes it takes. -/
def size (picture : MadePicture) : Nat := picture.color.data.size + picture.opacity?.elim 0 (·.data.size)

end MadePicture

/-- Pictures with the files that they were made from, by the hashes of these. To make them takes seconds in some documents, so a process
that writes one PDF after the other keeps them. -/
abbrev MadePictures := Std.HashMap UInt64 (ByteArray × MadePicture)

namespace MadePictures

def find? (pictures : MadePictures) (key : UInt64) (file : ByteArray) : Option MadePicture := do
  let (known, picture) ← pictures[key]?
  guard (known == file)
  return picture

/-- As many of them as there is room for in `limit` bytes, and how many bytes they take. The files do not count, because the process has
them anyway. -/
def within (pictures : MadePictures) (limit : Nat) : MadePictures × Nat :=
  pictures.fold (init := ({}, 0)) fun (kept, size) key (file, picture) =>
    if size + picture.size ≤ limit then (kept.insert key (file, picture), size + picture.size) else (kept, size)

end MadePictures

/-- Puts a PNG image into the PDF. `picture` is what was made of it, unless the PDF can take the image as it is. -/
def png (image : Png) (picture : MadePicture) (number : Nat) (attributes : ByteArray) (space : Option Nat) (builder : Builder) :
    Builder :=
  let { width, height, depth, .. } := image
  let count := match image.colors with | .rgb => 3 | _ => 1
  let space : Object := match space, image.colors with
    | some object, _ => .ref object 0
    | none, .palette entries =>
      .array #[.name "Indexed", .name "DeviceRGB", (entries.size / 3 - 1 : Nat), .string (entries.extract 0 (entries.size / 3 * 3))]
    | none, _ => deviceSpace count
  if image.isPlain then
    let predictor : Dict := ⟨#[("Predictor", 15), ("Colors", count), ("BitsPerComponent", depth), ("Columns", width)]⟩
    let dict := (pictureDict width height depth space).insert "Filter" (.name "FlateDecode") |>.insert "DecodeParms" (.dict predictor)
    putPicture number (leaveOut image.clear count 1 dict) attributes image.rows.get builder
  else
    let { depth, color, opacity? } := picture
    let dict := pictureDict width height depth space
    match opacity? with
    | none => builder.put number (color.body (withAttributes (leaveOut image.clear count image.scale dict) attributes))
    | some opacity =>
      let (mask, builder) := builder.add (opacity.body (Serialize.items (pictureDict width height depth (.name "DeviceGray")) .empty))
      builder.put number (color.body (withAttributes (dict.insert "SMask" (.ref mask 0)) attributes))

/-- Adobe's programs store the inks of a CMYK image the other way round, and leave a marker that says who
wrote the file. -/
def jpeg (data : ByteArray) (header : Jpeg.Header) (number : Nat) (attributes : ByteArray) (space : Option Nat)
    (builder : Builder) : Builder :=
  let count := header.components.size
  let dict := pictureDict header.width header.height 8 (space.elim (deviceSpace count) (.ref · 0))
  let dict := dict.insert "Filter" (.name "DCTDecode")
  let dict := if count == 4 && header.adobe.isSome then dict.insert "Decode" (.array #[1, 0, 1, 0, 1, 0, 1, 0]) else dict
  putPicture number dict attributes data builder

/-- A Type 1 font of an included page. -/
structure IncludedFont where
  /-- The number that it has in the new PDF. -/
  number : Nat
  dict : Dict
  /-- The object in its own file that has its outlines. -/
  outlines : Nat

/-- Copies objects from another PDF. An object keeps its new number for as long as the importer lasts, so
pages of one file share their fonts. -/
structure Importer where
  file : File
  numbers : Std.HashMap Nat Nat := {}
  /-- Objects that have been given a number but are not copied yet, by their old number and the new one. -/
  pending : List (Nat × Nat) := []
  /-- Fonts that are not copied yet, because others may turn out to have the same outlines. -/
  fonts : Array IncludedFont := #[]

abbrev ImportM := StateT Importer BuildM

namespace Importer

def number (old : Nat) : ImportM Nat := do
  if let some new := (← get).numbers[old]? then return new
  let new ← reserve
  modify fun importer => { importer with numbers := importer.numbers.insert old new, pending := (old, new) :: importer.pending }
  return new

/-- Gives every reference inside an object the number of its copy. -/
partial def renumber (object : Object) : ImportM Object := do
  match object with
  | .ref old _ => return .ref (← number old) 0
  | .array items => return .array (← items.mapM renumber)
  | .dict dict => return .dict ⟨← dict.entries.mapM fun (key, value) => return (key, ← renumber value)⟩
  | object => return object

def body (object : Object) : ImportM Builder.Body := do
  match object with
  | .stream dict data =>
    let dict := dict.without ["Length"]
    return streamOf (← renumber (.dict dict)).toDict data
  | object => return .plain (Serialize.object (← renumber object) .empty)

/-- The object with the outlines of a Type 1 font, if `font` is one that has them. -/
def outlines? (file : File) (font : Object) : Option Nat := do
  guard ((file.get font.toDict "Subtype").toName? == some "Type1")
  let .ref outlines _ := (file.getDict font.toDict "FontDescriptor").get "FontFile" | none
  return outlines

/-- Copies what is pending, and whatever that refers to in turn, up to Type 1 fonts. -/
partial def finish : ImportM Unit := do
  let { file, pending, .. } ← get
  match pending with
  | [] => return
  | (old, new) :: pending =>
    modify ({ · with pending })
    let object := file.object old
    match outlines? file object with
    | some outlines => modify fun importer => { importer with fonts := importer.fonts.push { number := new, dict := object.toDict, outlines } }
    | none => put new (← body object)
    finish

end Importer

/-- The boxes to try for a page, the one asked for first. -/
def boxKeys : Tex.PdfTex.PageBox → List String
  | .media => ["MediaBox"]
  | .crop => ["CropBox", "MediaBox"]
  | .bleed => ["BleedBox", "CropBox", "MediaBox"]
  | .trim => ["TrimBox", "CropBox", "MediaBox"]
  | .art => ["ArtBox", "CropBox", "MediaBox"]

/-- A box of a page as far as it is within the medium. -/
def pageBox (file : File) (page : Dict) (box : Tex.PdfTex.PageBox) : Rectangle :=
  let media := (file.box? page "MediaBox").getD { left := 0, low := 0, right := 612, high := 792 }
  (((boxKeys box).findSome? (file.box? page)).getD media).intersect media

/-- The width and height of a page as it is shown. -/
def pageSize (file : File) (page : Dict) (box : Tex.PdfTex.PageBox) : Float × Float :=
  let area := pageBox file page box
  if file.quarterTurns page % 2 == 1 then (area.height, area.width) else (area.width, area.height)

/-- Finds the page that macros ask for by number or by the name of a destination on it. -/
def findPage? (file : File) : Tex.PdfTex.ImagePage → Option Leaf
  | .number number => file.pages[number - 1]?
  | .name name => do
    let destination := file.resolve (← file.destinations[Syntax.latin1 name]?)
    let place := match destination with
      | .dict dict => file.resolve (dict.get "D")
      | place => place
    let .ref number _ := place.toItems.getD 0 .null | none
    file.pages.find? (·.object == number)

/-- The transparency group that a page is, if any. -/
def group? (file : File) (page : Dict) : Option Object :=
  (page.find? "Group").filter (file.resolve · matches .dict _)

/-- Turns a page of another PDF into a form XObject whose lower left corner is at the origin. Returns the transparency group
that the page is, if any. -/
def page (file : File) (dict : Dict) (box : Tex.PdfTex.PageBox) (number : Nat) (attributes : ByteArray) :
    ImportM (Option Object) := do
  let area := pageBox file dict box
  let turns := file.quarterTurns dict
  let matrix : Array Float :=
    if turns == 1 then #[0, -1, 1, 0, -area.low, area.right]
    else if turns == 2 then #[-1, 0, 0, -1, area.right, area.high]
    else if turns == 3 then #[0, 1, -1, 0, area.high, -area.left]
    else #[1, 0, 0, 1, -area.left, -area.low]
  let resources ← Importer.renumber (dict.get "Resources")
  let (filters, data) : Dict × ByteArray := match file.get dict "Contents" with
    | .stream dict data => (⟨dict.entries.filter fun entry => entry.1 == "Filter" || entry.1 == "DecodeParms"⟩, data)
    | content =>
      let data := content.toItems.foldl (init := ByteArray.empty) fun data part => (data ++ file.streamData part).push 10
      (⟨#[("Filter", .name "FlateDecode")]⟩, compress data)
  let filters ← Importer.renumber (.dict filters)
  /- pdfTeX has as many places. With fewer, some viewers round an edge to another pixel. -/
  let numbers (values : Array Float) : Object := .array (values.map (real · 8))
  let form : Dict := ⟨#[("Type", .name "XObject"), ("Subtype", .name "Form"), ("FormType", 1),
    ("BBox", numbers #[area.left, area.low, area.right, area.high]), ("Matrix", numbers matrix),
    ("Resources", resources)]⟩
  let group ← (group? file dict).mapM Importer.renumber
  let form := (group.elim form (form.insert "Group" ·)).merge filters.toDict
  put number (.stream (withAttributes form attributes) data)
  Importer.finish
  return group

end Embed

end Pdf
