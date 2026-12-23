import Pdf.WritePaint
import Pdf.WriteWords
import Ps.Canvas
import Svg.Area
import Svg.Scope

/-!
# Writing PDFs

Puts what drawings show into a PDF. All of its streams find fonts, images, patterns, groups and graphics states in the same list of
names, where each is a letter with the number of the object.
-/

namespace Svg

open Pdf (Matrix Rectangle Color Object Dict Builder)
open Pdf.Embed (real)
open Pdf.Write (BuildM Overlay add addObject)
open Ps (Canvas Clip)

/-! ## Streams -/

/-- A content stream that is being written. -/
private structure Sheet where
  canvas : Canvas := {}
  /-- The graphics state that is in force, if it isn't the usual one, and what was set before it. -/
  chosen? : Option (Nat × Ps.Settings) := none

/-- What a group or a pattern starts with. It can be drawn while anything is set, so it has to set all that it needs. -/
private def Sheet.inside : Sheet := { canvas := { settings := { fill := none, line := none, stroke := none } } }

namespace Sheet

/-- Goes back to the usual graphics state. -/
private def leave (sheet : Sheet) : Canvas :=
  sheet.chosen?.elim sheet.canvas fun (_, settings) => { sheet.canvas with settings }.endText.write "Q\n"

/-- Writes something in a graphics state, and cut to paths. -/
private def put (state? : Option Nat) (clip : Clip) (write : Canvas → Canvas) (sheet : Sheet) : Sheet :=
  let isSame := sheet.chosen?.map (·.1) == state? && sheet.canvas.levels.back?.map (·.1.id) == clip.head?.map (·.id)
  let sheet := if isSame then sheet else
    let canvas := (sheet.leave.setClip clip).endText
    state?.elim { canvas } fun state => { canvas := canvas.write s!"q /S{state} gs\n", chosen? := some (state, canvas.settings) }
  { sheet with canvas := write sheet.canvas }

private def finish (sheet : Sheet) : ByteArray := sheet.leave.finish.out

end Sheet

/-! ## The file -/

private structure Press where
  builder : Builder := {}
  /-- The fonts of the drawing, without those that a PDF can't have. -/
  faces : Array (Option Pdf.Content.WordFace) := #[]
  /-- The images of the drawing, with the objects of those that are in the file. -/
  images : Array (Bitmap × Option Nat) := #[]
  hasClearImage : Bool := false
  patterns : Array Nat := #[]
  groups : Array Nat := #[]
  states : Array (Overlay × Nat) := #[]
  /-- How often something has been cut to a path, and the last time. -/
  cuts : Nat := 0
  lastCut : Clip := []

private abbrev WriteM := StateM Press

private def build {α : Type} (step : BuildM α) : WriteM α :=
  modifyGet fun press => let (result, builder) := step.run press.builder; (result, { press with builder })

/-- The object with the names of everything, which comes first in the file. -/
private def names : Object := .ref 1 0

private def names.dict (press : Press) : Dict :=
  let named (letter : String) (objects : Array Nat) : Array (String × Object) :=
    objects.map fun object => (s!"{letter}{object}", .ref object 0)
  let fonts := press.faces.filterMap (·.map fun face => (face.name, Object.ref face.object 0))
  let entries := #[("ExtGState", named "S" (press.states.map (·.2))), ("Pattern", named "P" press.patterns),
    ("XObject", named "I" (press.images.filterMap (·.2)) ++ named "G" press.groups), ("Font", fonts)]
  ⟨(entries.filter fun (_, entries) => !entries.isEmpty).map fun (kind, entries) => (kind, .dict ⟨entries⟩)⟩

/-- The graphics state for something that doesn't simply cover what is behind it. -/
private def stateOf (overlay : Overlay) : WriteM (Option Nat) := do
  let overlay := { overlay with opacity := (overlay.opacity * 1000).round / 1000 }
  if overlay == {} then return none
  if let some (_, known) := (← get).states.find? (·.1 == overlay) then return known
  let object ← build (addObject (.dict overlay.state))
  modify fun press => { press with states := press.states.push (overlay, object) }
  return object

private def stream (dict : Dict) (content : ByteArray) : Builder.Body := Builder.deflated (Pdf.Serialize.items dict .empty) content

private def addGroup (space : String) (area : Rectangle) (content : ByteArray) : WriteM Nat := do
  let object ← build (add (stream (Pdf.Write.group space area names) content))
  modify fun press => { press with groups := press.groups.push object }
  return object

private def placed (dict : Dict) (place : Matrix) : Dict :=
  let { a, b, c, d, e, f } := place
  dict.insert "Matrix" (.array (#[a, b, c, d, e, f].map (real · 8)))

private def addPattern (body : Builder.Body) : WriteM Nat := do
  let object ← build (add body)
  modify fun press => { press with patterns := press.patterns.push object }
  return object

private def addGradient (gradient : Gradient) (space : String) (parts : Color → Array Float) : WriteM Nat :=
  let shading := Pdf.Write.shading space gradient.ends (gradient.stops.map fun { offset, color } => (offset, parts color))
  let dict : Dict := ⟨#[("Type", .name "Pattern"), ("PatternType", 2), ("Shading", shading)]⟩
  addPattern (.plain (Pdf.Serialize.object (.dict (placed dict gradient.place)) .empty))

/-! ## Images -/

/-- Rows of bytes in which most are what they add to the one above or to the pixel before. That takes far less room if colours
change slowly. Before each row is the number of what it does. -/
private def predicted (rows : ByteArray) (rowSize size : Nat) : ByteArray :=
  times (rows.size / rowSize) (.emptyWithCapacity (rows.size + rows.size / rowSize)) fun out row =>
    let start := row * rowSize.toUSize
    /- What a byte adds to the one above, and to the one before. -/
    let changes (index : USize) : UInt8 × UInt8 :=
      let value := byteIn rows (start + index)
      let above := if row == 0 then 0 else byteIn rows (start + index - rowSize.toUSize)
      let before := if index < size.toUSize then 0 else byteIn rows (start + index - size.toUSize)
      (value - above, value - before)
    let far (change : UInt8) : Float := (min change (0 - change)).toFloat
    let gain := times rowSize 0.0 fun sum index => let (above, before) := changes index; sum + far before - far above
    let isAbove : Bool := gain ≥ 0
    times rowSize (out.push (if isAbove then 2 else 1)) fun out index =>
      let (above, before) := changes index
      out.push (if isAbove then above else before)

/-- Adds what a filter has made. If all of it has one colour, a single pixel has that. -/
private def addPixels (pixels : Pixels) (attributes : Dict) : BuildM Nat := do
  let byte (value : Float) : UInt8 := (value * 255 + 0.5).toUInt8
  let count := pixels.width * pixels.height
  let add (width height size : Nat) (space : String) (more : Dict) (rows : ByteArray) : BuildM Nat := do
    let predictor : Dict := ⟨#[("Predictor", 15), ("Colors", size), ("BitsPerComponent", 8), ("Columns", width)]⟩
    let dict := (Pdf.Embed.pictureDict width height 8 (.name space)).insert "DecodeParms" (.dict predictor)
    let dict := dict.merge (attributes.merge more)
    Pdf.Write.add (Builder.zipped (Pdf.Serialize.items dict .empty) (Pdf.compress (predicted rows (width * size) size)))
  let opacity ← add pixels.width pixels.height 1 "DeviceGray" ⟨#[]⟩ <|
    times count (.emptyWithCapacity count) fun out index => out.push (byte (pixels.alphaAt index))
  let mask : Dict := ⟨#[("SMask", .ref opacity 0)]⟩
  if pixels.isFlat then add 1 1 3 "DeviceRGB" mask ⟨#[byte pixels.red, byte pixels.green, byte pixels.blue]⟩
  else
    add pixels.width pixels.height 3 "DeviceRGB" mask <| times count (.emptyWithCapacity (3 * count)) fun out index =>
      pixels.read index fun red green blue alpha =>
        let whole (part : Float) : UInt8 := if alpha > 0 then byte (part / alpha) else 0
        ((out.push (whole red)).push (whole green)).push (whole blue)

/-- Adds an image. Returns whether it is partly clear, too. -/
private def addImage (image : Bitmap) : BuildM (Nat × Bool) := do
  let attributes : Dict := if image.isSmooth then ⟨#[("Interpolate", .bool true)]⟩ else ⟨#[]⟩
  let some file := image.file? | return (← addPixels image.pixels.get attributes, true)
  let object ← Pdf.Write.reserve
  let attributes := Pdf.Serialize.items attributes .empty
  if let .ok picture := Pdf.Png.ofBytes file then
    modify (Pdf.Embed.png picture (.ofPng picture) object attributes none)
    return (object, picture.hasOpacity)
  if let .ok header := Pdf.Jpeg.readHeader file then modify (Pdf.Embed.jpeg file header object attributes none)
  return (object, false)

/-- The object of an image. Only those that can be seen are in the file. -/
private def objectOf (number : Nat) : WriteM (Option Nat) := do
  let some (image, object?) := (← get).images[number]? | return none
  if object?.isSome then return object?
  let (object, isClear) ← build (addImage image)
  modify fun press => { press with
    images := press.images.set! number (image, some object), hasClearImage := press.hasClearImage || isClear }
  return object

/-! ## Items -/

/-- The rectangle around some items, with room for the edges of pixels, as far as it can be seen. -/
private def around (items : Array Item) (seen : Rectangle) : Rectangle :=
  let { left, low, right, high } := (Area.bound items).getD { left := 0, low := 0, right := 0, high := 0 }
  ({ left := left - 1, low := low - 1, right := right + 1, high := high + 1 } : Rectangle).intersect seen

mutual

/-- Writes items, of which only what is in a rectangle can be seen. -/
private partial def paint (items : Array Item) (seen : Rectangle) (clip : Clip) (sheet : Sheet) : WriteM Sheet :=
  items.foldlM (init := sheet) fun sheet item => do
    match item with
    | .shape path rule fill? line? =>
      let sheet ← fill?.elim (pure sheet) fun paint =>
        cover paint (around #[.shape path rule none none] seen) clip sheet (Canvas.fill path rule · clip)
      line?.elim (pure sheet) fun (pen, paint) =>
        let area := around #[.shape path rule none (some (pen, paint))] seen
        cover paint area clip sheet (Canvas.stroke path (strokeOf pen) pen.nib · clip)
    | .word font word place ink paint? =>
      let (some face, some paint) := ((← get).faces.getD font none, paint?) | return sheet
      let writer : Pdf.Content.Writer := { faces := #[], wordFaces := #[some face], drawables := {}, height := 0 }
      let text := (writer.word 0 0 0 word).endText.out
      let size := face.size.toFloat
      cover paint (ink.intersect seen) clip sheet fun paint canvas =>
        canvas.picture text (.scale (1 / size) (1 / size) * place) (some paint) clip
    | .picture number place opacity =>
      let some object ← objectOf number | return sheet
      return sheet.put (← stateOf { opacity }) clip (Canvas.picture s!"/I{object} Do\n".toUTF8 place none clip)
    | .text _ items => paint items seen clip sheet
    | .clipped path rule items =>
      let some area := Area.ofPath path | return sheet
      let bounds := area.intersect seen
      if !(bounds.width > 0 && bounds.height > 0) then return sheet
      let isSame (cut : Clip) : Bool := match cut with
        | [] => false
        | step :: rest => step.rule == rule && step.path == path && rest.head?.map (·.id) == clip.head?.map (·.id)
      let inside ← modifyGet fun (press : Press) =>
        if isSame press.lastCut then (press.lastCut, press)
        else
          let inside := { id := press.cuts, path, rule, bounds } :: clip
          (inside, { press with cuts := press.cuts + 1, lastCut := inside })
      paint items bounds inside sheet
    | .masked kind mask items =>
      let seen := around items seen
      let mask ← groupOf mask seen
      together { mask? := some (kind, mask) } items seen clip sheet
    | .blended opacity mode items => together { opacity, mode } items (around items seen) clip sheet

/-- Writes items that are put together before they lie over anything. -/
private partial def together (overlay : Overlay) (items : Array Item) (seen : Rectangle) (clip : Clip) (sheet : Sheet) :
    WriteM Sheet := do
  let group ← groupOf items seen
  return sheet.put (← stateOf overlay) clip fun canvas => (canvas.setClip clip).endText.write s!"/G{group} Do\n"

private partial def groupOf (items : Array Item) (seen : Rectangle) : WriteM Nat := do
  addGroup "DeviceRGB" seen (← paint items seen [] .inside).finish

/-- Writes something in a paint, for which a PDF may need a pattern or a mask. `area` is around it. -/
private partial def cover (paint_ : Paint) (area : Rectangle) (clip : Clip) (sheet : Sheet) (write : Ps.Paint → Canvas → Canvas) :
    WriteM Sheet := do
  match paint_ with
  | .solid { red, green, blue, alpha } =>
    if alpha ≤ 0 then return sheet
    let paint := if red == green && green == blue then .gray red else .rgb red green blue
    return sheet.put (← stateOf { opacity := alpha }) clip (write paint)
  | .gradient gradient =>
    let pattern ← addGradient gradient "DeviceRGB" fun color => #[color.red, color.green, color.blue]
    let first := gradient.stops[0]?.elim 1 (·.color.alpha)
    let overlay ← if gradient.stops.all (·.color.alpha == first) then pure { opacity := first } else
      let opacity ← addGradient gradient "DeviceGray" fun color => #[color.alpha]
      let mask ← addGroup "DeviceGray" area (Sheet.inside.canvas.fill area.path .nonzero (.pattern opacity #[]) []).finish.out
      pure { mask? := some (.luminosity, mask) }
    return sheet.put (← stateOf overlay) clip (write (.pattern pattern #[]))
  | .tiles cell place opacity items =>
    let content := (← paint items cell [] .inside).finish
    let { left, low, right, high } := cell
    let dict : Dict := ⟨#[("Type", .name "Pattern"), ("PatternType", 1), ("PaintType", 1), ("TilingType", 1),
      ("BBox", .array (#[left, low, right, high].map (real · 5))), ("XStep", real cell.width 5), ("YStep", real cell.height 5),
      ("Resources", names)]⟩
    let pattern ← addPattern (stream (placed dict place) content)
    return sheet.put (← stateOf { opacity }) clip (write (.pattern pattern #[]))

end

/-! ## Fonts -/

mutual

/-- Goes through all words in some items, those in patterns and masks among them. -/
private partial def wordsIn (items : Array Item) (uses : Array Pdf.WordText.Uses) : Array Pdf.WordText.Uses :=
  items.foldl (init := uses) fun uses item =>
    match item with
    | .shape _ _ fill? line? => wordsInPaint (line?.map (·.2)) (wordsInPaint fill? uses)
    | .word font word _ _ paint? => wordsInPaint paint? (uses.modify font (·.add word))
    | .picture .. => uses
    | .text _ items | .clipped _ _ items | .blended _ _ items => wordsIn items uses
    | .masked _ mask items => wordsIn items (wordsIn mask uses)

private partial def wordsInPaint (paint? : Option Paint) (uses : Array Pdf.WordText.Uses) : Array Pdf.WordText.Uses :=
  match paint? with
  | some (.tiles _ _ _ items) => wordsIn items uses
  | _ => uses

end

private def addFont (font : UsedFont) (index : Nat) (uses : Pdf.WordText.Uses) : BuildM (Option Pdf.Content.WordFace) := do
  if uses.alone.isEmpty then return none
  let { font := { face, size, .. }, file, number, .. } := font.opened
  let font : Tex.WordFont := { file, data := face.data, number, size }
  match ← (Pdf.Write.addWordFont font uses s!"F{index}").run with
  | .ok face => return some { face with size := .ofRatio (size * 25) 1644544 4 }
  | .error reason =>
    Pdf.Write.complain s!"a PDF cannot have the font {(System.FilePath.mk file).fileName.getD file} ({reason})"
    return none

/-! ## Pages -/

/-- Moves what a page shows, so that the page starts at 0. Patterns go by the space that a stream starts in, so a matrix in the
stream itself wouldn't move them. -/
private def moved (area : Rectangle) (content : ByteArray) : WriteM ByteArray := do
  if area.left == 0 && area.low == 0 then return content
  let box := #[area.left, area.low, area.right, area.high].map (real · 4)
  let dict : Dict := ⟨#[("Type", .name "XObject"), ("Subtype", .name "Form"), ("BBox", .array box), ("Resources", names)]⟩
  let form ← build (add (stream (placed dict (.translate (-area.left) (-area.low))) content))
  modify fun press => { press with groups := press.groups.push form }
  return s!"/G{form} Do".toUTF8

/-- Makes a PDF of a drawing, with remarks on that for the author, and with what it was made from. Each page shows some items in a
part of the plane. -/
def write (drawing : String) (pages : Array (Array Item × Rectangle)) (fonts : Array UsedFont) (images : Array Bitmap)
    (remarks : Array Pdf.Embed.Remark) (ingredients : Pdf.Embed.Ingredients) : ByteArray :=
  let write : WriteM ByteArray := do
    discard <| build Pdf.Write.reserve
    let uses := pages.foldl (init := .replicate fonts.size {}) fun uses (items, _) => wordsIn items uses
    let faces ← build ((fonts.zip uses).mapIdxM fun index (font, uses) => addFont font index uses)
    modify ({ · with faces, images := images.map (·, none) })
    let tree ← build Pdf.Write.reserve
    let contents ← pages.mapM fun (items, area) => do moved area (← paint items area [] {}).finish
    let hasGroup := !(← get).states.isEmpty || (← get).hasClearImage
    let kids ← (contents.zip pages).mapM fun (content, _, area) => build do
      let content ← add (stream {} content)
      let box := #[0, 0, real area.width 4, real area.height 4]
      let page : Dict := ⟨#[("Type", .name "Page"), ("Parent", .ref tree 0), ("MediaBox", .array box), ("Resources", names),
        ("Contents", .ref content 0)]⟩
      let group : Dict := ⟨#[("S", .name "Transparency"), ("CS", .name "DeviceRGB"), ("I", .bool true)]⟩
      return Object.ref (← addObject (.dict (if hasGroup then page.insert "Group" (.dict group) else page))) 0
    let press ← get
    build do
      Pdf.Write.putObject 1 (.dict (names.dict press))
      Pdf.Write.putObject tree (.dict ⟨#[("Type", .name "Pages"), ("Kids", .array kids), ("Count", kids.size)]⟩)
      let catalog ← addObject (.dict ⟨#[("Type", .name "Catalog"), ("Pages", .ref tree 0)]⟩)
      let remarks := remarks ++ press.builder.complaints.map ({ text := ·, drawing })
      let entries := Pdf.Embed.entriesOf remarks ++ ingredients.entries
      let information ← if entries.isEmpty then pure #[] else pure #[("Info", Object.ref (← addObject (.dict ⟨entries⟩)) 0)]
      return (← get).finish 1 5 true (Pdf.Serialize.items ⟨#[("Root", .ref catalog 0)] ++ information⟩ .empty)
  (write.run {}).1

end Svg
