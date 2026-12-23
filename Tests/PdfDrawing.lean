import Pdf.Builder
import Pdf.Embed
import Pdf.Reader
import Pdf.WritePaint
import Tests.PdfSupport

/-! Turns drawing commands back into a PDF, so that Poppler can show what our viewer is told to paint. -/

namespace Tests

open Pdf

def put (words : String) (out : ByteArray) : ByteArray := out ++ words.toUTF8

def putNumbers (values : List Float) (out : ByteArray) : ByteArray :=
  values.foldl (init := out) fun out value => (Serialize.decimal (.ofFloat value 5) out).push 32

def putMatrix (m : Matrix) (out : ByteArray) : ByteArray :=
  put "cm\n" (putNumbers [m.a, m.b, m.c, m.d, m.e, m.f] out)

def putPath (path : Path) (out : ByteArray) : ByteArray :=
  path.foldl (init := out) fun out segment =>
    match segment with
    | .move x y => put "m\n" (putNumbers [x, y] out)
    | .line x y => put "l\n" (putNumbers [x, y] out)
    | .curve x₁ y₁ x₂ y₂ x y => put "c\n" (putNumbers [x₁, y₁, x₂, y₂, x, y] out)
    | .close => put "h\n" out

/-- The fonts that Poppler has by itself, which stand in for those of the reader's system. -/
def standardFonts : Array String :=
  #["Helvetica", "Helvetica-Bold", "Helvetica-Oblique", "Helvetica-BoldOblique", "Times-Roman", "Times-Bold", "Times-Italic",
    "Times-BoldItalic", "Courier", "Courier-Bold", "Courier-Oblique", "Courier-BoldOblique", "Symbol", "ZapfDingbats"]

def standIn (font : SystemFont) : String :=
  let nearest := if font.isMonospaced then if font.isBold then "Courier-Bold" else "Courier" else StandardFonts.nearest font
  if font.isItalic && (nearest.startsWith "Helvetica" || nearest.startsWith "Courier") then
    nearest ++ if font.isBold then "Oblique" else "-Oblique"
  else nearest

/-- Glyphs that `WinAnsiEncoding` lacks. They take its first codes. -/
def extraGlyphs : Array String := #["minus", "fi", "fl", "fraction", "dotlessi", "Lslash", "lslash"]

/-- Text as codes of a stand-in, or question marks where it has none. -/
def encodeText (font text : String) : ByteArray :=
  let encoding : Encoding := match font with
    | "Symbol" => .symbol
    | "ZapfDingbats" => .zapfDingbats
    | _ => Encoding.ofRuns [(1, extraGlyphs), (32, Encoding.winAnsi.extract 32 256)]
  text.foldl (init := .empty) fun out letter =>
    let isLetter (name : String) : Bool := GlyphNames.toText? name font == some (.singleton letter)
    out.push (((encoding.findIdx? isLetter).getD '?'.toNat).toUInt8)

/-- What the page's resources have gathered. -/
structure Sketch where
  /-- Maps the page's drawing to the space that patterns are placed in. -/
  base : Matrix
  out : ByteArray := .empty
  builder : Builder := {}
  states : Array (String × Object) := #[]
  shadings : Array (String × Object) := #[]
  patterns : Array (String × Object) := #[]
  /-- The blend mode in force, and those that `restore` goes back to. -/
  blends : List BlendMode := [.normal]
  /-- What was written before each group that is still open, how the group is composited, and its content once a mask
  has begun. -/
  groups : List (ByteArray × Float × BlendMode × Option (MaskKind × ByteArray)) := []

namespace Sketch

def write (f : ByteArray → ByteArray) (sketch : Sketch) : Sketch := { sketch with out := f sketch.out }

/-- Sets how what comes next lies over what is behind it. -/
def setState (overlay : Write.Overlay) (sketch : Sketch) : Sketch :=
  let name := s!"S{sketch.states.size}"
  { sketch with states := sketch.states.push (name, .dict overlay.state) }.write (put s!"/{name} gs\n")

def setAlpha (alpha : Float) (sketch : Sketch) : Sketch :=
  sketch.setState { opacity := alpha, mode := sketch.blends.headD .normal }

def shading (ends : Array Float) (stops : Array GradientStop) : Object :=
  Write.shading "DeviceRGB" ends (stops.map fun { offset, color } => (offset, #[color.red, color.green, color.blue]))

/-- Fills whatever the clip leaves of the page with a gradient. -/
def shade (ends : Array Float) (stops : Array GradientStop) (sketch : Sketch) : Sketch :=
  let name := s!"G{sketch.shadings.size}"
  { sketch with shadings := sketch.shadings.push (name, shading ends stops) }.write (put s!"/{name} sh\n")

/-- Chooses what strokes are painted with. -/
def setPen (paint : Paint) (sketch : Sketch) : Sketch :=
  let gradient (ends : Array Float) (stops : Array GradientStop) (place : Matrix) : Sketch :=
    let name := s!"P{sketch.patterns.size}"
    let { a, b, c, d, e, f } := place * sketch.base
    let pattern : Object := .dict ⟨#[("PatternType", 2), ("Shading", shading ends stops),
      ("Matrix", .array (#[a, b, c, d, e, f].map fun value => .real (.ofFloat value 5)))]⟩
    { sketch with patterns := sketch.patterns.push (name, pattern) }.write (put s!"/Pattern CS /{name} SCN\n")
  match paint with
  | .solid color => sketch.write (put "RG\n" ∘ putNumbers [color.red, color.green, color.blue])
  | .linear x₀ y₀ x₁ y₁ stops => gradient #[x₀, y₀, x₁, y₁] stops {}
  | .radial x₀ y₀ r₀ x₁ y₁ r₁ stops place => gradient #[x₀, y₀, r₀, x₁, y₁, r₁] stops place

/-- Paints a path, which is still to be written, by a rule. -/
def fill (path : Path) (rule : FillRule) (paint : Paint) (sketch : Sketch) : Sketch :=
  let star := match rule with | .nonzero => "" | .evenOdd => "*"
  match paint with
  | .solid color =>
    sketch.setAlpha color.alpha
      |>.write (put "rg\n" ∘ putNumbers [color.red, color.green, color.blue])
      |>.write (put s!"f{star}\n" ∘ putPath path)
  | .linear x₀ y₀ x₁ y₁ stops =>
    sketch.write (put s!"W{star} n\n" ∘ putPath path ∘ put "q\n")
      |>.setAlpha ((stops[0]?.map (·.color.alpha)).getD 1)
      |>.shade #[x₀, y₀, x₁, y₁] stops |>.write (put "Q\n")
  | .radial x₀ y₀ r₀ x₁ y₁ r₁ stops place =>
    sketch.write (putMatrix place ∘ put s!"W{star} n\n" ∘ putPath path ∘ put "q\n")
      |>.setAlpha ((stops[0]?.map (·.color.alpha)).getD 1)
      |>.shade #[x₀, y₀, r₀, x₁, y₁, r₁] stops |>.write (put "Q\n")

/-- Strokes a path with the pen's own space as the current one, so that its nib keeps its shape. -/
def stroke (path : Path) (pen : Pen) (paint : Paint) (sketch : Sketch) : Sketch :=
  let alpha := match paint with
    | .solid color => color.alpha
    | .linear _ _ _ _ stops | .radial _ _ _ _ _ _ stops _ => (stops[0]?.map (·.color.alpha)).getD 1
  let nib := pen.nib
  let path := match nib.inverse? with | some inverse => path.transform inverse | none => path
  let cap := match pen.cap with | .butt => 0 | .round => 1 | .square => 2
  let join := match pen.join with | .miter => 0 | .round => 1 | .bevel => 2
  sketch.write (put "q\n") |>.setAlpha alpha |>.setPen paint |>.write (putMatrix nib)
    |>.write (put s!"w {cap} J {join} j " ∘ putNumbers [pen.width])
    |>.write (put "M [" ∘ putNumbers [pen.miterLimit])
    |>.write (put "d\n" ∘ putNumbers [pen.dashPhase] ∘ put "] " ∘ putNumbers pen.dash.toList)
    |>.write (put "S\nQ\n" ∘ putPath path)

/-- The ICC profile inside a JPEG file. -/
def profileOf? (file : ByteArray) : Option ByteArray :=
  let parts := (Jpeg.segments file true).filter fun segment =>
    segment.marker == 0xe2 && Syntax.startsWith file segment.start "ICC_PROFILE"
  if parts.isEmpty then none
  else some (parts.foldl (init := .empty) fun out segment => out ++ file.extract (segment.start + 14) segment.stop)

def addImage (image : Pdf.Image) (place : Matrix) (alpha : Float) (sketch : Sketch) : Sketch :=
  let (number, builder) := match image.data with
    | .jpeg file =>
      let (number, builder) := sketch.builder.reserve
      match Jpeg.readHeader file, profileOf? file with
      | .ok header, none => (number, Embed.jpeg file header number .empty none builder)
      | .ok header, some profile =>
        let (stream, builder) := builder.add (Builder.deflated (Serialize.items ⟨#[("N", header.components.size)]⟩ .empty) profile)
        let (space, builder) := builder.add (.plain (Serialize.object (.array #[.name "ICCBased", .ref stream 0]) .empty))
        (number, Embed.jpeg file header number .empty (some space) builder)
      | .error _, _ => (number, builder)
    | .rgba pixels =>
      let split : ByteArray × ByteArray := (pixels.size / 4).fold (init := (.empty, .empty)) fun index _ (color, opacity) =>
        (pixels.copySlice (4 * index) color color.size 3 false, opacity.push (pixels.get! (4 * index + 3)))
      let dict (space : String) : Dict :=
        (Embed.pictureDict image.width image.height 8 (.name space)).insert "Interpolate" (.bool image.isSmooth)
      let (mask, builder) := sketch.builder.add (Builder.deflated (Serialize.items (dict "DeviceGray") .empty) split.2)
      builder.add (Builder.deflated (Serialize.items ((dict "DeviceRGB").insert "SMask" (.ref mask 0)) .empty) split.1)
    | .packed _ => sketch.builder.reserve
  { sketch with builder }.write (put "q\n") |>.setAlpha alpha
    |>.write (put s!"/X{number} Do\nQ\n" ∘ putMatrix (({ d := -1, f := 1 } : Matrix) * place))

def resources (sketch : Sketch) : Dict :=
  let fonts := standardFonts.map fun name =>
    let font : Dict := ⟨#[("Type", .name "Font"), ("Subtype", .name "Type1"), ("BaseFont", .name name)]⟩
    let hasLetters := name != "Symbol" && name != "ZapfDingbats"
    (name, Object.dict (if hasLetters then font.insert "Encoding" (.dict ⟨#[("BaseEncoding", .name "WinAnsiEncoding"),
      ("Differences", .array (#[1] ++ extraGlyphs.map .name))]⟩) else font))
  let pictures := (Array.range sketch.builder.bodies.size).map fun index => (s!"X{index + 1}", Object.ref (index + 1) 0)
  ⟨#[("Font", .dict ⟨fonts⟩), ("XObject", .dict ⟨pictures⟩), ("ExtGState", .dict ⟨sketch.states⟩),
    ("Shading", .dict ⟨sketch.shadings⟩), ("Pattern", .dict ⟨sketch.patterns⟩)]⟩

/-- Makes a transparency group of some content, and returns its object. -/
def group (content : ByteArray) (width height : Float) (sketch : Sketch) : Nat × Sketch :=
  let dict := Write.group "DeviceRGB" { left := 0, low := 0, right := width, high := height } (.dict sketch.resources)
  let (number, builder) := sketch.builder.add (Builder.deflated (Serialize.items dict .empty) content)
  (number, { sketch with builder })

def command (drawing : Drawing) (sketch : Sketch) (command : Command) : Sketch :=
  match command with
  | .save => { sketch with blends := sketch.blends.headD .normal :: sketch.blends }.write (put "q\n")
  | .restore => { sketch with blends := sketch.blends.tail }.write (put "Q\n")
  | .clip path rule =>
    sketch.write (put (match rule with | .nonzero => "W n\n" | .evenOdd => "W* n\n") ∘ putPath path)
  | .blend mode => { sketch with blends := mode :: sketch.blends.tail }
  | .fill path rule paint => sketch.fill path rule paint
  | .stroke path pen paint => sketch.stroke path pen paint
  | .glyph glyph place paint => sketch.fill ((drawing.glyphs[glyph]!).outline.transform place) .nonzero paint
  | .stamp glyph place fill? stroke? =>
    let path := (drawing.glyphs[glyph]!).outline.transform place
    let sketch := match fill? with
      | some (rule, color) => sketch.fill path rule (.solid color)
      | none => sketch
    match stroke? with
    | some (pen, color) => sketch.stroke path { pen with nib := { place with e := 0, f := 0 } } (.solid color)
    | none => sketch
  | .text span font paint =>
    let name := standIn font
    let color : Color := match paint with | .solid color => color | _ => {}
    let { a, b, c, d, e, f } := span.place
    sketch.setAlpha color.alpha |>.write (put "rg\n" ∘ putNumbers [color.red, color.green, color.blue])
      |>.write (put "ET\n" ∘ put "Tj\n" ∘ Serialize.string (encodeText name span.text)
        ∘ put "Tm\n" ∘ putNumbers [a, b, c, d, e, f] ∘ put s!"BT /{name} 1 Tf ")
  | .image image place alpha => sketch.addImage drawing.images[image]! place alpha
  | .beginGroup alpha blend =>
    { sketch with groups := (sketch.out, alpha, blend, none) :: sketch.groups, out := .empty, blends := .normal :: sketch.blends }
  | .beginMask kind =>
    match sketch.groups with
    | (before, alpha, blend, _) :: rest =>
      { sketch with groups := (before, alpha, blend, some (kind, sketch.out)) :: rest, out := .empty }
    | [] => sketch
  | .endGroup =>
    match sketch.groups with
    | (before, alpha, blend, masked) :: rest =>
      let last := sketch.out
      let sketch := { sketch with groups := rest, blends := sketch.blends.tail, out := put "q\n" before }
      let (mask?, content, sketch) := match masked with
        | some (kind, content) =>
          let (number, sketch) := sketch.group last drawing.width drawing.height
          (some (kind, number), content, sketch)
        | none => (none, last, sketch)
      let (number, sketch) := sketch.group content drawing.width drawing.height
      sketch.setState { opacity := alpha, mode := blend, mask? } |>.write (put s!"/X{number} Do\nQ\n")
    | [] => sketch

end Sketch

/-- A PDF that paints what each drawing says to. -/
def drawingsToPdf (drawings : Array Drawing) : ByteArray := Id.run do
  let mut builder : Builder := {}
  let mut pages := #[]
  for drawing in drawings do
    let base : Matrix := { d := -1, f := drawing.height }
    let sketch := drawing.commands.foldl (Sketch.command drawing) { base, out := putMatrix base .empty, builder }
    let (content, after) := sketch.builder.add (Builder.deflated .empty sketch.out)
    let size : Object := .array #[0, 0, .real (.ofFloat drawing.width), .real (.ofFloat drawing.height)]
    let (page, after) := after.reserve
    builder := after
    pages := pages.push (page, size, content, sketch.resources)
  let (root, after) := builder.reserve
  builder := after
  for (page, size, content, resources) in pages do
    builder := builder.put page (.plain (Serialize.object (.dict ⟨#[("Type", .name "Page"), ("Parent", .ref root 0),
      ("MediaBox", size), ("Contents", .ref content 0), ("Resources", .dict resources)]⟩) .empty))
  builder := builder.put root (.plain (Serialize.object (.dict ⟨#[("Type", .name "Pages"), ("Count", pages.size),
    ("Kids", .array (pages.map fun (page, _) => .ref page 0))]⟩) .empty))
  let (catalog, after) := builder.add (.plain (Serialize.object (.dict ⟨#[("Type", .name "Catalog"),
    ("Pages", .ref root 0)]⟩) .empty))
  return after.finish 1 7 true (Serialize.items ⟨#[("Root", .ref catalog 0)]⟩ .empty)

/-- Averages each square of 4 by 4 pixels in a PPM picture, and drops its header. -/
def shrink (picture : ByteArray) : ByteArray := Id.run do
  let number (position : Nat) : Nat × Nat := (Syntax.natural? picture (Syntax.skipSpace picture position)).getD (0, position)
  let (width, next) := number 2
  let (height, next) := number next
  let start := (number next).2 + 1
  let mut out := ByteArray.emptyWithCapacity (width * height / 5)
  for y in [0:height / 4] do
    for x in [0:width / 4] do
      for part in [0:3] do
        let mut sum := 0
        for row in [0:4] do
          for column in [0:4] do
            sum := sum + (Syntax.byteAt picture (start + 3 * ((4 * y + row) * width + 4 * x + column) + part)).toNat
        out := out.push (sum / 16).toUInt8
  return out

/-- The picture that Poppler makes of a page, with four pixels for each point. -/
def popplerPicture (file : ByteArray) (index : Nat) (page : String) : TestM ByteArray :=
  IO.FS.withTempDir fun directory => do
    IO.FS.writeBinFile (directory / "file.pdf") file
    let number := toString (index + 1)
    let output ← IO.Process.output { cwd := directory, cmd := "pdftoppm", args := #[
      "-r", "288", "-singlefile", "-f", number, "-l", number, "file.pdf", "page"] }
    check s!"Poppler has no complaints about {page}" output.stderr.isEmpty output.stderr
    IO.FS.readBinFile (directory / "page.ppm")

/-- Checks that two pictures look alike. One byte in `allowance` may be off by a quarter of its range, since edges fall a
little differently. -/
def checkPictures (name : String) (expected drawn : ByteArray) (allowance : Nat) : TestM Unit := do
  let expected := shrink expected
  let drawn := shrink drawn
  let differing := drawn.size.fold (init := 0) fun position _ count =>
    let difference := ((drawn.get! position).toNat : Int) - (Syntax.byteAt expected position).toNat
    if difference.natAbs < 64 then count else count + 1
  check name (expected.size == drawn.size && differing * allowance < drawn.size) s!"{differing} of {drawn.size} bytes differ"

/-- Whether this machine has Poppler to compare pages with. -/
def hasPoppler : IO Bool := do
  if (← IO.Process.output { cmd := "which", args := #["pdftoppm"] }).exitCode == 0 then return true
  IO.println "Poppler is not here to compare pages with"
  return false

/-- Checks that Poppler shows the pages of a file as our drawings say, on machines that have Poppler. Each page has a
name and an allowance. -/
def checkAgainstPoppler (file : ByteArray) (drawings : Array Drawing) (pages : Array (String × Nat)) : TestM Unit := do
  unless ← hasPoppler do return
  let ours := drawingsToPdf drawings
  for h : index in [0:pages.size] do
    let (page, allowance) := pages[index]
    checkPictures s!"our drawing of {page} looks like Poppler's" (← popplerPicture file index page)
      (← popplerPicture ours index s!"our drawing of {page}") allowance

end Tests
