import Pdf.Bmp
import Pdf.Embed

/-! What TeX has to know about an image before it is placed. -/

namespace Pdf

structure Measure where
  width : Tex.Scaled
  height : Tex.Scaled
  /-- The proportion of width to height, which the two may have only roughly. -/
  proportion : Nat × Nat := (width.toNat, height.toNat)
  /-- How many pages the file has to choose from. -/
  pages : Nat := 1
  /-- The bits that a picture has for each part of a color, or 0 for a PDF. -/
  colorDepth : Nat := 0
  /-- The lower left and the upper right corner of the box of a page, before it is turned. -/
  corners : Array Tex.Scaled := #[0, 0, 0, 0]
  /-- The version in the first line of a PDF. The document's catalog can have a later one, which does not count for pdfTeX. -/
  version? : Option (Nat × Nat) := none
  /-- Whether it is a picture that is partly clear. -/
  isClear : Bool := false
  /-- Whether it is a PNG whose rows pdfTeX copies as they are. -/
  isCopied : Bool := false
  /-- Whether it is a page that is a transparency group. -/
  isGroup : Bool := false
deriving Repr, Inhabited

/-- How large TeX makes a number of pixels, 7227/100 points being an inch. -/
def Measure.ofPixels (pixels perInch : Nat) : Tex.Scaled :=
  (2 * pixels * 473628672 + 100 * perInch) / (200 * perInch)

/-- How large TeX makes a length in PDF points. pdfTeX has the length in single precision and this factor in double, which
decides about lengths that are half-way between two results. -/
def Measure.ofPoints (length : Float) : Tex.Scaled :=
  (length.toFloat32.toFloat * 65781.76).round.toInt64.toInt

/-- Whether a file is a PDF, which can have other things in front of it. -/
def isPdf (data : ByteArray) : Bool := (find? (data.extract 0 1024) "%PDF" 0).isSome

/-- Measures an image file, unscaled. Pictures that do not give a resolution have `perInch` pixels to the inch. -/
def measure (data : ByteArray) (page : Tex.PdfTex.ImagePage) (box : Tex.PdfTex.PageBox) (perInch : Nat := 72) :
    Except String Measure := do
  let picture (width height colorDepth : Nat) (density : Nat × Nat) : Measure :=
    let across := if density.1 == 0 then perInch else density.1
    let down := if density.2 == 0 then perInch else density.2
    { width := Measure.ofPixels width across, height := Measure.ofPixels height down
      proportion := (width * down, height * across), colorDepth }
  if let some start := find? (data.extract 0 1024) "%PDF" 0 then
    let file ← File.ofBytes data
    let some leaf := Embed.findPage? file page | throw "a page that the PDF does not have"
    let (width, height) := Embed.pageSize file leaf.dict box
    if width ≤ 0 || height ≤ 0 then throw "invalid image dimensions"
    let area := Embed.pageBox file leaf.dict box
    let (left, low) := (Measure.ofPoints area.left, Measure.ofPoints area.low)
    let version? := match ((Syntax.latin1 (data.extract (start + 5) (start + 8))).splitOn ".").map (·.toNat?) with
      | [some major, some minor] => some (major, minor)
      | _ => none
    return {
      version?, isGroup := (Embed.group? file leaf.dict).isSome
      width := Measure.ofPoints width, height := Measure.ofPoints height, pages := file.pages.size
      corners := #[left, low, left + Measure.ofPoints area.width, low + Measure.ofPoints area.height] }
  if data.extract 0 Png.signature.size == Png.signature then
    let image ← Png.ofBytes data
    let perInch (perMetre : Nat) : Nat := (perMetre * 127 + 2500) / 5000
    return { picture image.width image.height image.depth (perInch image.density.1, perInch image.density.2) with
      isClear := image.hasOpacity, isCopied := image.isCopied data }
  let header ← Jpeg.readHeader data
  let perInch := if header.isMetric then Jpeg.perInch else id
  return picture header.width header.height header.bits (perInch header.density.1, perInch header.density.2)

/-- The area of an image in PDF points, as XeTeX has it. A page of a PDF keeps its place on the paper. -/
def imageArea (data : ByteArray) (page : Nat) (box : Tex.PdfTex.PageBox) : Except String Rectangle := do
  if isPdf data then
    let file ← File.ofBytes data
    let some leaf := file.pages[page - 1]? | throw s!"Page {page} does not exist."
    let { left, low, .. } := Embed.pageBox file leaf.dict box
    let (width, height) := Embed.pageSize file leaf.dict box
    return { left, low, right := left + width, high := low + height }
  let picture (width height : Nat) (density : Nat × Nat) (unitsPerInch : Float) : Rectangle :=
    let length (pixels density : Nat) : Float :=
      if density == 0 then pixels.toFloat else pixels.toFloat * 72 / (density.toFloat * unitsPerInch)
    { left := 0, low := 0, right := length width density.1, high := length height density.2 }
  if data.extract 0 Png.signature.size == Png.signature then
    let image ← Png.ofBytes data
    return picture image.width image.height image.density 0.0254
  if let some header := Bmp.header? data then return picture header.width header.height header.density 0.0254
  let header ← Jpeg.readHeader data
  return picture header.width header.height header.density (if header.isMetric then 2.54 else 1)

end Pdf
