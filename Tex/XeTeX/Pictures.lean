import Pdf.Measure
import Tex.Engine.FileNames
import Tex.Engine.Lists
import Tex.PdfTeX.Actions
import Tex.XeTeX.Codes

/-!
# Pictures (§1348)

`\XeTeXpicfile` and `\XeTeXpdffile` append a whatsit that takes up room like a box. On the page it becomes a `\special` that has
the picture drawn.
-/

namespace Tex.Engine

open Pdf (Matrix Rectangle)

/-- A picture as macros have changed it so far. -/
private structure Picture where
  /-- What it takes up, in TeX's points. -/
  area : Rectangle
  matrix : Matrix := {}
  /-- The size that it still has to get, or 0 where macros leave that open. -/
  width : Float := 0
  height : Float := 0

/-- Transforms a picture. XeTeX keeps places in single precision. -/
private def Picture.transform (picture : Picture) (matrix : Matrix) : Picture :=
  let { left, low, right, high } := picture.area.transform matrix
  let single (x : Float) : Float := x.toFloat32.toFloat
  { picture with
    area := { left := single left, low := single low, right := single right, high := single high }
    matrix := picture.matrix * matrix }

/-- Gives a picture the size that macros want. If they leave one side open, it keeps its proportion. -/
private def Picture.resize (picture : Picture) : Picture :=
  let { area, width, height, .. } := picture
  let across := if width == 0 then height / area.height else width / area.width
  let up := if height == 0 then width / area.width else height / area.height
  if width == 0 && height == 0 then picture
  else { picture.transform (Matrix.scale across up) with width := 0, height := 0 }

/-- A length or number in multiples of 1/65536. -/
private def toFixed (x : Float) : Int32 := (x * 65536 + 0.5).toInt32

private def ofFixed (x : Int32) : Float := Float.ofInt x.toInt / 65536

/-- Reads a length for a picture, and returns 0 for one that makes no sense. -/
private def scanPictureLength : TexM Float := do
  scanNormalDimen
  let length ← curVal.get
  if length > 0 then return ofFixed length
  printErr "Improper image size ("
  printScaled length
  print "pt) will be ignored"
  help #["I can't scale images to zero or negative sizes,", "so I'm ignoring this."]
  error
  return 0

/-- Reads what macros want of a picture. Scales don't count any more once there is a size. -/
private partial def scanChanges (picture : Picture) : TexM Picture := do
  let scale (across up : Bool) : TexM Picture := do
    scanInt
    let factor := Float.ofInt (← curVal.get).toInt / 1000
    if picture.width != 0 || picture.height != 0 then return picture
    return picture.transform (Matrix.scale (if across then factor else 1) (if up then factor else 1))
  match ← scanKeywords ["scaled", "xscaled", "yscaled", "width", "height", "rotated"] with
  | none => return picture.resize
  | some 0 => scanChanges (← scale true true)
  | some 1 => scanChanges (← scale true false)
  | some 2 => scanChanges (← scale false true)
  | some 3 =>
    let width ← scanPictureLength
    scanChanges (if width == 0 then picture else { picture with width })
  | some 4 =>
    let height ← scanPictureLength
    scanChanges (if height == 0 then picture else { picture with height })
  | some _ =>
    scanDecimal
    let angle := ofFixed (← curVal.get) * 3.141592653589793 / 180
    scanChanges (picture.resize.transform { a := angle.cos, b := angle.sin, c := -angle.sin, d := angle.cos })

/-- Reads the area of an image file in PDF points. A page before the first one counts from the end, and beyond the last one
there is only that. `\XeTeXpicfile` takes a PDF, too, because that is what our `inkscape` writes instead of a PNG. -/
private def readArea (file : String) (isPdf : Bool) (page : Int) (box : PdfTex.PageBox) : TexM (Except String Rectangle) := do
  let some data ← readBytes file | return .error "the file was not found."
  let area := if isPdf then do
      let count := (← Pdf.File.ofBytes data).pages.size
      let page := if page < 0 then count + 1 + page else page
      Pdf.imageArea data (max 1 (min count page.toNat)) box
    else Pdf.imageArea data 1 box
  return area.mapError fun _ => "it was not a recognized image format."

/-- Makes a string of what `print_` prints. -/
private def printedString (print_ : TexM Unit) : TexM StrNumber := do
  let setting ← selector.get
  selector.set newString
  print_
  selector.set setting
  makeString

/-- Carries out `\XeTeXpicfile`, or `\XeTeXpdffile` if `isPdf`. -/
def loadPicture (isPdf : Bool) : Proc Unit := proc do
  scanFileName
  let file ← currentFile
  let page ← if ← if isPdf then scanKeyword "page" else pure false then do
      scanInt
      curVal.get
    else pure 0
  let boxes : List (String × PdfTex.PageBox) :=
    [("crop", .crop), ("media", .media), ("bleed", .bleed), ("trim", .trim), ("art", .art)]
  let box? := (← if isPdf then scanKeywords (boxes.map (·.1)) else pure none).bind (boxes[·]?)
  let area ← readArea file isPdf page.toInt (box?.elim .crop (·.2))
  let inPoints : Matrix := Matrix.scale (72.27 / 72) (72.27 / 72)
  let start := ({ area := area.toOption.getD { left := 0, low := 0, right := 1, high := 1 } } : Picture).transform inPoints
  let { area := { left, low, right, high }, matrix, .. } ← scanChanges { area := start.area }
  if let .error problem := area then
    printErr "Unable to load picture or PDF file '"
    printFileName (← curName.get) (← curArea.get) (← curExt.get)
    print "'"
    help #["The requested image couldn't be read because", problem]
    return ← error
  /- XeTeX drops the fractions of points here. The picture can be off by that much. -/
  let whole (x : Float) : Float := Float.ofInt x.toInt64.toInt
  let { a, b, c, d, e, f } := matrix * Matrix.translate (-whole left * 72 / 72.27) (-whole low * 72 / 72.27)
  let kind := if isPdf then pdfPageNode else pictureNode
  let p ← getNode (whatsitSize kind)
  setKind p whatsitNode kind
  setWidth p (toFixed (right - left))
  setHeight p (toFixed (high - low))
  setDepth p 0
  let path := (← ((← env).files.pathInTexLive file).toBaseIO).toOption.getD file
  setPicturePath p (← printedString (print path))
  setPictureSpecial p <| ← printedString do
    print "pdf:image matrix "
    for number in [a, b, c, d, e, f] do
      printScaled (toFixed number)
      printChar ' '
    print s!"page {page} "
    if let some (name, _) := box? then print s!"pagebox {name}box "
    print s!"({escaped file})"
  tailAppend p
where
  escaped (file : String) : String :=
    file.foldl (init := "") fun text char => (if "()\\".contains char then text.push '\\' else text).push char

end Tex.Engine
