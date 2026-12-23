import Net.Base64
import Pdf.Jpeg
import Pdf.Png
import Svg.Css
import Svg.Scope
import Tex.XeTeX.Encodings

/-!
# Images

Pixels in a drawing, from its own file or from others.
-/

namespace Svg

open Xml (Element)

/-- A file in UTF-8. What programs print is in UTF-16 if someone has sent it to a file in PowerShell. In what a few old programs
write, each byte is a character. -/
private def inUtf8 (file : ByteArray) : ByteArray :=
  match Tex.XeTex.Encoding.ofStart file with
  | (.utf16 isBigEndian, start) =>
    let { characters, .. } := (Tex.XeTex.Encoding.utf16 isBigEndian).line file start file.size
    (characters.foldl (init := "") fun text c => text.push (.ofNat c.toNat)).toUTF8
  | _ => if (String.fromUTF8? file).isSome then file else (Pdf.Syntax.latin1 file).toUTF8

/-- Reads a drawing, with everything that style sheets say in the attributes of its elements, or says what is wrong with it. -/
def parse (file : ByteArray) : Except String Element := do
  let root ← (Xml.parse (inUtf8 file)).mapError (s!"line {·} of it is not proper XML")
  if root.name != "svg" then throw "it is not an SVG file"
  return Css.apply root

/-- What escapes such as `%20` in an address stand for. -/
private def unescaped (part : String.Slice) : ByteArray := Pdf.Syntax.unescape '%'.toUInt8 part.toString.toUTF8

/-- The bytes that an address has in itself, after `data:`. -/
private def inside? (data : String.Slice) : Option ByteArray :=
  let content := unescaped ((data.dropWhile (· != ',')).drop 1)
  if !(data.takeWhile (· != ',')).endsWith "base64" then content
  else
    let letters := content.foldl (init := .emptyWithCapacity content.size) fun letters byte =>
      if Pdf.Syntax.isSpace byte then letters else letters.push byte
    Net.Base64.decode? (String.fromUTF8Lossy letters)

/-- Finds the file of an image. People move their files, and some programs write the whole path on their own computer, so its name
is enough. -/
private def file? (address : String.Slice) : DrawM (Option (String × ByteArray)) := do
  let path := String.fromUTF8Lossy (unescaped (address.dropPrefix "file://"))
  let beside := (System.FilePath.mk (← read).source.path).withFileName path
  let { read, .. } ← get
  [beside.toString, (path.splitOn "/").getLastD path].findSomeM? fun path => return (← read path).map (path, ·)

/-- The size that a drawing asks for. A part of an unknown page is as large as the drawing's own numbers go. -/
def sizeOf (root : Element) : Float × Float :=
  let view? := viewBox? root
  let side (name : String) (own : Option Float) : Float :=
    match (root.value? name).bind (read? length) with
    | some length => if length.unit == "%" then own.getD 100 * length.value / 100 else length.units 16 0
    | none => own.getD 100
  (side "width" (view?.map (·.width)), side "height" (view?.map (·.height)))

inductive Picture where
  /-- A drawing, with the path of its file if it is not a part of this one. -/
  | drawing (root : Element) (path? : Option String)
  /-- The number of an image with its width and height in pixels. -/
  | bitmap (number width height : Nat)

/-- The size of a picture if nobody says another. -/
def Picture.size : Picture → Float × Float
  | .drawing root _ => sizeOf root
  | .bitmap _ width height => (width.toFloat, height.toFloat)

/-- Reads an image. -/
def picture? (address : String) (isSmooth : Bool) : DrawM (Option Picture) := do
  let address := address.trimAscii
  let (what, path?, data) ← match address.dropPrefix? "data:" with
    | some data => pure ("an embedded image", none, (inside? data).getD .empty)
    | none =>
      let what := s!"the image {address}"
      let some (path, data) ← file? address | remark s!"{what} is not in the project"; return none
      pure (what, some path, data)
  let size? : Option (Nat × Nat) :=
    match Pdf.Png.ofBytes data, Pdf.Jpeg.readHeader data with
    | .ok image, _ => some (image.width, image.height)
    | _, .ok header => some (header.width, header.height)
    | _, _ => none
  match size? with
  | some (width, height) =>
    let image := Bitmap.ofFile data isSmooth
    let number ← modifyGet fun state =>
      (state.images.findIdx? image.isLike).elim (state.images.size, { state with images := state.images.push image }) (·, state)
    return some (.bitmap number width height)
  | none =>
    let .ok root := parse data | remark s!"{what} is neither PNG nor JPEG nor SVG"; return none
    return some (.drawing root path?)

end Svg
