import Pdf.Jpeg
import Pdf.Png
import Svg.Pixels

/-!
# Images

An image is a file that a PDF can take as it is, or what a filter has made. Filters need the pixels of both.
-/

namespace Svg

open Pdf (Png)
open Pdf.Syntax (byteAt)

/-- An image of a drawing. -/
structure Bitmap where
  /-- The file, if there is one. -/
  file? : Option ByteArray
  /-- Whether to show smooth steps between its pixels. -/
  isSmooth : Bool := true
  pixels : Thunk Pixels
deriving Inhabited

namespace Bitmap

/-- The pixels of a PNG image. -/
private def ofPng (image : Png) : Pixels :=
  let (colors, opacities) := image.takeApart image.samples
  let size := if image.depth == 16 then 2 else 1
  let sample (data : ByteArray) (index : Nat) : Float := (byteAt data (size * index)).toNat.toFloat / 255
  .make image.width image.height 0 fun index put =>
    let index := index.toNat
    let alpha := if opacities.isEmpty then 1 else sample opacities index
    match image.colors with
    | .gray => let gray := sample colors index * alpha; put gray gray gray alpha
    | .rgb =>
      let part (channel : Nat) : Float := sample colors (3 * index + channel) * alpha
      put (part 0) (part 1) (part 2) alpha
    | .palette entries =>
      let entry := 3 * (byteAt colors index).toNat
      let part (offset : Nat) : Float := (byteAt entries (entry + offset)).toNat.toFloat / 255 * alpha
      put (part 0) (part 1) (part 2) alpha

/-- The pixels of a JPEG image. Adobe's programs store inks the other way round. -/
private def ofJpeg (image : Pdf.Jpeg.Samples) (isTurned : Bool) : Pixels :=
  let { width, height, components, data } := image
  let sample (index : Nat) : Float := (byteAt data index).toNat.toFloat / 255
  .make width height 0 fun index put =>
    let place := components * index.toNat
    if components == 1 then let gray := sample place; put gray gray gray 1
    else if components == 4 then
      let ink (offset : Nat) : Float := if isTurned then sample (place + offset) else 1 - sample (place + offset)
      let black := ink 3
      put (ink 0 * black) (ink 1 * black) (ink 2 * black) 1
    else put (sample place) (sample (place + 1)) (sample (place + 2)) 1

private def read (file : ByteArray) : Pixels :=
  match Png.ofBytes file, Pdf.Jpeg.decode file with
  | .ok image, _ => ofPng image
  | _, .ok image => ofJpeg image ((Pdf.Jpeg.readHeader file).toOption.any (·.adobe.isSome))
  | _, _ => { width := 1, height := 1, isFlat := true, data := zeros 1 }

def ofFile (file : ByteArray) (isSmooth : Bool) : Bitmap := { file? := file, isSmooth, pixels := .mk fun _ => read file }

/-- Whether two images come from the same file and look the same. -/
def isLike (one other : Bitmap) : Bool := one.file?.isSome && one.file? == other.file? && one.isSmooth == other.isSmooth

end Bitmap

end Svg
