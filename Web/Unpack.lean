import Pdf.Picture
import Pdf.Serialize
import Web.Wire

/-! Unpacking large images. That can take a second, for which the page would stand still, so a second Lean does it beside the page. The page
sends it all that this takes, and gets back something that a browser makes an image of at once. -/

namespace Web

instance : Emit Pdf.Dict := ⟨fun dict => emitBytes (Pdf.Serialize.object (.dict dict) .empty)⟩
instance : Parse Pdf.Dict := ⟨do .ofOption ((Pdf.Syntax.object (← Parser.bytes) 0).toOption.map (·.1.toDict))⟩

/-- An image to unpack. -/
structure Unpacking where
  image : Pdf.Packed
  /-- As many of its pixels may become one. -/
  grain : Pdf.Grain
deriving Inhabited

instance : Emit Unpacking where
  emit unpacking out :=
    let { image := { dict, data, others, spaces, ink }, grain } := unpacking
    emit grain.across out |> emit grain.down |> emit dict |> emit data |> emit others |> emit spaces
      |> emit ink.red |> emit ink.green |> emit ink.blue

instance : Parse Unpacking where
  parse := do
    let grain : Pdf.Grain := { across := ← parse, down := ← parse }
    let (dict, data, others, spaces) := (← parse, ← parse, ← parse, ← parse)
    return { image := { dict, data, others, spaces, ink := { red := ← parse, green := ← parse, blue := ← parse } }, grain }

/-- Unpacks the image in some bytes that `Unpacking` was written to. If that cannot be done, there is no answer. Otherwise it starts with
a byte: 0 before the size of the image in pixels, how many of them the picture takes up, and its red, green, blue, and alpha, or 1 before
the size that an image should have and the JPEG file to make it of. -/
@[export typeproof_unpack]
def unpack (bytes : ByteArray) : IO ByteArray := do
  let some { image, grain } := Wire.decode (α := Unpacking) bytes | return .empty
  match image.unpack? grain with
  | none => return .empty
  | some (.pixels { width, height, data, extent }) =>
    return ByteArray.empty.push 0 |> emit width |> emit height |> emit extent |> emit data
  | some (.jpeg file width height) =>
    return ByteArray.empty.push 1 |> emit (Pdf.Picture.steps width grain.across) |> emit (Pdf.Picture.steps height grain.down) |> emit file

end Web
