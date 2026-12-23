import Ps.Start
import Ps.Write

/-! Turning an EPS file into a PDF of one page. -/

namespace Ps

open Pdf (Object Rectangle)
open Pdf.Syntax (byteAt startsWith)

/-- The PostScript in a file. Some for Windows begin with a table of where it is and hold a preview besides. -/
def programIn (file : ByteArray) : ByteArray :=
  let little (position : Nat) : Nat :=
    (List.range 4).foldr (init := 0) fun index value => 256 * value + (byteAt file (position + index)).toNat
  if (file.extract 0 4).data == #[0xc5, 0xd0, 0xd3, 0xc6] then file.extract (little 4) (little 4 + little 8) else file

/-- The rectangle in the `%%BoundingBox` comment, which may stand at the end. Those of documents inside the file don't count. -/
partial def boundingBox? (program : ByteArray) : Option Rectangle :=
  go 0 0 none
where
  isLineEnd (byte : UInt8) : Bool := byte == 10 || byte == 13
  numbers (position stop : Nat) (found : Array Float) : Array Float :=
    if found.size == 4 || position ≥ stop then found
    else
      match Scanner.next program position with
      | (.number value, next) => numbers next stop (found.push value.asFloat)
      | _ => found
  go (position depth : Nat) (last : Option Rectangle) : Option Rectangle :=
    if position ≥ program.size then last
    else
      let stop := Pdf.Syntax.skipWhile (!isLineEnd ·) program position
      let next := Pdf.Syntax.skipWhile isLineEnd program stop
      if byteAt program position != 37 then go next depth last
      else if startsWith program position "%%BeginDocument" then go next (depth + 1) last
      else if startsWith program position "%%EndDocument" then go next (depth - 1) last
      else if depth == 0 && startsWith program position "%%BoundingBox:" then
        let found := numbers (position + 14) stop #[]
        match Rectangle.ofFloats? found with
        | some box => if last.isNone && !isAtEnd position stop then some box else go next depth (some box)
        | none => go next depth last
      else go next depth last
  isAtEnd (position stop : Nat) : Bool := Id.run do
    for index in [position:stop] do
      if startsWith program index "(atend)" then return true
    return false

/-- What a file really is if it is a PDF or a picture, and how its name should end. Some people only rename one to `.eps`. -/
def disguised? (file : ByteArray) : Option (String × String) :=
  if startsWith file 0 "%PDF-" then some ("a PDF", "pdf")
  else if file.extract 0 Pdf.Png.signature.size == Pdf.Png.signature then some ("a PNG", "png")
  else if byteAt file 0 == 0xff && byteAt file 1 == 0xd8 then some ("a JPEG", "jpg")
  else none

/-- Turns an EPS file into a PDF of one page, which is as large as the file's bounding box, or says why it cannot. The fonts
that the file only names are looked for with `read`, by the names of their files in TeX Live. A PDF stays as it is. -/
def convert (read : String → IO (Option ByteArray)) (file : ByteArray) : IO (Except String ByteArray) := do
  if let some (kind, ending) := disguised? file then
    return if ending == "pdf" then .ok file else .error s!"it is really {kind}, and its name should end in .{ending}"
  let program := programIn file
  let box := (boundingBox? program).getD usualBox
  if box.width ≤ 0 || box.height ≤ 0 then return .error "its bounding box is empty"
  let mut supplies : Supplies := {}
  for font in PrinterFont.mentioned program do supplies := (← (Need.outlines font).find read) supplies
  repeat
    match runOn program box supplies with
    | (.finished, s) => return .ok (s.write #[s.page.whole])
    | (.refused reason, _) => return .error reason
    | (.wants need, _) => supplies := (← need.find read) supplies
  return .error "it cannot be run"

end Ps
