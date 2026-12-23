import Pdf.Write
import Ps.WriteFonts

/-! Writing what a program has painted as a PDF file. -/

namespace Ps

open Pdf (Object Rectangle)
open Pdf.Write (BuildM reserve add addObject putObject)

/-- What a program has painted without a break. -/
structure Part where
  /-- The rectangle that it is in, in points. -/
  box : Rectangle
  /-- The operators that paint it, in units of the page's own. -/
  content : ByteArray

/-- All that a page has painted, as a part that is as large as the page. -/
def Page.whole (page : Page) : Part where
  box := { left := 0, low := 0, right := page.area.width / pageUnit, high := page.area.height / pageUnit }
  content := page.outermost.finish.out

/-- Takes what has been painted so far off the page, if any of that can be seen, with a rectangle in whole points around it. -/
def Machine.takeOff (s : Machine) : Option Part × Machine :=
  let { canvas, area, .. } := s.page
  if canvas.out.isEmpty then (none, s)
  else
    let part? : Option Part := do
      let { left, low, right, high } := (← canvas.ink).intersect area
      guard (left < right && low < high)
      let box : Rectangle := {
        left := (left / pageUnit).floor, low := (low / pageUnit).floor, right := (right / pageUnit).ceil, high := (high / pageUnit).ceil }
      return { box, content := canvas.finish.out }
    (part?, s.withPage fun page => { page with canvas := { places := canvas.places, unit := canvas.unit } })

/-- A way of mixing as PDF has it among what streams find by name. -/
private def Mixing.entries (mixing : Mixing) : Pdf.Dict :=
  let { fill, line, isShape, mode } := mixing
  ⟨#[("CA", Pdf.Embed.real line 4), ("ca", Pdf.Embed.real fill 4), ("AIS", .bool isShape), ("BM", .name mode)]⟩

/-- What content streams find by name, apart from fonts. -/
private def Resources.named (resources : Resources) : Pdf.Dict :=
  let lettered (letter : String) (values : Array Object) : Object :=
    .dict ⟨values.mapIdx fun index value => (s!"{letter}{index}", value)⟩
  let numbered (letter : String) (numbers : Array Nat) : Object := lettered letter (numbers.map (.ref · 0))
  let tinted (space : String) : Object := .array #[.name "Pattern", .name space]
  let entries : Array (String × Object) := #[
    ("XObject", numbered "Im" resources.images), ("Pattern", numbered "P" resources.patterns),
    ("Shading", numbered "Sh" resources.shadings), ("ExtGState", lettered "X" (resources.mixings.map (.dict ·.entries))),
    ("ColorSpace", if resources.patterns.isEmpty then .dict {} else
      .dict ⟨#[("PG", tinted "DeviceGray"), ("PR", tinted "DeviceRGB"), ("PC", tinted "DeviceCMYK")]⟩)]
  ⟨entries.filter fun (_, value) => !value.toDict.isEmpty⟩

/-- Writes a PDF that has a page for each part of what a machine has painted. -/
def Machine.write (s : Machine) (parts : Array Part) : ByteArray :=
  let { resources, .. } := s.page
  let act : BuildM Nat := do
    /- The objects of the page keep their numbers. -/
    for _ in resources.objects do discard reserve
    for object in resources.objects, number in [1:resources.objects.size + 1] do
      Pdf.Write.put number <| match object with
        | .stream dict data => Pdf.Embed.streamOf dict data
        | object => .plain (Pdf.Serialize.object object .empty)
    let fonts : Pdf.Dict := ⟨(← addFonts s).mapIdx fun index number => (s!"F{index}", .ref number 0)⟩
    putObject 1 (.dict (if fonts.isEmpty then resources.named else resources.named.insert "Font" (.dict fonts)))
    let numbers ← parts.mapM fun _ => reserve
    let (root, parents) ← Pdf.Write.pageTree numbers .empty
    for { box, content } in parts, number in numbers do
      let inPoints := s!"{1 / pageUnit} 0 0 {1 / pageUnit} 0 0 cm\n".toUTF8 ++ content
      let content ← add (Pdf.Builder.deflated .empty inPoints)
      let edges := #[box.left, box.low, box.right, box.high].map (Pdf.Embed.real · 3)
      putObject number (.dict ⟨#[("Type", .name "Page"), ("Parent", .ref (parents.getD number root) 0), ("MediaBox", .array edges),
        ("Resources", .ref 1 0), ("Contents", .ref content 0)]⟩)
    addObject (.dict ⟨#[("Type", .name "Catalog"), ("Pages", .ref root 0)]⟩)
  let (catalog, builder) := act.run {}
  builder.finish 1 5 true (Pdf.Serialize.items ⟨#[("Root", .ref catalog 0)]⟩ .empty)

end Ps
