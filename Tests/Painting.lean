import Net.Base64
import Net.Http
import Pdf.Png
import Pdf.Reader
import Tests.Browser.Chrome
import Tests.PdfDrawing
import Tests.PdfPages
import Web.Painter

/-! Paints pages in Chrome as the viewer does, and compares them with what Poppler shows. -/

open Lean (fromJson?)
open Net Net.Http Web

namespace Tests

/-- Serves the shim, and a page on which `run` carries out commands. -/
def shim : Http.Handler := fun head => do
  match head.uri.path.toDecodedSegments with
  | #["run"] =>
    return .respond (.ofBytes "text/html" "<link rel=icon href='data:,'><script type=module>
      import { run } from './commands.js';
      window.run = async (encoded) => run(new Uint8Array(await (await fetch(encoded)).arrayBuffer()));
    </script>".toUTF8)
  | #[name] => return .respond (.ofBytes "text/javascript" (← IO.FS.readBinFile (System.FilePath.mk "shim" / name)))
  | _ => return .respond (.text "missing" .notFound)

def carryOut (chrome : Browser.Chrome) (commands : Array Command) : IO Unit := do
  let encoded := "data:;base64," ++ Net.Base64.encode (Command.encode commands)
  discard <| chrome.evaluate s!"run('{encoded}')"

/-- There are four pixels for each point. -/
def pixels (length : Float) : Nat := (4 * length).round.toUInt64.toNat

/-- Puts white paper behind what is on a canvas. -/
def paper (width height : Nat) : Array Draw := #[.setTransform {}, .blend "destination-over",
  .fillColor { red := 255, green := 255, blue := 255 }, .fillRect { x := 0, y := 0, width := width.toFloat, height := height.toFloat }]

/-- What the viewer shows of a page on white paper. -/
def paintedPicture (chrome : Browser.Chrome) (drawing : Pdf.Drawing) : IO ByteArray := do
  let (painter, load) := ({} : Painter).load drawing
  let (width, height) := (pixels drawing.width, pixels drawing.height)
  let canvas := NodeId.firstFree
  carryOut chrome (load ++ #[.createElement canvas "canvas", .insert NodeId.body canvas none,
    .draw canvas (painter.steps drawing width height ++ paper width height)])
  let url : String ← IO.ofExcept (fromJson? (← chrome.evaluate "document.querySelector('canvas').toDataURL()"))
  discard <| chrome.evaluate "document.querySelector('canvas').remove()"
  let some file := Net.Base64.decode? (url.splitOn ",").getLast! | throw (.userError "no picture of a canvas")
  let image ← IO.ofExcept (Pdf.Png.ofBytes file)
  return s!"P6 {image.width} {image.height} 255\n".toUTF8 ++ (image.takeApart image.samples).1

/-- How many reds, greens and blues are different when only a part of the page has been painted again. `old` is what the canvas showed
before. There is no number if all of it has been painted. The colours of a gradient are rounded anew on each layer. -/
def differentColors? (chrome : Browser.Chrome) (old new : Pdf.Drawing) : IO (Option Nat) := do
  let (width, height) := (pixels new.width, pixels new.height)
  let picture : Picture := { viewer := "viewer", edition := 0, page := 0, width, height }
  let (canvas, other) := (NodeId.firstFree, NodeId.firstFree + 1)
  let (painter, load) := ({} : Painter).load old
  let (painter, first) := painter.show_ canvas picture old
  let (painter, second) := painter.show_ canvas picture new
  let isPart := second.any fun
    | .draw _ steps => steps[0]? == some .save
    | _ => false
  unless isPart do return none
  let canvases : Array Command := #[canvas, other].flatMap fun node => #[.createElement node "canvas", .insert NodeId.body node none]
  carryOut chrome (load ++ canvases ++ first ++ second ++
    #[.draw canvas (paper width height), .draw other (painter.steps new width height ++ paper width height)])
  let count ← IO.ofExcept (fromJson? (← chrome.evaluate "(() => {
    const [one, other] = [...document.querySelectorAll('canvas')].map((canvas) => {
      canvas.remove();
      return canvas.getContext('2d').getImageData(0, 0, canvas.width, canvas.height).data;
    });
    return one.filter((value, index) => Math.abs(value - other[index]) > 1).length;
  })()"))
  return some count

/-- A page on which a few things have moved a little looks the same as if all of it had been painted. -/
def testParts (chrome : Browser.Chrome) : TestM Unit := do
  let (file, sheets) ← featureBook
  let reader ← IO.ofExcept (Pdf.Reader.ofBytes file)
  let mut parts := 0
  for h : index in [0:sheets.size] do
    let new := reader.draw index
    let painting := (Array.range new.commands.size).filter fun place => new.commands[place]?.any (·.paints)
    for round in [0:8] do
      let some start := painting[painting.size * round / 8]? | continue
      let old := { new with commands := new.commands.mapIdx fun place command =>
        if start ≤ place && place < start + 3 && command.paints then command.shift 1.3 0.7 else command }
      if let some count ← differentColors? chrome old new then
        parts := parts + 1
        check s!"a part of the page of {sheets[index].name} from {start} on" (count == 0) s!"{count} colours are different"
  check "most pages can be painted in parts" (parts * 2 > sheets.size * 8) s!"{parts} of {sheets.size * 8}"

/-- The edges of images fall further off in Chrome than Poppler's own, which are whole pixels. -/
def testPages (chrome : Browser.Chrome) : TestM Unit := do
  let (file, sheets) ← featureBook
  let reader ← IO.ofExcept (Pdf.Reader.ofBytes file)
  for h : index in [0:sheets.size] do
    let { name, allowance, .. } := sheets[index]
    checkPictures s!"the page of {name} looks like Poppler's" (← popplerPicture file index name)
      (← paintedPicture chrome (reader.draw index)) (min allowance 300)

end Tests

def main : IO UInt32 := do
  unless ← Tests.hasPoppler do return 0
  let server ← Http.listen (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  discard <| (Http.serve server Tests.shim (← IO.mkRef false)).toIO
  let page := s!"http://127.0.0.1:{(← server.getSockName).port}/run"
  let status ← Tests.runTests fun report =>
    Tests.Browser.Chrome.visiting page fun chrome => (do Tests.testPages chrome; Tests.testParts chrome) report
  IO.Process.exit status.toUInt8
