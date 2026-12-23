import Pdf.Write
import Tests.PdfDrawing
import Tests.PdfDvi
import Tests.TexLive

/-! Command line helpers for looking at what the PDF code does. -/

open Pdf

def writeDvi (input output : String) (width height : Tex.Scaled) : IO Unit := do
  let files ← Tests.texLiveFiles
  let readTfm (name : String) : IO ByteArray := do
    let some tfm ← files.read s!"{name}.tfm" | throw (.userError s!"no metrics for {name}")
    return tfm
  let document ← Tests.readDvi (← IO.FS.readBinFile input) readTfm width height
  let start ← IO.monoNanosNow
  let { pdf, complaints, .. } ← Pdf.writeDocument files document
  for complaint in complaints do IO.eprintln complaint
  IO.FS.writeBinFile output pdf
  IO.println s!"{output}: {document.pages.size} pages, {document.fonts.size} fonts, {pdf.size} bytes in {((← IO.monoNanosNow) - start) / 1000} us"

def describe (drawing : Drawing) : String := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for command in drawing.commands do
    let kind := match command with
      | .save => "save" | .restore => "restore" | .clip .. => "clip" | .blend _ => "blend" | .fill .. => "fill"
      | .stroke .. => "stroke" | .glyph .. => "glyph" | .stamp .. => "stamp" | .text .. => "text" | .image .. => "image"
      | .beginGroup .. => "group" | .beginMask _ => "mask" | .endGroup => "endGroup"
    counts := counts.insert kind (counts.getD kind 0 + 1)
  let summary := counts.toArray.qsort (·.1 < ·.1) |>.map fun (kind, count) => s!"{kind} {count}"
  return s!"{drawing.width}x{drawing.height}: {", ".intercalate summary.toList}; {drawing.glyphs.size} glyphs, {drawing.images.size} images, {drawing.text.size} spans, {drawing.links.size} links"

def main (arguments : List String) : IO Unit := do
  match arguments with
  | ["write", input, output, width, height] =>
    writeDvi input output (width.toInt?.getD 0) (height.toInt?.getD 0)
  | "draw" :: input :: rest =>
    let data ← IO.FS.readBinFile input
    let start ← IO.monoNanosNow
    let reader ← IO.ofExcept (Reader.ofBytes data)
    IO.println s!"{input}: {reader.pages.size} pages, opened in {((← IO.monoNanosNow) - start) / 1000} us"
    let wanted := match rest with
      | _ :: pages@(_ :: _) => pages.filterMap String.toNat?
      | _ => List.range reader.pages.size
    let start ← IO.monoNanosNow
    let mut drawings := #[]
    for index in wanted do
      let drawing := reader.draw index
      if wanted.length < 6 then IO.println s!"  page {index}: {describe drawing}"
      drawings := drawings.push drawing
    IO.println s!"  drew {drawings.size} pages with {drawings.foldl (· + ·.commands.size) 0} commands in {((← IO.monoNanosNow) - start) / 1000} us"
    if let some output := rest.head? then IO.FS.writeBinFile output (Tests.drawingsToPdf drawings)
  | ["text", input, page] =>
    let reader ← IO.ofExcept (Reader.ofBytes (← IO.FS.readBinFile input))
    for span in (reader.draw (page.toNat?.getD 0)).text do
      IO.println s!"{span.place.e} {span.place.f} {span.width} {span.text}"
  | ["outline", input] =>
    let reader ← IO.ofExcept (Reader.ofBytes (← IO.FS.readBinFile input))
    for item in reader.outline do IO.println s!"{item.title} {repr item.target} {item.children.size}"
  | _ => IO.eprintln "usage: write DVI PDF WIDTH HEIGHT | draw PDF [OUT [PAGE...]] | text PDF PAGE | outline PDF"
