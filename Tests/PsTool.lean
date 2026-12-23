import Dvips.Press
import Mf.Foundry
import Tests.PdfDvi
import Tests.TexLive

/-! `ps-tool convert in.eps out.pdf` turns an EPS file into a PDF, `ps-tool pages in.ps out.pdf` does the same for a whole document as
`dvips` writes them, `ps-tool dvi in.dvi out.pdf` for a DVI file with files in the folder of that, and
`ps-tool run in.ps` prints what a program prints and, if it fails, what was on the stack. The environment variable `FONTS` names a folder
with files for fonts that a program only names. -/

open Ps

def readFont (name : String) : IO (Option ByteArray) := do
  let some folder ← IO.getEnv "FONTS" | return none
  try return some (← IO.FS.readBinFile (System.FilePath.mk folder / name)) catch _ => return none

def explain (reason : String) (s : Machine) : IO Unit := do
  IO.eprintln reason
  for place in [0:min s.depth 8] do
    if let .ok text _ := (control.showFully operatorNames (s.operand place)).run s then
      IO.eprintln s!"  {(Pdf.Syntax.latin1 text).take 300}"
  for number in s.running do
    IO.eprintln s!"  in file {number} before byte {(s.files.getD number {}).position}"

/-- Where the pages of a document begin, by its comments. Those of documents inside the file don't count. -/
partial def pageStarts (program : ByteArray) : Array Nat := go 0 0 #[]
where
  isLineEnd (byte : UInt8) : Bool := byte == 10 || byte == 13
  go (position depth : Nat) (starts : Array Nat) : Array Nat :=
    if position ≥ program.size then starts
    else
      let stop := Pdf.Syntax.skipWhile (!isLineEnd ·) program position
      let next := Pdf.Syntax.skipWhile isLineEnd program stop
      if Pdf.Syntax.byteAt program position != 37 then go next depth starts
      else if Pdf.Syntax.startsWith program position "%%BeginDocument" then go next (depth + 1) starts
      else if Pdf.Syntax.startsWith program position "%%EndDocument" then go next (depth - 1) starts
      else if depth == 0 && Pdf.Syntax.startsWith program position "%%Page:" then go next depth (starts.push position)
      else go next depth starts

/-- Paints a page. Returns a PDF of it, and what went wrong. -/
def paintPage (prologue : Machine) (program : ByteArray) (supplies : Supplies) (work memory : Nat) : Except Need (ByteArray × Option String) :=
  let { area, .. } := prologue.page
  match (runProgram program).run (prologue.forPage (area.width / pageUnit) (area.height / pageUnit) supplies work memory) with
  | .ok (.wants need) _ => .error need
  | .ok (.refused reason) s => .ok (s.write #[s.page.whole], some reason)
  | .ok .finished s => .ok (s.write #[s.page.whole], none)
  | .error _ s => .ok (s.write #[s.page.whole], some "it cannot be run")

/-- Makes one PDF of some that have a page each. -/
def join (pages : Array ByteArray) (width height : Tex.Scaled) : ByteArray :=
  let images := pages.mapIdx fun index data => { object := index + 1, file := toString index, data }
  let pages := images.map fun { object, .. } => { width, height, marks := #[.image object 0 height width height] }
  (Pdf.write { fonts := #[], pages, extras := { images, objectCount := images.size } } {}).pdf

/-- Paints the pages of a document, and reports how long each part took. -/
def convertDocument (program : ByteArray) : IO (Except String ByteArray) := do
  let starts := pageStarts program
  let supplies ← IO.mkRef ({ files? := some {} } : Supplies)
  let studio : Studio := { read := readFont, supplies }
  let began ← IO.monoMsNow
  for font in PrinterFont.mentioned program do supplies.modify (← (Need.outlines font).find readFont)
  let (prologue, #[]) ← studio.runPrologue #[program.extract 0 (starts.getD 0 program.size)] | return .error "the prologue fails"
  let prepared ← IO.monoMsNow
  let programs := starts.mapIdx fun index start => program.extract start (starts.getD (index + 1) program.size)
  let pages ← studio.forPages (fun supplies work memory program => paintPage prologue program supplies work memory) (·.2 == some needsTooMuch) programs
  for (_, complaint?) in pages, index in [0:pages.size] do
    if let some complaint := complaint? then IO.eprintln s!"page {index + 1}: {complaint}"
  let painted ← IO.monoMsNow
  let { area, .. } := prologue.page
  let length (value : Float) : Tex.Scaled := Pdf.Measure.ofPoints (value / pageUnit)
  let pdf := join (pages.map (·.1)) (length area.width) (length area.height)
  let size := pdf.size
  IO.eprintln s!"{pages.size} pages, prologue {prepared - began} ms, pages {painted - prepared} ms, {size} bytes written in {(← IO.monoMsNow) - painted} ms"
  return .ok pdf

/-- Turns a DVI file into a PDF, with the files in its folder and those of TeX Live. -/
def convertDvi (input output : System.FilePath) : IO Unit := do
  let trees ← Tests.texLiveFiles
  let folder := input.parent.getD "."
  let foundry ← Mf.Foundry.new { trees with read := fun name => do
    match ← (IO.FS.readBinFile (folder / name)).toBaseIO with
    | .ok file => return some file
    | .error _ => trees.read name }
  let files := foundry.access
  let readTfm (name : String) : IO ByteArray := do
    let some tfm ← files.read s!"{name}.tfm" | throw (.userError s!"no metrics for {name}")
    return tfm
  let document ← Tests.readDvi (← IO.FS.readBinFile input) readTfm 0 0
  let began ← IO.monoMsNow
  let (order, document) ← Dvips.Order.ofDocument files { document with dviMagnification? := some 1000 }
  let prepared ← (← Pdf.Prepared.find files document).addBitmaps (foundry.bitmaps? 600 "" · · ·)
  let press ← Dvips.Press.new
  let found ← IO.monoMsNow
  let (printed, complaints) ← press.print files order prepared
  let done ← IO.monoMsNow
  let (again, _) ← press.print files order prepared
  let known ← IO.monoMsNow
  let { pdf, complaints := ofFonts, .. } := printed.write
  IO.FS.writeBinFile output pdf
  let written ← IO.monoMsNow
  for complaint in ofFonts ++ complaints do IO.eprintln complaint
  if again.write.pdf != pdf then IO.eprintln "the same document comes out different the next time"
  let images := printed.document.extras.images.size
  IO.eprintln s!"{document.pages.size} pages, files and fonts {found - began} ms, printing {done - found} ms, again {known - done} ms, {images} pictures, {pdf.size} bytes written in {written - known} ms"

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["convert", source, target] =>
    match ← convert readFont (← IO.FS.readBinFile source) with
    | .ok pdf =>
      IO.FS.writeBinFile target pdf
      return 0
    | .error reason =>
      IO.eprintln s!"{source}: {reason}"
      return 1
  | ["pages", source, target] =>
    match ← convertDocument (programIn (← IO.FS.readBinFile source)) with
    | .ok pdf =>
      IO.FS.writeBinFile target pdf
      return 0
    | .error reason =>
      IO.eprintln s!"{source}: {reason}"
      return 1
  | ["dvi", source, target] =>
    convertDvi source target
    return 0
  | ["run", source] =>
    let program := programIn (← IO.FS.readBinFile source)
    let outlines := PrinterFont.all.foldl (init := {}) fun outlines font => outlines.insert font.name none
    let (outcome, s) := runOn program ((boundingBox? program).getD usualBox) { outlines }
    (← IO.getStdout).write s.around.said
    if let .refused reason := outcome then explain reason s
    IO.eprintln s!"steps {mostWork - s.work}, memory {s.memory.used}, stack {s.depth}"
    return if outcome matches .finished then 0 else 1
  | _ =>
    IO.eprintln "usage: ps-tool convert in.eps out.pdf | ps-tool pages in.ps out.pdf | ps-tool dvi in.dvi out.pdf | ps-tool run in.ps"
    return 2
