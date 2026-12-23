import Tests.PdfFile
import Tests.PdfWords
import Tex.Engine.Run

/-! A document made by hand that uses all that macros can put into a PDF, written and then read back. -/

open Pdf Tests

/-- How wide each character of a font is at its size, as TeX has it. -/
abbrev Widths := Array Tex.Scaled

def widthsOf (files : Tex.FileAccess) (name : String) (size : Tex.Scaled) (expansion : Int := 0) : IO Widths := do
  let some tfm ← files.read s!"{name}.tfm" | throw (.userError s!"there is no {name}.tfm")
  let metrics ← IO.ofExcept (Font.Metrics.parse tfm)
  return metrics.characters.map fun character => character.elim 0 (·.width * size * (1000 + expansion) / 1048576000)

/-- Sets a line of text that starts at a place given in points. -/
def line (widths : Array Widths) (font : Nat) (text : String) (x y : Float) : Array Tex.Mark :=
  (text.foldl (init := (#[], points x)) fun (marks, x) letter =>
    (marks.push (.glyph font letter.toNat.toUInt8 x (points y)), x + widths[font]![letter.toNat]!)).1

def inner (widths : Array Widths) : Tex.Document := {
  fonts := #[{ name := "cmr10", size := 655360 }]
  pages := #[
    { width := points 50, height := points 50, marks := #[] },
    { width := points 100, height := points 60
      attributes := "/Group << /S /Transparency /I true /CS /DeviceRGB >>".toUTF8
      marks := #[.rule (points 10) (points 50) (points 80) (points 5)] ++ line widths 0 "inner" 20 30 }] }

def outer (widths : Array Widths) (picture photo innerPdf : ByteArray) : Tex.Document := {
  fonts := #[{ name := "cmr10", size := 655360 }, { name := "ptmr8r", size := 786432 },
    { name := "cmr10", size := 655360, expansion := 20 }, { name := "cmtt10", size := 655360 }, { name := "cmmi10", size := 655360 }]
  pages := #[
    { width := points 612, height := points 792, object := 10
      marks := line widths 0 "Hello" 72 100 ++ line widths 1 "Times" 72 120 ++ line widths 2 "Wide" 72 140
        ++ line widths 3 "Lost" 200 100 ++ #[
        .rule (points 72) (points 200) (points 144) (points 2),
        .literal (points 300) (points 300) "1 0 0 rg 0 0 20 10 re f 0 g".toUTF8,
        .pageLiteral "0 0 1 rg 10 20 30 40 re f 0 g".toUTF8,
        .glyph 0 65 (points 72) (points 160), .directLiteral "0 1 0 rg".toUTF8, .glyph 0 66 (points 82) (points 160),
        .directLiteral "0 g".toUTF8,
        .image 1 (points 72) (points 400) (points 100) (points 50), .image 2 (points 200) (points 400) (points 61) (points 43),
        .image 3 (points 300) (points 400) (points 200) (points 120), .form 4 (points 72) (points 500),
        .special (points 400) (points 500) "pdf:0.5 g 0 0 5 5 re f 0 g".toUTF8, .special 0 0 "color push gray 0".toUTF8]
      annotations := #[
        { object := 7, x := points 72, y := points 105, width := points 30, height := points 12
          attributes := "/Border[0 0 1]/C[0 1 1]".toUTF8
          action := some (.user "/Subtype/Link/A<</S/URI/URI(https://example.org/a\\(b\\))>>".toUTF8) },
        { object := 8, x := points 72, y := points 125, width := points 30, height := points 12
          action := some (.goto (.name "sec:one".toUTF8)) },
        { object := 9, x := points 72, y := points 145, width := points 30, height := points 12
          action := some (.goto (.number 3)) }] },
    { width := points 595, height := points 842, attributes := "/Rotate 90".toUTF8
      marks := line widths 0 "Second" 72 100 ++ line widths 4 "\x1e\x27" 172 100
      destinations := #[
        { target := .name "sec:one".toUTF8, x := points 72, y := points 90 },
        { target := .number 3, x := points 72, y := points 400, view := .fitH }] },
    { width := points 300, height := points 200, resources := "/ExtGState << /G0 5 0 R >>".toUTF8
      marks := #[.literal 0 (points 200) "q /G0 gs 1 0 0 rg 0 0 300 200 re f Q".toUTF8,
        .form 11 (points 20) (points 60), .image 12 (points 150) (points 60) (points 100) (points 60)]
      destinations := #[{ target := .name "<feff00e9>".toUTF8, x := 0, y := 0, view := .fit }] }]
  extras := {
    fontMap := #[.line "-cmtt10"]
    objectCount := 12
    objects := #[{ number := 5, content := "<< /ca 0.5 >>".toUTF8 },
      { number := 6, content := "some data".toUTF8, stream := some "/Kind /Test".toUTF8 }]
    images := #[{ object := 1, file := "picture.png", data := picture }, { object := 2, file := "photo.jpg", data := photo },
      { object := 3, file := "inner.pdf", data := innerPdf, page := .number 2, attributes := "/Group<</S/Transparency/I false>>".toUTF8 },
      { object := 12, file := "inner.pdf", data := innerPdf, page := .number 2, isImmediate := true }]
    forms := #[{ object := 4, depth := points 5, page := {
      width := points 40, height := points 25, marks := #[.rule 0 (points 25) (points 40) (points 25)] } },
      { object := 11, page := { width := points 100, height := points 60, marks := #[.image 3 0 (points 60) (points 100) (points 60)] } }]
    outlines := #[
      { action := .goto (.name "sec:one".toUTF8), count := 2, title := "One \\(open\\)".toUTF8 },
      { action := .goto (.page 2 "/Fit".toUTF8), title := "One, first".toUTF8 },
      { action := .goto (.number 3), title := "\\376\\377\\000\\351".toUTF8 },
      { action := .user "<</S/URI/URI(https://example.org)>>".toUTF8, count := -1, title := "Two".toUTF8 },
      { action := .goto (.name "<feff00e9>".toUTF8), title := "Two, folded away".toUTF8 }]
    openAction := some (.goto (.page 0 "/Fit".toUTF8))
    info := "/Title (A document made by hand) /Extra 6 0 R".toUTF8
    catalog := "/PageMode /UseOutlines".toUTF8
    glyphToUnicode := #[("phi", "03C6"), ("phi1", "03D5"), ("tfm:cmmi10/phi", "03D5"), ("tfm:cmmi10/phi1", "03C6")]
    generateToUnicode := true } }

def isNear (a b : Float) : Bool := (a - b).abs < 0.002

def isRectangle (path : Path) (left top right bottom : Float) : Bool :=
  let box := path.bounds
  isNear box.left left && isNear box.low top && isNear box.right right && isNear box.high bottom

/-- Where a page paints rectangles, and in what colour. -/
def rectangles (drawing : Drawing) : Array (Path × Color) := drawing.commands.filterMap fun command =>
  match command with
  | .fill path _ (.solid color) => some (path, color)
  | _ => none

def places (drawing : Drawing) : Array Matrix := drawing.commands.filterMap fun command =>
  match command with
  | .glyph _ place _ => some place
  | _ => none

def testFirstPage (page : Drawing) (source : Tex.Page) (photo : ByteArray) : TestM Unit := do
  check "the first page keeps its size" (page.width == 612 && page.height == 792)
  let texts := page.text.map (·.text)
  check "text is found" (["Hello", "Times", "Wide", "inner"].all fun word => texts.any fun text => (text.splitOn word).length > 1)
    s!"{texts}"
  let glyphs := places page
  let marks := source.marks.filterMap fun mark => match mark with
    | .glyph font _ x y => some (font, Float.ofInt x * 25 / 1644544, Float.ofInt y * 25 / 1644544)
    | _ => none
  let (lost, marks) := marks.partition fun (font, _) => font == 3
  let letters : Array TextSpan := page.commands.filterMap fun command => match command with
    | .text span _ _ => some span
    | _ => none
  check "letters without outlines are still shown" (letters.map (·.text) == #["L", "o", "s", "t"]) s!"{repr letters}"
  for (_, x, y) in lost, { width, place, .. } in letters do
    check "letters without outlines stand where TeX put them, as wide as it takes them to be"
      ((width - 0.525).abs < 1e-3 && (place.e - x).abs < 0.008 && isNear place.f y) s!"{repr place} should be at {x}, {y}"
  for (font, x, y) in marks, { a, d, e, f, .. } in glyphs do
    let size := if font == 1 then 11.9552 else 9.9626
    let stretch := if font == 2 then 1.02 else 1
    check "a glyph stands where TeX put it, at its size"
      ((a - size * stretch).abs < 1e-3 && (d + size).abs < 1e-3 && (e - x).abs < 0.008 && isNear f y)
      s!"{e}, {f} at {a} x {d} should be {x}, {y} at {size}"
  let colors := page.commands.filterMap fun command => match command with
    | .glyph _ _ (.solid color) => some color
    | _ => none
  check "a literal inside text changes its colour" (colors.getD 14 {} == {} && colors.getD 15 {} == { green := 1 })
  let boxes := rectangles page
  let has (left top right bottom : Float) (color : Color) : Bool :=
    boxes.any fun (path, ink) => ink == color && isRectangle path left top right bottom
  check "a rule is where it was put" (has 72 198 216 200 {})
  check "a literal has its origin at the current point" (has 300 290 320 300 { red := 1 })
  check "a page literal leaves the origin where the literal before it had it" (has 310 240 340 280 { blue := 1 })
  check "a special that starts with pdf: is a literal" (has 400 495 405 500 { red := 0.5, green := 0.5, blue := 0.5 })
  check "a form hangs by its reference point" (has 72 480 112 505 {}) s!"{repr (boxes.map fun (path, _) => path.bounds)}"
  check "a page of another PDF is scaled to the size asked for" (has 320 370 480 380 {})
  let images := page.commands.filterMap fun command => match command with
    | .image index place _ => some (index, place)
    | _ => none
  let isPlaced (index : Nat) (width height left top : Float) : Bool :=
    let { a, d, e, f, .. } := (images.getD index default).2
    isNear a width && isNear d height && isNear e left && isNear f top
  check "images are where they were put" (images.size == 2 && isPlaced 0 100 50 72 350 && isPlaced 1 61 43 200 357) s!"{repr images}"
  check "images are what they were" <| match page.images.map (·.data) with
    | #[ImageData.rgba pixels, ImageData.jpeg file] => pixels == ⟨#[255, 0, 0, 255]⟩ && file == photo
    | _ => false
  let links := page.links.map (·.target)
  check "links lead where they should" (links.size == 3 && links[0]! == .uri "https://example.org/a(b)"
    && links[1]! == .page 1 (some 72) && links[2]! == .page 1 (some 0)) s!"{repr links}"
  let first := page.links.getD 0 { x := 0, y := 0, width := 0, height := 0, target := .uri "" }
  check "a link covers its box" (isNear first.x 72 && isNear first.y 93 && isNear first.width 30 && isNear first.height 12)
  let borders := page.commands.filter fun command => match command with
    | .stroke _ pen (.solid color) => pen.width == 1 && color == { green := 1, blue := 1 }
    | _ => false
  check "a link has the border it asked for" (borders.size == 1)

def testOutline (items : Array OutlineItem) : TestM Unit := do
  let summary := items.map fun item => (item.title, item.target, item.isOpen, item.children.map fun child => (child.title, child.target))
  check "the outline is what macros asked for" (summary == #[
    ("One (open)", some (.page 1 (some 72)), true, #[("One, first", some (.page 2 none)), ("é", some (.page 1 (some 0)))]),
    ("Two", some (.uri "https://example.org"), false, #[("Two, folded away", some (.page 2 none))])]) s!"{repr summary}"

/-- What Poppler finds in the file, on machines that have it. -/
def testWithPoppler (pdf : ByteArray) : TestM Unit := do
  if (← IO.Process.output { cmd := "which", args := #["pdfinfo"] }).exitCode != 0 then return
  IO.FS.withTempDir fun directory => do
    IO.FS.writeBinFile (directory / "ours.pdf") pdf
    let info ← run "pdfinfo" #["ours.pdf"] directory
    check "Poppler finds the title and all pages" ((info.splitOn "A document made by hand").length == 2 && (info.splitOn "Pages:           3").length == 2) info
    let text ← run "pdftotext" #["-l", "1", "ours.pdf", "-"] directory
    check "Poppler finds the text" (["Hello", "Times", "Wide", "inner"].all fun word => (text.splitOn word).length == 2) text

/-- An included page has to blend as it does by itself, and in the colours of a screen. -/
def testGroups (pdf : ByteArray) : TestM Unit := do
  let file ← IO.ofExcept (File.ofBytes pdf)
  let form := (file.object 3).toDict
  let page := (file.pages.getD 0 default).dict
  for (name, dict) in [("the form of an included page", form), ("the page that it is on", page)] do
    let groups := dict.entries.filter (·.1 == "Group")
    let group := (file.get dict "Group").toDict
    check s!"{name} has the group of the included page, and no other"
      (groups.size == 1 && (group.get "I").isTrue && (group.get "CS").toName? == some "DeviceRGB")
  for (index, what) in [(1, "without included pages"), (2, "with one in a form and one that is there at once")] do
    check s!"a page {what} is no group" (!(file.pages.getD index default).dict.contains "Group")

/-- What is on each page of some documents, and the group that pdfTeX makes of the page. Images 1 to 3 are included pages in
different groups, 4 and 5 are partly clear pictures, the latter read after the second page, and 6 is a form with image 3. The number
says after how many pages `\immediate` puts the form into the PDF, if it does. -/
def groupedPages : Array (Option Nat × Array (Array Nat × Option String)) := #[
  (none, #[(#[1, 2, 4], "DeviceGray"), (#[2], "CalRGB"), (#[2, 3], "CalRGB"), (#[3], none), (#[4], "DeviceRGB"), (#[1], "DeviceGray"),
    (#[2, 1], "CalRGB")]),
  (none, #[(#[4, 2], "DeviceCMYK"), (#[2], "DeviceGray"), (#[5], "DeviceGray"), (#[2, 1], "DeviceGray"), (#[6], none), (#[3], "CalRGB"),
    (#[1], none), (#[4], "DeviceCMYK")]),
  (none, #[(#[1], "DeviceGray"), (#[1, 6], "DeviceGray"), (#[5], "DeviceRGB")]),
  (some 1, #[(#[1], "DeviceGray"), (#[1, 6], "DeviceGray"), (#[5], "DeviceGray")])]

def testLaterGroups (files : Tex.FileAccess) (clear : ByteArray) : TestM Unit := do
  let figure (object : Nat) (space : String) : IO Tex.PdfTex.Image := do
    let attributes := s!"/Group << /S /Transparency /CS /{space} >>".toUTF8
    let { pdf := data, .. } ← writeDocument files { fonts := #[], pages := #[{ width := points 9, height := points 9, marks := #[], attributes }] }
    return { object, file := space, data }
  let images := #[← figure 1 "DeviceGray", ← figure 2 "DeviceCMYK", ← figure 3 "CalRGB",
    { object := 4, file := "clear.png", data := clear }, { object := 5, file := "clear.png", data := clear, pagesBefore := 2 }]
  let page (objects : Array Nat) : Tex.Page :=
    let marks := objects.map fun object => if object == 6 then .form object 0 (points 9) else .image object 0 (points 9) (points 9) (points 9)
    { width := points 9, height := points 9, marks }
  for (pagesBefore?, pages) in groupedPages do
    let { pdf, .. } ← writeDocument files { fonts := #[], pages := pages.map (page ·.1), extras := {
      images, objectCount := 6, forms := #[{ object := 6, page := page #[3], pagesBefore? }] } }
    let file ← IO.ofExcept (File.ofBytes pdf)
    let found := file.pages.map fun page => ((file.get page.dict "Group").toDict.get "CS").toName?
    check s!"pages with the figures {pages.map (·.1)} have the right groups" (found == pages.map (·.2)) s!"{found}"

/-- The log of a job that starts without a format and has only the given files, of which `text.tex` is the document. -/
def logOf (sources : List (String × ByteArray)) : IO String := do
  let log ← IO.mkRef ByteArray.empty
  let job : Tex.Engine.Job := {
    config := { initex := true }
    files := {
      read := fun name => return sources.lookup name
      write := fun name bytes => if name == "text.log" then log.set bytes else return }
    terminal := { write := fun _ => return, readLine := return none }
    firstLine? := some "*text.tex".toUTF8 }
  discard job.run
  return String.fromUTF8! (← log.get)

/-- How the log of TeX Live's `pdftex` names the files that `testInclusionWarnings` includes. -/
def includedFiles : String := " <./gray.pdf

pdfTeX warning: pdftex (file ./gray.pdf): PDF inclusion: multiple pdfs with pag
e group included in a single page
>

pdfTeX warning: pdftex (file ./late.pdf): PDF inclusion: found PDF version <1.6
>, but at most version <1.4> allowed
[1 <./late.pdf> <./gray.pdf

pdfTeX warning: pdftex (file ./gray.pdf): PDF inclusion: multiple pdfs with pag
e group included in a single page
>] [2 <./clear.png>] <./gray.pdf> <./ink.pdf

pdfTeX warning: pdftex (file ./ink.pdf): PDF inclusion: multiple pdfs with page
 group included in a single page
> [3 <./late.pdf> <./ink.pdf>]
!pdfTeX error: pdftex (file ./late.pdf): PDF inclusion: found PDF version <1.6>
, but at most version <1.4> allowed
"

/-- pdfTeX warns about PDFs of a later version than the output, and about included pages with a transparency group that no page
or form becomes the group of. Macros can turn off both. -/
def testInclusionWarnings (files : Tex.FileAccess) (clear : ByteArray) : TestM Unit := do
  let figure (minorVersion : Nat) (space : String) : IO ByteArray := do
    let attributes := s!"/Group << /S /Transparency /CS /{space} >>".toUTF8
    let page : Tex.Page := { width := points 9, height := points 9, marks := #[], attributes }
    return (← writeDocument files { fonts := #[], pages := #[page], extras := { minorVersion } }).pdf
  let text := "\\catcode`\\{=1 \\catcode`\\}=2 \\catcode`\\#=6 \\pdfoutput=1 \\pdfminorversion=4 \\batchmode
\\def\\add#1{\\pdfximage{#1}\\pdfrefximage\\pdflastximage}
\\immediate\\write-1{}
\\immediate\\pdfximage{gray.pdf}
\\count0=1 \\shipout\\vbox{\\add{late.pdf}\\add{gray.pdf}}
\\count0=2 \\shipout\\vbox{\\add{clear.png}}
\\immediate\\pdfximage{gray.pdf} \\immediate\\pdfximage{ink.pdf}
\\pdfinclusionerrorlevel=-1 \\pdfsuppresswarningpagegroup=1
\\count0=3 \\shipout\\vbox{\\add{late.pdf}\\add{ink.pdf}}
\\pdfinclusionerrorlevel=1 \\pdfximage{late.pdf}
\\end"
  let log ← logOf [("text.tex", text.toUTF8), ("gray.pdf", ← figure 4 "DeviceGray"), ("ink.pdf", ← figure 4 "DeviceCMYK"),
    ("late.pdf", ← figure 6 "DeviceRGB"), ("clear.png", clear)]
  check "the log has pdfTeX's warnings about included PDFs" (log.contains includedFiles) log

/-- A PNG of one pixel, by the bits of a sample, the kind of its colors, the samples, and more chunks. -/
def pixel (depth kind : UInt8) (color : ByteArray) (extras : List (String × ByteArray) := []) : ByteArray :=
  let header := ⟨#[0, 0, 0, 1, 0, 0, 0, 1, depth, kind, 0, 0, 0]⟩
  let chunks := [("IHDR", header)] ++ extras ++ [("IDAT", compress (⟨#[0]⟩ ++ color)), ("IEND", .empty)]
  chunks.foldl (init := Png.signature) fun out (type, data) => Builder.bigEndian data.size 4 out ++ type.toUTF8 ++ data ++ ⟨#[0, 0, 0, 0]⟩

/-- pdfTeX says in its log which PNGs it copies without unpacking them. Those of 16 bits have to wait for PDF 1.5. -/
def testCopiedPictures : TestM Unit := do
  let gray (extras := []) (depth : UInt8 := 8) := pixel depth 0 ⟨#[1, 2].extract 0 (depth / 8).toNat⟩ extras
  let rgb (extras := []) := pixel 8 2 ⟨#[1, 2, 3]⟩ extras
  let gamma (value : Nat) := [("gAMA", Builder.bigEndian value 4 .empty)]
  let profile := [("iCCP", "sRGB\x00\x00".toUTF8 ++ compress "                RGB ".toUTF8)]
  let pictures (minorVersion : Nat) : List (String × ByteArray × Bool) := [
    ("gray", gray, true), ("rgb", rgb, true), ("deep", gray (depth := 16), minorVersion > 4),
    ("clear", pixel 8 6 ⟨#[1, 2, 3, 4]⟩, false), ("palette", pixel 8 3 ⟨#[0]⟩ [("PLTE", ⟨#[1, 2, 3]⟩)], false),
    ("comment", rgb [("tEXt", "a\x00b".toUTF8)], true),
    ("linear", rgb (gamma 100000), true), ("screen", rgb (gamma 45455), false), ("standard", rgb [("sRGB", ⟨#[0]⟩)], false),
    ("profile", rgb profile, false), ("misfit", gray profile, true)]
  for minorVersion in [4, 5] do
    let pictures := pictures minorVersion
    let add := pictures.map fun (name, _) => s!"\\immediate\\pdfximage\{{name}.png}\n"
    let text := s!"\\catcode`\\\{=1 \\catcode`\\}=2 \\pdfoutput=1 \\pdfminorversion={minorVersion} \\batchmode\n{String.join add}
\\pdfimageapplygamma=1 \\immediate\\pdfximage\{rgb.png}\\end"
    let log ← logOf (("text.tex", text.toUTF8) :: pictures.map fun (name, data, _) => (name ++ ".png", data))
    let expected := pictures.map fun (name, _, isCopied) => s!" <./{name}.png{if isCopied then " (PNG copy)" else ""}>"
    check s!"the log of a PDF 1.{minorVersion} says which PNGs are copied"
      ((log.replace "\n" "").contains (String.join expected ++ " <./rgb.png>")) log

/-- An engine that stays keeps what it had to make of pictures for one PDF, and takes it for the next one if their files are the same. -/
def testKeptPictures : TestM Unit := do
  let clear (opacity : UInt8) := pixel 8 6 ⟨#[1, 2, 3, opacity]⟩
  let write (pictures : List ByteArray) (known : Embed.MadePictures := {}) : Written :=
    let images := pictures.toArray.mapIdx fun index data => { object := index + 1, file := "picture.png", data }
    Pdf.write (known := known) { fonts := #[], pages := #[{ width := points 9, height := points 9, marks := #[] }]
                                 extras := { images, objectCount := images.size } }
  let { made, .. } := write [clear 1, clear 2]
  for (name, pictures, count) in [("the same", [clear 1, clear 2], 2), ("fewer", [clear 2], 1), ("changed", [clear 3, clear 2], 2),
      ("equal", [clear 1, clear 1], 1), ("opaque", [pixel 8 2 ⟨#[1, 2, 3]⟩], 0)] do
    let next := write pictures made
    check s!"a PDF with {name} pictures is the same after another one" (next.pdf == (write pictures).pdf)
    check s!"from a PDF with {name} pictures, {count} are kept" (next.made.size == count) s!"{next.made.size}"
  let swapped := made.map fun _ (file, _) => (file, (made.toList.find? (·.2.1 != file)).elim default (·.2.2))
  check "pictures are not made again" ((write [clear 1, clear 2] swapped).pdf == (write [clear 2, clear 1]).pdf)
  let others := made.map fun _ (_, picture) => (clear 3, picture)
  check "a file with the hash of another one is not taken for it" ((write [clear 1] others).pdf == (write [clear 1]).pdf)
  for (limit, count) in [(8, 2), (7, 1), (3, 0)] do
    let (kept, size) := made.within limit
    check s!"{count} pictures of 4 bytes fit into {limit}" (kept.size == count && size == 4 * count) s!"{kept.size} with {size} bytes"

/-- pdfTeX shows at most 65 bytes of a special that a PDF has no use for. -/
def testIgnoredSpecials : TestM Unit := do
  let special (count : Nat) := s!"ps: {String.ofList (List.replicate count 'x')}"
  let text := s!"\\catcode`\\\{=1 \\catcode`\\}=2 \\pdfoutput=1 \\batchmode
\\shipout\\hbox\{\\special\{{special 61}}}\\shipout\\hbox\{\\special\{{special 62}}}\\end"
  let log ← logOf [("text.tex", text.toUTF8)]
  for shown in [special 61, special 61 ++ "..."] do
    check s!"the log has {shown.length} characters for a special" (log.contains s!"Non-PDF special ignored!\n<special> {shown}\n]") log

/-- With `\pdfcompresslevel` at 0, one can read in the file what a page, a form or an object consists of. -/
def testCompression (files : Tex.FileAccess) : TestM Unit := do
  let content (name : String) := (String.join (List.replicate 20 s!"/{name} gs ")).toUTF8
  let page (name : String) (compress : Bool) : Tex.Page :=
    { width := points 9, height := points 9, marks := #[.literal 0 0 (content name)], compress }
  let object (number : Nat) (name : String) (compress : Bool) : Tex.PdfTex.RawObject :=
    { number, content := content name, stream := some .empty, compress }
  let { pdf, .. } ← writeDocument files { fonts := #[], pages := #[page "Page" false, page "SmallPage" true], extras := {
    objectCount := 4
    forms := #[{ object := 1, page := page "Form" false }, { object := 2, page := page "SmallForm" true }]
    objects := #[object 3 "Object" false, object 4 "SmallObject" true] } }
  for name in ["Page", "Form", "Object"] do
    check s!"{name} stays readable" (find? pdf s!"/{name} gs /{name} gs" 0).isSome
    check s!"Small{name} gets compressed" (find? pdf s!"/Small{name} gs /Small{name} gs" 0).isNone

/-- Rules that are at most a point thick are lines, and those without an extent are not there, as in the files of pdfTeX. -/
def testRules (files : Tex.FileAccess) : TestM Unit := do
  let cases : List (Float × Float × String) := [
    (10, 0.4, "q []0 d 0 J 0.4 w 20 20.2 m 30 20.2 l S Q"), (0.4, 10, "q []0 d 0 J 0.4 w 20.2 20 m 20.2 30 l S Q"),
    (0.4, 0.5, "q []0 d 0 J 0.5 w 20 20.25 m 20.4 20.25 l S Q"), (10, 1, "q []0 d 0 J 1 w 20 20.5 m 30 20.5 l S Q"),
    (10, 1.01, "20 20 10 1.01 re f"), (1.01, 10, "20 20 1.01 10 re f"), (0, 10, ""), (10, 0, "")]
  for (width, height, expected) in cases do
    let page : Tex.Page := { width := points 50, height := points 50, compress := false
                             marks := #[.rule (points 20) (points 30) (points width) (points height)] }
    let { pdf, .. } ← writeDocument files { fonts := #[], pages := #[page] }
    let file ← IO.ofExcept (File.ofBytes pdf)
    let content := (Syntax.latin1 (file.streamData ((file.pages.getD 0 default).dict.get "Contents"))).trimAscii.copy
    check s!"a rule of {width} by {height} is drawn as pdfTeX does" (content == expected) content

/-- Pictures and included pages are stretched as in the files of pdfTeX, also where a length is half-way between two results. -/
def testStretching (files : Tex.FileAccess) (picture : ByteArray) : TestM Unit := do
  let { pdf := figure, .. } ← writeDocument files { fonts := #[], pages := #[{ width := 8090828, height := 5096705, marks := #[] }] }
  let images := #[{ object := 1, file := "picture.png", data := picture }, { object := 2, file := "figure.pdf", data := figure }]
  let cases : List (Nat × Int × Int × String) := [
    (1, 51392, 36233036, "q 0.7813 0 0 550.8067 20 20 cm /Im1 Do Q"), (1, -51392, 51392, "q -0.7813 0 0 0.7813 20 20 cm /Im1 Do Q"),
    (2, 36233036, 51392, "q 4.478285 0 0 0.010083 20 20 cm /Im2 Do Q"), (2, 8090828, 5096705, "q 1 0 0 1 20 20 cm /Im2 Do Q")]
  for (object, width, height, expected) in cases do
    let page : Tex.Page := { width := points 50, height := points 50, compress := false
                             marks := #[.image object (points 20) (points 30) width height] }
    let { pdf, .. } ← writeDocument files { fonts := #[], pages := #[page], extras := { images, objectCount := 2 } }
    let file ← IO.ofExcept (File.ofBytes pdf)
    let content := (Syntax.latin1 (file.streamData ((file.pages.getD 0 default).dict.get "Contents"))).trimAscii.copy
    check s!"image {object} is stretched to {width} by {height} as pdfTeX does it" (content == expected) content

def testVersions (files : Tex.FileAccess) (document : Tex.Document) : TestM Unit := do
  for (majorVersion, minorVersion, objectCompressLevel, isPacked) in [(1, 4, 2, false), (1, 5, 0, false), (1, 7, 2, true), (2, 0, 2, true)] do
    let document := { document with extras := { document.extras with majorVersion, minorVersion, objectCompressLevel } }
    let { pdf, .. } ← writeDocument files document
    let name := s!"PDF {majorVersion}.{minorVersion} with level {objectCompressLevel}"
    check s!"{name} has its version" (Syntax.startsWith pdf 0 s!"%PDF-{majorVersion}.{minorVersion}\n")
    check s!"{name} has object streams if it can" ((find? pdf "/ObjStm" 0).isSome == isPacked)
    match Reader.ofBytes pdf with
    | .ok reader =>
      check s!"{name} can be read" (reader.pages.size == 3 && ((reader.draw 0).text.map (·.text)).contains "Hello")
    | .error message => check s!"{name} can be read" false message

/-- What copied text has for glyphs, in hexadecimal. pdfTeX has the same. -/
def testCopiedText : TestM Unit := do
  let explained := .ofList [("f", "0066"), ("i", "0069"), ("f_i", "FB01"), ("sum", "2211 FE01"), ("f.alt", "0192"), ("tfm:own/i", "0131"),
    ("Digamma", "1D7CB"), ("bell", "7"), ("pair", "1D7CB 41"), ("gone", "")]
  for (font, glyph, expected) in [("cmr10", "f_i", "00660069"), ("own", "f_i", "00660131"), ("cmr10", "f.alt", "0066"), ("cmr10", "f_unknown", "0066"),
      ("cmr10", "sum", "2211FE01"), ("cmr10", "sum.1", "2211FE01"), ("own", "i.1", "0131"), ("cmr10", "uni03B103B2", "03B103B2"), ("cmr10", "u1D44E", "D835DC4E"), ("cmr10", "f_uniD800", "0066"), ("cmr10", "a11", ""), ("cmr10", ".notdef", ""),
      ("cmr10", "Digamma", "D835DFCB"), ("cmr10", "bell", "0007"), ("cmr10", "pair", "1D7CB41"), ("cmr10", "gone", "")] do
    let text := Write.textOf explained font glyph
    check s!"{glyph} of {font} gives the right text" (text == expected) s!"{text} instead of {expected}"

/-- Between words there are spaces that don't show. They come from the font itself only in the first size of one that has a
space, and otherwise from one that is stretched like the word before. -/
def testHiddenSpaces (files : Tex.FileAccess) : TestM Unit := do
  let fonts : Array Tex.FontUse := #[("ptmr8r", 10, 0), ("ptmr8r", 10, 20), ("ptmr8r", 20, 0), ("cmr10", 10, -20)].map
    fun (name, size, expansion) => { name, size := points size, expansion, shortGap? := some (points 1) }
  let letters := (#[(0, 0), (0, 8), (1, 16), (0, 24.1), (2, 32.1), (3, 45.1), (3, 53.5)] : Array (Nat × Float)).map
    fun (font, x) => .glyph font 110 (points x) (points 40)
  let { pdf, .. } ← writeDocument files
    { fonts, pages := #[{ width := points 400, height := points 50, marks := #[.hiddenSpaces true] ++ letters }] }
  let spans := ((← IO.ofExcept (Reader.ofBytes pdf)).draw 0).text.map fun span => (span.text, (span.width * span.place.a * 100).round)
  check "spaces between words come from the right font" 
    (spans == #[("n n", 1300), (" ", 332), ("n", 510), (" n", 800), (" ", 332), ("n", 1000), (" ", 332), ("n", 544), (" ", 325), ("n", 544)]) s!"{spans}"

/-- All sizes of a font have one name in the PDF, which macros can use for text of their own. -/
def testFontNames (files : Tex.FileAccess) : TestM Unit := do
  let start := "\\catcode`\\{=1 \\catcode`\\}=2 \\pdfoutput=1 \\pdfcompresslevel=0 \\batchmode\n"
  let text := start ++ "\\font\\small=cmtt10 at 5pt \\font\\other=cmr10 \\font\\large=cmtt10 at 20pt
\\shipout\\hbox{\\large a\\other b}\\shipout\\hbox{\\small c\\pdfliteral{[/F\\pdffontname\\small/F\\pdffontname\\other]}}\\end"
  let output ← IO.mkRef ByteArray.empty
  let job : Tex.Engine.Job := {
    config := { initex := true }
    files := {
      read := fun name => if name == "text.tex" then return some text.toUTF8 else files.read name
      write := fun name bytes => if name == "text.pdf" then output.set bytes else return }
    terminal := { write := fun _ => return, readLine := return none }
    firstLine? := some "*text.tex".toUTF8
    writePdf? := some fun document => return ((← writeDocument files document).pdf, #[]) }
  discard job.run
  let pdf ← output.get
  for part in ["/F3 19.9253 Tf", "/F2 9.9626 Tf", "/F3 4.9813 Tf", "[/F3/F2]"] do
    check s!"a job with three fonts writes {part}" (find? pdf part 0).isSome
  let given (name : String) : IO (String × ByteArray) := return (name, (← files.read name).getD .empty)
  let log ← logOf [("text.tex", (start ++ "\\font\\virtual=ptmr7t \\message{\\pdffontname\\virtual}\\end").toUTF8),
    ← given "ptmr7t.tfm", ← given "ptmr7t.vf"]
  check "a virtual font has no name in the PDF" (log.contains "! pdfTeX error (font): command cannot be used with virtual font.") log

/-- Two encodings of one font share its outlines. -/
def testSharedOutlines (files : Tex.FileAccess) : TestM Unit := do
  let { pdf, .. } ← writeDocument files {
    fonts := #["ec-lmr10", "ts1-lmr10"].map ({ name := ·, size := points 10 })
    pages := #[{ width := points 50, height := points 50, marks := #[.glyph 0 65 (points 10) (points 40), .glyph 1 191 (points 20) (points 40)] }] }
  let file ← IO.ofExcept (File.ofBytes pdf)
  let resources := (file.get (file.pages.getD 0 default).dict "Resources").toDict
  let descriptors := (file.get resources "Font").toDict.entries.map fun (_, font) =>
    if let .ref number _ := (file.resolve font).toDict.get "FontDescriptor" then number else 0
  let glyphs := match (file.object (descriptors.getD 0 0)).toDict.get "CharSet" with
    | .string names => Syntax.latin1 names
    | _ => ""
  check "two encodings of one font have a common descriptor, with the glyphs of both"
    (descriptors.size == 2 && descriptors[0]! == descriptors[1]! && glyphs == "/A/Euro") s!"{descriptors} {glyphs}"
  let drawing := (← IO.ofExcept (Reader.ofBytes pdf)).draw 0
  check "each encoding still selects its own glyph" (drawing.text.map (·.text) == #["A ", "€"] && drawing.glyphs.size == 2) s!"{drawing.text.map (·.text)}"

/-- Figures share their outlines with each other and with the document, but only if these are the same. -/
def testIncludedFonts (files : Tex.FileAccess) : TestM Unit := do
  let withFont (source : String) (change : Font.Type1 → Font.Type1) : IO Tex.FileAccess := do
    let some program ← files.read source | throw (.userError s!"there is no {source}")
    let data := (change (← IO.ofExcept (Font.Type1.parse program))).write.data
    return { files with read := fun name => if name == "cmr10.pfb" then return some data else files.read name }
  let others ← withFont "cmr12.pfb" ({ · with name := "CMR10" })
  let lacking ← withFont "cmr10.pfb" fun font => { font with glyphs := font.glyphs.filter (·.1 != "g") }
  let write (files : Tex.FileAccess) (font text : String) (figures : Array ByteArray := #[]) : IO ByteArray := do
    let line := text.toList.toArray.mapIdx fun index letter => Tex.Mark.glyph 0 letter.toNat.toUInt8 (points (9 * index.toFloat)) (points 20)
    let pages := figures.mapIdx fun index _ => #[Tex.Mark.image (index + 1) 0 (points 30) (points 90) (points 30)]
    let images := figures.mapIdx fun index data => { object := index + 1, file := s!"{index}.pdf", data }
    return (← writeDocument files {
      fonts := #[{ name := font, size := points 10 }]
      pages := (#[line] ++ pages).map ({ width := points 90, height := points 30, marks := · })
      extras := { images, objectCount := images.size } }).pdf
  let figures := #[← write files "cmr10" "figure", ← write files "cmr10" "other", ← write others "cmr10" "figure",
    ← write lacking "cmr10" "figure", ← write files "cmss10" "one", ← write files "cmss10" "two", ← write files "cmsl10" "alone"]
  let pdf ← write files "cmr10" "document" figures
  let names := (← IO.ofExcept (File.ofBytes pdf)).objects.fold (init := #[]) fun names _ object =>
    let dict := object.get.toDict
    if dict.contains "FontFile" then names.push (((dict.get "FontName").toName?.getD "").drop 7).toString else names
  check "fonts of figures are there once if they are the same" (names.qsort (· < ·) == #["CMR10", "CMR10", "CMSL10", "CMSS10"]) s!"{names}"
  let reader ← IO.ofExcept (Reader.ofBytes pdf)
  let look (drawing : Drawing) := (drawing.glyphs.map (·.outline), drawing.text.map (·.text))
  /- As in pdfTeX, the figure without the glyph for a code gets the one that the others have. -/
  for figure in figures.set! 3 figures[0]!, index in [0:figures.size] do
    let figure ← IO.ofExcept (Reader.ofBytes figure)
    check s!"figure {index + 1} has the right letters" (look (reader.draw (index + 1)) == look (figure.draw 0))

/-- Fonts that are not Type 1 show the glyphs that their encodings name. -/
def testOtherFonts (files : Tex.FileAccess) : TestM Unit := do
  let draw (files : Tex.FileAccess) (font map : String) (letters : Array Nat) : TestM (Dict × Dict × Drawing) := do
    let document : Tex.Document := {
      fonts := #[{ name := font, size := points 10 }]
      pages := #[{ width := points 400, height := points 50, marks := letters.mapIdx fun index code => .glyph 0 code.toUInt8 (points (10 * index.toFloat)) (points 40) }]
      extras := { fontMap := #[.line map] } }
    let { pdf, complaints, .. } ← writeDocument files document
    check s!"{font} can be written" complaints.isEmpty s!"{complaints}"
    let file ← IO.ofExcept (File.ofBytes pdf)
    let some font := (file.pages.getD 0 default).dict |> (file.get · "Resources" |>.toDict) |> (file.get · "Font" |>.toDict) |> (·.entries[0]?)
      | throw (.userError "the page has no font")
    let font := (file.resolve font.2).toDict
    return (font, (file.get font "FontDescriptor").toDict, (← IO.ofExcept (Reader.ofBytes pdf)).draw 0)
  let boxes (drawing : Drawing) : Array Rectangle := drawing.commands.filterMap fun command => match command with
    | .glyph glyph _ _ => (drawing.glyphs[glyph]?).map (·.outline.bounds)
    | _ => none
  let own := { files with read := fun name => match name with
    | "own.ttf" => return some (lineFont #[(".notdef", [(0, 0), (100, 0), (100, 100)]), ("box", [(0, 0), (200, 0), (200, 200), (0, 200)]),
        ("letter", [(0, 0), (300, 0), (0, 300)]), ("unused", [(0, 0), (900, 0), (0, 800)]), ("other", [(-10, -20), (400, 0), (0, 400)])] 2)
    | "own.enc" => return some "/Own [/.notdef /box /uni0041 /index4 /absent_sign] def".toUTF8
    | _ => files.read name }
  let (font, descriptor, drawing) ← draw own "cmr10" "=cmr10 Given <[own.enc <own.ttf" #[1, 2, 3, 4, 2]
  check "a TrueType font shows the glyphs that names, characters and numbers select"
    ((boxes drawing).map (fun box => (box.right * 1000).round) == #[200, 300, 400, 100, 300]) s!"{repr (boxes drawing)}"
  check "a TrueType font goes by its own name, and is not encoded a second time"
    ((font.get "Subtype").toName? == some "TrueType" && ((font.get "BaseFont").toName?.map (·.drop 7 |>.toString)) == some "LineUp" && !font.contains "Encoding")
  check "a TrueType font describes itself" ((descriptor.get "ItalicAngle").toInt? == some (-12) && (descriptor.get "Ascent").toInt? == some 750
    && (descriptor.get "Descent").toInt? == some (-250) && descriptor.contains "FontFile2")
  let letters := (Array.range 26).map (· + 65)
  let (font, descriptor, drawing) ← draw files "ec-lmr10" "=ec-lmr10 LMRoman10-Regular <[lm-ec.enc <<lmroman10-regular.otf" letters
  let (_, _, expected) ← draw files "ec-lmr10" "=ec-lmr10 LMRoman10-Regular <[lm-ec.enc <lmr10.pfb" letters
  check "an OpenType font is embedded as a compact one" ((font.get "Subtype").toName? == some "Type1" && descriptor.contains "FontFile3")
  let near (a b : Rectangle) : Bool :=
    [a.left - b.left, a.right - b.right, a.low - b.low, a.high - b.high].all fun difference => difference.abs < 0.002
  check "an OpenType font shows the same letters as the Type 1 font made from the same drawings"
    ((boxes drawing).size == 26 && ((boxes drawing).zip (boxes expected)).all fun (a, b) => near a b)
  let (map, _) ← Font.FontMap.load own #[.line "=cmr10 Given <[own.enc <own.ttf"] #["cmr10"]
  let text ← (Write.toUnicode · #[2, 3, 4] {}) <$> IO.ofExcept (← (map.openFont own "cmr10").run)
  check "an icon whose name says nothing has no text" (((String.fromUTF8! text).splitOn "\n<02> <0041>\n<04> <>\n").length == 2) (String.fromUTF8! text)
  let (map, _) ← Font.FontMap.load own #[.line "=cmr10 Given \".2 SlantFont\" <[own.enc <own.ttf"] #["cmr10"]
  check "a TrueType font cannot be slanted" ((← (map.openFont own "cmr10").run) matches .error _)

def main : IO UInt32 := runTests do
  let photo ← IO.FS.readBinFile "Tests/data/jpeg/color420.jpg"
  let picture := pixel 8 2 ⟨#[255, 0, 0]⟩
  let files ← texLiveFiles
  let widths := #[← widthsOf files "cmr10" 655360, ← widthsOf files "ptmr8r" 786432, ← widthsOf files "cmr10" 655360 20,
    ← widthsOf files "cmtt10" 655360, ← widthsOf files "cmmi10" 655360]
  let { pdf := innerPdf, complaints, .. } ← writeDocument files (inner widths)
  check "the fonts of the inner document are found" complaints.isEmpty s!"{complaints}"
  let document := outer widths picture photo innerPdf
  let { pdf, complaints, .. } ← writeDocument files document
  check "only the font without outlines is missing" (complaints == #["the font map has no entry for cmtt10"]) s!"{complaints}"
  match Reader.ofBytes pdf with
  | .error message => check "the document can be read" false message
  | .ok reader =>
    check "the document has all its pages" (reader.pages.size == 3)
    testFirstPage (reader.draw 0) document.pages[0]! photo
    let second := reader.draw 1
    check "a page can be turned" (second.width == 842 && second.height == 595)
    check "a glyph's text can depend on its font" ((second.text.map (·.text)).contains "ϕφ") s!"{second.text.map (·.text)}"
    testGroups pdf
    check "a page can have resources of its own" ((rectangles (reader.draw 2)).any fun (_, color) => color == { red := 1, alpha := 0.5 })
    testOutline reader.outline
    checkAgainstPoppler pdf ((Array.range 3).map reader.draw) #[("the first page", 500), ("the second page", 500), ("the third page", 500)]
    testWithPoppler pdf
  testLaterGroups files (pixel 8 6 ⟨#[255, 0, 0, 128]⟩)
  testInclusionWarnings files (pixel 8 6 ⟨#[255, 0, 0, 128]⟩)
  testCopiedPictures
  testKeptPictures
  testIgnoredSpecials
  testCompression files
  testRules files
  testStretching files picture
  testVersions files document
  testCopiedText
  testHiddenSpaces files
  testFontNames files
  testSharedOutlines files
  testIncludedFonts files
  testOtherFonts files
  let some compact ← files.read "lmroman10-regular.otf" | throw (.userError "there is no lmroman10-regular.otf")
  let font : Tex.WordFont := { file := "lmroman10-regular.otf", data := compact, size := points 12 }
  testCopying files font
  testGaps files font
  testSharedWordFonts files font
  testWordSources files font
  testWordColors files font
  testLooks files "a compact font" compact 0.88
  let path := (← texLive) / "doc/pdftex/tests/24-cant-read-gentium/GentiumPlus-Regular.ttf"
  if ← path.pathExists then testLooks files "a TrueType font" (← IO.FS.readBinFile path) (2250 / 2048)
