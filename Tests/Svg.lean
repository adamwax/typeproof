import Pdf.Measure
import Std.Data.HashMap
import Svg.Inkscape
import Tests.PdfDrawing
import Tests.Typesetting

/-!
Drawings in SVG, which our `inkscape` turns into PDFs. The PDFs beside those in `Tests/data/svg` are what they should look like.
Chromium 161 has printed most of them, but `patterns`, `plot`, `strokes` and `texts` are from Inkscape 1.2.2. The sizes of drawings
and the texts for LaTeX are Inkscape's, too, except where a comment says so.
-/

open System (FilePath)
open Tests

/-! ## Running it -/

/-- What `inkscape` writes for some arguments, given the files that are there, and what it says. -/
def inkscape (trees : Tex.FileAccess) (files : List (String × ByteArray)) (arguments : List String) :
    IO (Std.HashMap String ByteArray × Option String) := do
  let written ← IO.mkRef ∅
  let access : Tex.FileAccess := { trees with
    read := fun name => return (← (files.lookup name).elim (trees.read name) (return some ·))
    write := fun name bytes => written.modify (·.insert name bytes) }
  let said? ← Svg.inkscape access arguments
  return (← written.get, said?)

/-- A drawing with some elements in it. -/
def drawing (inside : String) (attributes : String := "width='400' height='300'") : ByteArray :=
  (s!"<svg xmlns='http://www.w3.org/2000/svg' xmlns:xlink='http://www.w3.org/1999/xlink' {attributes}>{inside}</svg>").toUTF8

/-- Converts a drawing with some options, and returns the PDF and the file for LaTeX. -/
def convert (trees : Tex.FileAccess) (drawing : ByteArray) (options : List String := [])
    (others : List (String × ByteArray) := []) : IO (ByteArray × String) := do
  let (files, _) ← inkscape trees (("a.svg", drawing) :: others) (["a.svg", "--export-filename=a.pdf"] ++ options)
  return (files.getD "a.pdf" .empty, String.fromUTF8Lossy (files.getD "a.pdf_tex" .empty))

/-! ## Pictures -/

/-- The drawings, and how many bytes of a picture there are for each that may be far from what is expected. -/
def drawings : List (String × Nat) := [
  ("clips", 500), ("filters", 400), ("gradients", 400), ("images", 90), ("labels", 200), ("layers", 2000), ("letters", 120),
  ("markers", 2000), ("paths", 2000), ("patterns", 2000), ("places", 350), ("plot", 2000), ("shapes", 1500), ("strokes", 2000),
  ("styles", 2000), ("texts", 120), ("trails", 180), ("words", 18)]

def testDrawings (trees : Tex.FileAccess) : TestM Unit := do
  unless ← hasPoppler do return
  let folder : FilePath := "Tests" / "data" / "svg"
  for (name, allowance) in drawings do
    let (ours, _) ← convert trees (← IO.FS.readBinFile (folder / s!"{name}.svg"))
    let theirs ← IO.FS.readBinFile (folder / s!"{name}.pdf")
    checkPictures name (← popplerPicture theirs 0 name) (← popplerPicture ours 0 s!"our {name}") allowance

/-! ## Sizes -/

/-- The attributes of a drawing, and how large it is in PDF points. -/
def pages : List (String × Float × Float) := [
  ("", 75, 75), ("width='400' height='300'", 300, 225), ("viewBox='0 0 80 40'", 60, 30),
  ("width='80mm' height='40mm' viewBox='0 0 80 40'", 226.772, 113.386), ("width='504pt' height='2in'", 504, 144),
  ("width='50%' height='100%' viewBox='0 0 80 40'", 30, 30), ("width='10em' height='1e2'", 120, 75)]

/-- A label in a room of 60 by 20 pixels. -/
def tight (font text : String) : String :=
  s!"<foreignObject width='60' height='20'><div style='font: 16px {font}'><nobr>{text}</nobr></div></foreignObject>"

/-- Elements, and how large the page is if it ends where they do. -/
def areas : List (String × String × Float × Float) := [
  ("a line with sharp corners",
    "<path d='M100 100 L200 110 L100 120' fill='none' stroke='red' stroke-width='10' stroke-miterlimit='20'/>", 113.06, 22.463),
  ("a line with round corners",
    "<path d='M100 100 L200 110 L100 120' fill='none' stroke='red' stroke-width='10' stroke-linejoin='round'/>", 79.12, 22.463),
  ("dashes", "<path d='M100 100 L200 100' stroke='red' stroke-width='10' stroke-dasharray='20 1000'/>", 75, 7.5),
  ("a turned line",
    "<g transform='rotate(30)'><rect x='100' width='50' height='40' stroke='red' stroke-width='10'/></g>", 57.721, 54.976),
  ("a marker",
    "<marker id='m' markerWidth='4' markerHeight='4' refX='2' refY='2' orient='auto'><path d='M0 0 L4 2 L0 4 z'/></marker>\
      <path d='M100 100 L200 100' stroke='red' stroke-width='10' marker-end='url(#m)'/>", 90, 30),
  ("something cut to a circle",
    "<clipPath id='c'><circle cx='120' cy='120' r='10'/></clipPath>\
      <rect x='100' y='100' width='50' height='40' clip-path='url(#c)'/>", 15, 15),
  ("something under a mask",
    "<mask id='m'><rect x='110' y='110' width='20' height='10' fill='white'/></mask>\
      <rect x='100' y='100' width='50' height='40' mask='url(#m)'/>", 15, 7.5),
  ("something clear", "<rect x='100' width='50' height='40'/><rect width='5' height='5' opacity='0'/>", 112.5, 30),
  ("something with a shadow",
    "<filter id='f' x='-1' y='-1' width='3' height='3'><feGaussianBlur in='SourceAlpha' stdDeviation='2 1'/>\
      <feOffset dx='-4' dy='6'/><feMerge><feMergeNode/><feMergeNode in='SourceGraphic'/></feMerge></filter>\
      <rect x='100' y='100' width='50' height='40' stroke='red' stroke-width='6' filter='url(#f)'/>", 52.2, 42.6),
  ("a filter that says where it is",
    "<filter id='f' filterUnits='userSpaceOnUse' x='90' y='95' width='70' height='60'><feGaussianBlur stdDeviation='2'/></filter>\
      <rect x='100' y='100' width='50' height='40' filter='url(#f)'/>", 52.5, 45),
  -- Inkscape cuts this to the rectangle.
  ("a filter with a background",
    "<filter id='f'><feFlood flood-color='red'/><feMerge><feMergeNode/><feMergeNode in='SourceGraphic'/></feMerge></filter>\
      <rect x='100' y='100' width='50' height='40' filter='url(#f)'/>", 45, 36),
  ("a text", "<text x='100' y='100' font-size='40' font-family='DejaVu Sans'>xax</text>", 52.046, 17.227),
  -- Inkscape shows no labels in HTML. Browsers cut them all, but the letters of Verdana may well have had enough room.
  ("a label without room", tight "DejaVu Sans" "too long", 44.678, 11.613),
  ("a label with other letters than its author has seen", tight "Verdana" "too long", 44.56, 10.851),
  ("a label that is far too long", tight "Verdana" "very much too long", 44.643, 11.613),
  -- TeX has no lengths for what Inkscape makes of this.
  ("something very far away", "<rect width='50' height='40'/><path d='M99999 0V9' stroke='red'/>", 300, 225),
  -- Inkscape makes no PDF here.
  ("nothing", "", 300, 225)]

def testSizes (trees : Tex.FileAccess) : TestM Unit := do
  let checkSize (what : String) (pdf : ByteArray) (width height : Float) : TestM Unit := do
    match Pdf.imageArea pdf 1 .crop with
    | .error reason => check what false reason
    | .ok page =>
      check what ((page.width - width).abs < 0.05 && (page.height - height).abs < 0.05) s!"{page.width} × {page.height}"
  for (attributes, width, height) in pages do
    checkSize s!"a drawing with {attributes}" (← convert trees (drawing "" attributes)).1 width height
  for (what, inside, width, height) in areas do
    checkSize s!"the size of {what}" (← convert trees (drawing inside) ["-D"]).1 width height

/-! ## Texts for LaTeX -/

/-- What is between the pictures in the file for LaTeX. -/
def layers (file : String) : List String :=
  let lines := (file.splitOn "\n").map (·.trimAscii.toString)
  ((lines.dropWhile (!·.startsWith "\\begin{picture}")).drop 1).takeWhile (!·.startsWith "\\end{picture}")

def picture (page : Nat) : String := s!"\\put(0,0)\{\\includegraphics[width=\\unitlength,page={page}]\{a.pdf}}%"

/-- Texts, and what LaTeX gets for them, without `\put` and the box around it. -/
def texts : List (String × String) := [
  -- Without a backslash or a dollar sign, a text is no LaTeX. Inkscape writes these as they are.
  ("train_loss #1 {^~|}", "train\\_loss \\#1 \\{\\^{}\\textasciitilde{}\\textbar{}\\}"),
  ("0 &lt; x &gt; −1", "0 \\textless{} x \\textgreater{} \\ensuremath{-}1"), ("50% &amp; more", "50\\% \\& more"),
  -- This is no proper XML, but Inkscape shows it, too.
  ("R&D & more &unknown;", "R\\&D \\& more \\&unknown;"),
  ("$x_1$ in \\ref{fig_1}, a_1, #1, 50% or 60\\%", "$x_1$ in \\ref{fig_1}, a\\_1, \\#1, 50\\% or 60\\%"),
  ("$5 for a\\b", "\\$5 for a\\textbackslash{}b"), ("  two \n words ", "two words"), ("one\u200btwo", "onetwo"),
  -- Not every backslash belongs to a command. Only the document knows.
  ("C:\\Users of \\today\\ is \\textbf{b}", "C:\\drawnword{Users}{ }of \\drawnword{today}{}\\ is \\textbf{b}"),
  ("\\d{3}-\\w+$", "\\textbackslash{}d\\{3\\}-\\textbackslash{}w+\\$"), ("a}\\b{", "a\\}\\textbackslash{}b\\{"),
  ("a<tspan font-weight='bold'>b</tspan><tspan font-style='italic'>c</tspan>", "a\\textbf{b}\\textit{c}"),
  ("a<tspan fill='#f00'>b</tspan>", "a{\\color[rgb]{1,0,0}b}"),
  ("m<tspan baseline-shift='super'>2</tspan>", "m\\textsuperscript{2}"),
  -- pdfLaTeX would complain about these.
  ("α ≤ β₁", "\\drawnsign{α}{\\alpha} \\drawnsign{≤}{\\leq} \\drawnsign{β}{\\beta}\\drawnsign{₁}{_1}"),
  -- There is no picture of a letter that no font has, so LaTeX says what is wrong.
  ("ಕ", "ಕ"),
  -- Inkscape puts the two lines behind each other.
  ("one<tspan x='20' dy='1.2em'>two</tspan>", "\\begin{tabular}[t]{@{}l@{}}one\\\\{}two\\end{tabular}")]

/-- Labels in HTML, and what LaTeX gets for them. -/
def labels : List (String × String) := [
  ("one <b>two</b><i> three</i>", "one \\textbf{two} \\textit{three}"),
  ("a_1 &amp; <font color='#f00'>b</font>", "a\\_1 \\& {\\color[rgb]{1,0,0}b}"), ("x<sup>2</sup>", "x\\textsuperscript{2}"),
  ("one<br/>two", "\\raisebox{0.5\\baselineskip}{\\begin{tabular}[t]{@{}c@{}}one\\\\{}two\\end{tabular}}"),
  ("several words in lines",
    "\\raisebox{0.5\\baselineskip}{\\begin{tabular}[t]{@{}c@{}}several words\\\\{}in lines\\end{tabular}}"),
  ("$\\sum_i<br/>x_i$ and more", "$\\sum_i x_i$ and more"), ("$$\\sum_i x_i$$", "$\\displaystyle \\sum_i x_i$"),
  ("<math><msup><mi>x</mi><mn>2</mn></msup><mo>=</mo><mn>4</mn></math>", "\\textit{x}\\textsuperscript{2} = 4")]

/-- A label as draw.io writes it, in the middle of a drawing of 100 by 50 pixels. -/
def label (html : String) : String :=
  s!"<switch><foreignObject style='overflow: visible' width='100%' height='100%' \
    requiredFeatures='http://www.w3.org/TR/SVG11/feature#Extensibility'>\
    <div xmlns='http://www.w3.org/1999/xhtml' style='display: flex; align-items: unsafe center; justify-content: unsafe center; \
    width: 98px; height: 1px; padding-top: 25px; margin-left: 1px'><div style='font-size: 0; text-align: center'>\
    <div style='display: inline-block; font: 12px/1.2 DejaVu Sans'>{html}</div></div></div></foreignObject>\
    <text x='50' y='29'>Text is not SVG</text></switch>"

def testLabels (trees : Tex.FileAccess) : TestM Unit := do
  let convert (inside : String) : IO (List String) := do
    let (_, file) ← convert trees (drawing inside "width='100' height='50'") ["--export-latex"]
    return layers file
  for (text, expected) in texts do
    let lines ← convert s!"<text x='20' y='30'>{text}</text>"
    check s!"the text {text}" (lines == [s!"\\put(0.2,0.2)\{\\makebox(0,0)[lb]\{\\smash\{{expected}}}}%"]) s!"{lines}"
  for (html, expected) in labels do
    let lines ← convert (label html)
    let isRight (line : String) : Bool := line.startsWith "\\put(0.5,0." && line.endsWith s!"[b]\{\\smash\{{expected}}}}%"
    check s!"the label {html}" (lines.length == 1 && lines.all isRight) s!"{lines}"
  let places ← convert <|
    "<rect width='10' height='10'/><text x='50' y='50' text-anchor='middle' fill='#0000ff' opacity='.5'>a</text><path d=''/>\
      <text transform='translate(100 25) rotate(-90)' text-anchor='end'>b</text><circle r='5'/>"
  check "texts are between pictures" (places == [picture 1,
    "\\put(0.5,0){\\color[rgb]{0,0,1}\\transparent{0.5}\\makebox(0,0)[b]{\\smash{a}}}%",
    "\\put(1,0.25){\\rotatebox{90}{\\makebox(0,0)[rb]{\\smash{b}}}}%", picture 2]) s!"{places}"
  let filtered ← convert <|
    "<filter id='f'><feDropShadow/></filter><g filter='url(#f)'><rect width='9' height='9'/><text x='20' y='30'>a</text></g>\
      <text y='50' style='filter: invert(1)'>b</text><text x='20' y='30' style='filter: blur(1px)'>c</text>"
  check "LaTeX also sets texts that have a shadow or other colours" (filtered == [picture 1,
    "\\put(0.2,0.2){\\makebox(0,0)[lb]{\\smash{a}}}%", "\\put(0,0){\\color[rgb]{1,1,1}\\makebox(0,0)[lb]{\\smash{b}}}%", picture 2])
    s!"{filtered}"
  let along ← convert "<path id='p' d='M0 30H99'/><text><textPath href='#p'>a</textPath> b</text><text y='50'>c</text>"
  check "a text along a path stays in the picture"
    (along == [picture 1, "\\put(0,0){\\makebox(0,0)[lb]{\\smash{c}}}%"]) s!"{along}"
  let parts ← convert "<rect width='9' height='9'/><text x='20' y='30'>I ❤ this ✓</text><text>$x^中$</text><path d='M0 0h9v9z'/>"
  check "there are pictures of what LaTeX may be unable to set" (parts == [picture 1,
    "\\put(0.2,0.2){\\makebox(0,0)[lb]{\\smash{I {\\drawnpart{\\drawnask{❤}}{❤}{0}{0.838}{3}} this \
      {\\drawnpart{\\ifdefined\\checkmark\\else\\drawnask{✓}\\fi}{\\drawnsign{✓}{\\checkmark}}{0}{0.838}{4}}}}}%",
    "\\put(0,0.5){\\makebox(0,0)[lb]{\\smash{$x^{\\drawnpart{\\drawnaskasian{中}}{中}{0.079}{1}{5}}$}}}%", picture 2]) s!"{parts}"

/-! ## The command -/

/-- Arguments, the files that `inkscape` writes, and what it says. The options are those of versions 1 and 0.9. -/
def commands : List (List String × List String × Option String) := [
  (["a.svg", "-D", "--export-latex", "--export-filename=b.pdf"], ["b.pdf", "b.pdf_tex"], none),
  (["-z", "-D", "--file=a.svg", "--export-pdf=b.pdf", "--export-latex"], ["b.pdf", "b.pdf_tex"], none),
  (["-zf", "a.svg", "-A", "b.pdf"], ["b.pdf"], none), (["a.svg", "--export-type=pdf"], ["a.pdf"], none),
  (["--export-type", "png,pdf", "a.svg", "-o", "b"], ["b.pdf", "b.png"], none),
  (["a.svg", "--export-dpi=600", "--export-filename", "b.eps"], ["b.eps"], none),
  (["a.svg", "c.svg", "--export-type=pdf"], ["a.pdf", "c.pdf"], none), (["-V"], ["-"], none),
  (["a.svg"], [], some "inkscape needs the name of a file to write, as in --export-filename=drawing.pdf"),
  (["b.svg", "-o", "b.pdf"], [], some "b.svg was not converted to PDF: there is no such file"),
  (["page.svg", "-o", "b.pdf"], [], some "page.svg was not converted to PDF: it is not an SVG file"),
  (["cut.svg", "-o", "b.pdf"], [], some "cut.svg was not converted to PDF: line 3 of it is not proper XML"),
  (["a.svg", "-o", "b.svg"], [], some "inkscape cannot write b.svg here, only pdf, eps, ps, png"),
  (["a.svg", "-o", "b.pdf", "--export-id=x"], ["b.pdf"], some "inkscape has no option --export-id here")]

def testCommands (trees : Tex.FileAccess) : TestM Unit := do
  let files := [("a.svg", drawing "<text>a</text>"), ("c.svg", drawing "<rect/>"), ("page.svg", "<html/>".toUTF8),
    ("cut.svg", "<svg>\n<g>\n<rect".toUTF8)]
  for (arguments, names, said?) in commands do
    let (written, says?) ← inkscape trees files arguments
    let command := " ".intercalate arguments
    let there := (written.toArray.map fun (name, _) => if name == Tex.standardOutput then "-" else name).qsortOrd.toList
    check s!"what inkscape {command} writes" (there == names) s!"{there}"
    check s!"what inkscape {command} says" (says? == said?.map (s!"leantex Warning: {·}.")) s!"{says?}"

/-! ## What is missing -/

/-- What the PDF of a drawing says to the author. -/
def remarksIn (pdf : ByteArray) : Except String (List String) := do
  let remarks := Pdf.Embed.remarks (← Pdf.File.ofBytes pdf)
  return remarks.toList.map fun { text, drawing, .. } => s!"{text}, in {drawing}"

/-- Drawings, and what their PDFs say to the author. -/
def flaws : List (String × String × List String) := [
  ("a font", "<text font-family='Copperplate, Papyrus'>a</text>",
    ["Copperplate isn't installed, so DejaVu Sans is used instead, in a.svg"]),
  ("a font with a known one after it", "<text font-family='Copperplate, \"dejavu serif\", serif'>a</text>", []),
  ("a font with one that is about as wide", "<text font-family='Trebuchet MS'>a</text>",
    ["Trebuchet MS isn't installed, so Fira Sans is used instead, in a.svg"]),
  ("letters that no font has", "<text>ಕನ್ನಡ</text><text y='20'>ಕ\u200d and more</text>",
    ["no installed font has ಕ, ನ, ◌್ and ಡ, so boxes stand for them, in a.svg"]),
  ("a font from an unknown variable", "<g font-family='DejaVu Serif'><text style='font-family: var(--x)'>a</text></g>", []),
  ("a filter", "<filter id='f'><feGaussianBlur/><feBlur/></filter><rect width='9' height='9' filter='url(#f)'/>",
    ["the step feBlur of a filter is left out, in a.svg"]),
  ("images", "<image width='9' height='9' href='b.png'/><image width='9' height='9' href='https://c.org/d.png'/>",
    ["the image b.png is not in the project, in a.svg", "the image https://c.org/d.png is not in the project, in a.svg"]),
  ("an image in the file", "<image width='9' height='9' href='data:image/png;base64,Tm8gcGljdHVyZQ=='/>",
    ["an embedded image is neither PNG nor JPEG nor SVG, in a.svg"]),
  ("images in another drawing", "<image width='9' height='9' href='parts/b%20c.svg'/>",
    ["the image e.svg is not in the project, in parts/b c.svg"]),
  ("a path under a text", "<path id='p' d='M0 9Q9 0 9 9'/><text><textPath xlink:href='#p'>a</textPath></text>", []),
  ("a text without its path", "<text>a <textPath xlink:href='#p'>b</textPath></text>",
    ["a text along a path is left out, because there is no path p, in a.svg"])]

/-- Drawings with a text in a font that isn't here, and whether its letters are in the PDF although LaTeX sets the texts. -/
def fontless : List (String × String × Bool) :=
  let text := "<text id='t' x='2' y='9' font-family='Copperplate'>a</text>"
  let square (property : String) : String := s!"<rect width='9' height='9' {property}='url(#a)'/>"
  [("alone", text, false), ("with a character that LaTeX may lack", "<text font-family='Copperplate'>❤</text>", false),
    ("with a shadow", s!"<filter id='a'><feDropShadow/></filter><g filter='url(#a)'>{text}</g>", false),
    ("along a path", "<path id='a' d='M0 9H9'/><text font-family='Copperplate'><textPath href='#a'>a</textPath></text>", true),
    ("in a mask", s!"<mask id='a'>{text}</mask>{square "mask"}", true),
    ("beside a mask with the same", s!"{text}<mask id='a'>{text}</mask>{square "mask"}", true),
    ("in a clip path", s!"<clipPath id='a'>{text}</clipPath>{square "clip-path"}", true),
    ("in a pattern", s!"<pattern id='a' width='9' height='9' patternUnits='userSpaceOnUse'>{text}</pattern>{square "fill"}", true),
    ("in the image of a filter", s!"<filter id='a'><feImage href='#t'/></filter><defs>{text}</defs>{square "filter"}", true)]

/-- Puts something into an element, and that into another one, and so on. -/
def nested (depth : Nat) (start inside stop : String) : String :=
  String.join (List.replicate depth start) ++ inside ++ String.join (List.replicate depth stop)

/-- The files beside each of these drawings. -/
def parts : List (String × ByteArray) := [
  ("parts/b c.svg", drawing "<image width='9' height='9' href='d.svg'/><image width='9' height='9' href='e.svg'/>"),
  ("parts/d.svg", drawing "<rect width='9' height='9'/>")]

/-- Drawings that go round in circles, or that would be huge. -/
def endless : List (String × String) := [
  ("boxes in boxes", label (nested 10000 "<div>" "a" "</div>")),
  ("boxes in lines in boxes", label (nested 1000 "<span style='display: inline-block'>a " "a" "</span>")),
  ("very many words", label (String.join (List.replicate 50000 "word "))),
  ("very many words in one line", label (nested 1 "<nobr>" (String.join (List.replicate 50000 "word ")) "</nobr>")),
  ("a cell over very many columns", label "<table><tr><td colspan='1000000000'>a</td></tr></table>"),
  ("a group that shows itself", "<g id='a'><use href='#a'/><rect width='9' height='9'/></g>"),
  ("two groups that show each other", "<g id='a'><use href='#b'/></g><g id='b'><use href='#a'/></g>"),
  ("a drawing with itself as an image", "<rect width='9' height='9'/><image width='200' height='200' href='a.svg'/>"),
  ("clips in each other", "<clipPath id='a' clip-path='url(#b)'><rect width='9' height='9'/></clipPath>\
    <clipPath id='b' clip-path='url(#a)'><rect width='9' height='9'/></clipPath><rect width='9' height='9' clip-path='url(#a)'/>"),
  ("a mask in itself", "<mask id='a'><rect width='9' height='9' fill='#fff' mask='url(#a)'/></mask>\
    <rect width='9' height='9' mask='url(#a)'/>"),
  ("a pattern in itself", "<pattern id='a' width='5' height='5' patternUnits='userSpaceOnUse'>\
    <rect width='3' height='3' fill='url(#a)'/></pattern><rect width='9' height='9' fill='url(#a)'/>"),
  ("gradients with each other's colours", "<linearGradient id='a' href='#b'/><linearGradient id='b' href='#a'/>\
    <rect width='9' height='9' fill='url(#a)'/>"),
  ("a marker in itself", "<marker id='a'><path d='M0 0L9 9' marker-end='url(#a)'/></marker>\
    <path d='M0 0L9 9' marker-end='url(#a)'/>"),
  ("a filter that shows what it is for", "<filter id='f'><feImage href='#a'/></filter>\
    <g id='a' filter='url(#f)'><rect width='9' height='9'/></g>"),
  ("a filter that doubles what it shows with each step", "<filter id='f'>" ++ String.join (List.replicate 40
    "<feMerge result='a'><feMergeNode in='a'/><feMergeNode in='a'/></feMerge>") ++
    "</filter><rect width='9' height='9' filter='url(#f)'/>"),
  ("a filter without an end", "<filter id='f' x='-1e9' y='-1e9' width='2e9' height='2e9'>\
    <feMorphology operator='dilate' radius='1e9'/><feGaussianBlur stdDeviation='1e9'/><feOffset dx='1e300'/></filter>\
    <rect width='9' height='9' filter='url(#f)'/>"),
  ("ten times ten times ten", String.join <| (List.range 9).map fun n =>
    s!"<g id='a{n}'>{String.join (List.replicate 10 s!"<use href='#a{n + 1}'/>")}</g>"),
  ("groups in groups", nested 10000 "<g>" "<rect width='9' height='9'/>" "</g>"),
  ("more dashes than atoms", "<path d='M0 0L300 0' stroke='red' stroke-dasharray='1e-9'/>"),
  ("a line without an end", "<path d='M0 0L1e300 0' stroke='red' stroke-width='1e-300'/>"),
  ("a gradient that is repeated everywhere", "<linearGradient id='a' x2='1e-12' spreadMethod='repeat'><stop/>\
    <stop offset='1' stop-color='red'/></linearGradient><rect width='9' height='9' fill='url(#a)'/>"),
  ("tiles without a size", "<pattern id='a' width='1e-12' height='1e-12'><rect width='3' height='3'/></pattern>\
    <rect width='9' height='9' fill='url(#a)'/>")]

def testFlaws (trees : Tex.FileAccess) : TestM Unit := do
  for (what, inside, expected) in flaws do
    let remarks ← IO.ofExcept (remarksIn (← convert trees (drawing inside) [] parts).1)
    check s!"{what}: what the PDF says" (remarks == expected) s!"{remarks}"
  let poorer : Tex.FileAccess := { trees with
    read := fun name => if name == "texgyreheros-regular.otf" then return none else trees.read name }
  let remarks ← IO.ofExcept (remarksIn (← convert poorer (drawing "<text font-family='Helvetica'>a</text>")).1)
  check "a font that TeX Live has in a package that is not here: what the PDF says" (remarks == [
    "Helvetica isn't installed, and neither is texgyreheros-regular.otf, which could take its place, in a.svg",
    "Helvetica isn't installed, so DejaVu Sans is used instead, in a.svg"]) s!"{remarks}"
  for (what, inside, isDrawn) in fontless do
    let remarks ← IO.ofExcept (remarksIn (← convert trees (drawing inside) ["--export-latex"]).1)
    check s!"a text {what}: whether its font is missed" (remarks.any (·.startsWith "Copperplate") == isDrawn) s!"{remarks}"
  for (what, inside) in endless do
    let began ← IO.monoMsNow
    let (pdf, _) ← convert trees (drawing inside) ["-D"]
    let took := (← IO.monoMsNow) - began
    check s!"{what}: there is a PDF, and soon" ((Pdf.File.ofBytes pdf) matches .ok _ && took < 10000) s!"after {took} ms"

/-! ## Documents -/

/-- A document with the package `svg`. -/
def document : String := String.join [
  "\\documentclass{article}\n\\usepackage{svg}\n\\svgpath{{pictures/}}\n\\begin{document}\n",
  "\\begin{figure}\\centering\\includesvg[width=6cm]{one}\\caption{One}\\label{one}\\end{figure}\n",
  "\\includesvg[inkscapelatex=false,scale=0.5]{one}\\includesvg[angle=30]{two}\nSee \\ref{one}.\n\\end{document}\n"]

/-- A drawing with a formula and a reference in it. -/
def withLabels : String := String.fromUTF8! <| drawing (attributes := "width='80mm' viewBox='0 0 80 40'") <|
  "<rect x='5' y='5' width='30' height='20' fill='#fc9' stroke='black'/><circle cx='60' cy='20' r='12' fill-opacity='.5'/>\
    <text x='20' y='16' font-size='4' text-anchor='middle' fill='#a00'>$\\mathcal{L}_1$ of \\ref{one}</text>\
    <text x='78' y='38' font-size='4' text-anchor='end'>train_loss</text>\
    <text x='42' y='5' font-size='4'>C:\\Users</text><text x='70' y='5' font-size='4'>❤ 中</text>\
    <foreignObject x='2' y='28' width='40' height='10'><div style='font: 4px/1.2 DejaVu Sans'>β<sub>2</sub> <b>rises</b></div>\
    </foreignObject>"

def plain : String :=
  String.fromUTF8! (drawing "<path d='M5 5Q50 90 95 5' fill='none' stroke='red'/>" "width='100' height='50'")

/-- With the PDFs that ours has made, TeX Live needs no Inkscape. It has to show the same then. -/
def testDocuments (bench : Bench) : TestM Unit := IO.FS.withTempDir fun folder => do
  let files := [("job.tex", document), ("pictures/one.svg", withLabels), ("pictures/two.svg", plain)]
  let runs (result : Result) : Nat := (result.log.splitOn "runsystem(inkscape").length - 1
  let first ← bench.ours folder files 1
  check "a document has no errors" first.problems.isEmpty s!"{first.problems}"
  check "every drawing is converted" (runs first == 3) s!"{runs first} times"
  let ours ← bench.ours folder [files.head!] 1
  check "and only once" (runs ours == 0) s!"{runs ours} times more"
  let made := (ours.files ++ ours.pdfs).filter fun (name, _) => name.startsWith "svg-inkscape/"
  check "what is made of drawings" (made.map (·.1) == ["svg-inkscape/one_svg-tex.pdf_tex", "svg-inkscape/two_svg-tex.pdf_tex",
    "svg-inkscape/one_svg-raw.pdf", "svg-inkscape/one_svg-tex.pdf", "svg-inkscape/two_svg-tex.pdf"]) s!"{made.map (·.1)}"
  if ← hasPoppler then
    IO.FS.createDirAll (folder / "pdflatex" / "svg-inkscape")
    for (name, content) in files.drop 1 do
      IO.FS.createDirAll (folder / "pdflatex" / "pictures")
      IO.FS.writeFile (folder / "pdflatex" / name) content
    for (name, content) in made do IO.FS.writeBinFile (folder / "pdflatex" / name) content
    let theirs ← bench.theirs folder [files.head!] 2 (needsShell := false)
    let some (ours, theirs) := do return (← ours.pdfs.lookup "job.pdf", ← theirs.pdfs.lookup "job.pdf")
      | check "both make a PDF" false
    checkPictures "the document" (← popplerPicture theirs 0 "theirs") (← popplerPicture ours 0 "ours") 5000

/-- What the log says about drawings in several files of a document. -/
def testRemarks (bench : Bench) : TestM Unit := IO.FS.withTempDir fun folder => do
  let picture := String.fromUTF8! <|
    drawing "<text y='9' font-family='Copperplate'>a</text><image width='9' height='9' href='b.png'/>\
      <path id='p' d='M0 9H9'/><text><textPath href='#p'>a</textPath></text>"
  let raw (name : String) : String := s!"\\includesvg[inkscapelatex=false]\{{name}}\n"
  let files := [
    ("job.tex", s!"\\documentclass\{article}\n\\usepackage\{svg}\n\\begin\{document}\n\\includesvg\{one}\n\\input\{part}\n\
      {raw "three"}\\end\{document}\n"),
    ("part.tex", s!"Two:\n\n{raw "two"}"), ("one.svg", picture), ("two.svg", picture), ("three.svg", picture)]
  let { log, .. } ← bench.typeset folder bench.engine.toString (files := files) (passes := 1) [
    "--input", ".", "--output", ".", "--sources", "--texmf", bench.texLive.toString, "--format", bench.format.toString]
  let remarks := ((log.replace "\n" "").splitOn "leantex ").drop 1
  let isThere (kind text : String) : Bool := (remarks.filter fun line => line.startsWith kind && line.contains text).length == 1
  check "the log names a font once, with the first line that shows letters in it"
    (isThere "Warning: part.tex:3: " ": Copperplate isn't installed, so DejaVu Sans is used instead, in two.svg and three.svg.") log
  check "it only counts the other drawings if there are several"
    (isThere "Warning: " ": the image b.png is not in the project, in one.svg and 2 other drawings.") log
  check "a text that keeps its font is no warning"
    (isThere "Info: " ": text along a path keeps the font of the drawing, in one.svg.") log

/-- A drawing with an image is converted once, and again if something else would come of it. -/
def testRenewal (bench : Bench) : TestM Unit := IO.FS.withTempDir fun folder => do
  let document := "\\documentclass{article}\n\\usepackage{svg}\n\\begin{document}\n\\includesvg{one}\n\\end{document}\n"
  let one := String.fromUTF8! (drawing "<text y='20'>a</text><image width='9' height='9' href='two.svg'/>")
  let runs (files : List (String × String)) : IO Nat := do
    let { log, .. } ← bench.ours folder (("job.tex", document) :: files) 1
    return (log.splitOn "runsystem(inkscape").length - 1
  for (what, files, expected) in [
      ("at first", [("one.svg", one)], 1), ("with nothing new", [], 0), ("with its image", [("two.svg", plain)], 1),
      ("with nothing else", [], 0), ("with a font that it could use", [("fonts/new.ttf", "")], 1), ("with no other font", [], 0)] do
    let count ← runs files
    check s!"a drawing {what} is converted {expected} times" (count == expected) s!"{count} times"
  discard <| run "touch" #[(folder / "leantex" / "two.svg").toString]
  check "a drawing is converted again if its image has changed" ((← runs []) == 1)
  IO.FS.removeFile (folder / "leantex" / "two.svg")
  check "a drawing is converted again if its image is gone" ((← runs []) == 1)

def main : IO UInt32 := runTests do
  let trees ← texLiveFiles
  testDrawings trees
  testSizes trees
  testLabels trees
  testCommands trees
  testFlaws trees
  ifInstalled ["svg.sty"] "documents with drawings" (Bench.using fun bench => do
    testDocuments bench
    testRemarks bench
    testRenewal bench)
