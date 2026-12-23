import Dvips.Press
import Pdf.Checksum
import Pdf.OnePage
import Pdf.Reader
import Tests.PdfSupport
import Tests.TexLive
import Tex.Engine.Run
import Tex.Live

/-! What `\special`s for `dvips` draw in a PDF, and whether LaTeX sets documents as pdfLaTeX does. -/

open Pdf Tests

/-! ## Files for figures -/

/-- A file as `gzip` packs it, though no smaller. -/
def packed (file : ByteArray) : ByteArray :=
  let low (number count : Nat) : ByteArray := ⟨(Array.range count).map fun place => (number >>> (8 * place)).toUInt8⟩
  ⟨#[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 3, 1]⟩ ++ low file.size 2 ++ low (0xffff - file.size) 2 ++ file ++ low (crc32 file).toNat 4 ++ low file.size 4

/-- What the documents here can read. -/
def files : List (String × ByteArray) :=
  let eps (box program : String) : ByteArray := s!"%!PS-Adobe-3.0 EPSF-3.0\n%%BoundingBox: {box}\n{program}\nshowpage\n".toUTF8
  let box := eps "0 0 36 54" "1 0 0 setrgbcolor 0 0 36 54 rectfill"
  [("box.pro", "userdict begin /box { 1 0 0 setrgbcolor 0 0 36 54 rectfill } def end\n".toUTF8),
    ("box.ps", "gsave currentpoint translate Resolution 72 div dup neg scale box grestore".toUTF8),
    ("box.eps", box), ("box.eps.gz", packed box), ("dos.eps", ⟨#[4]⟩ ++ box.push 4),
    ("far.eps", eps "100 200 136 254" "1 0 0 setrgbcolor 100 200 36 54 rectfill"),
    ("lying.eps", eps "0 0 54 36" "1 0 0 setrgbcolor 0 0 54 36 rectfill"),
    ("large.eps", eps "0 0 36 54" "1 0 0 setrgbcolor -9 -9 99 99 rectfill"),
    ("plot.eps", "%PDF-1.5\n".toUTF8), ("b.JPEG", ⟨#[0xff, 0xd8, 0xff]⟩),
    ("telling.eps", eps "0 0 36 54" "[ /Title (A figure) /DOCINFO pdfmark [ /Title (Last) /Page 2 /OUT pdfmark [ /Rect [ 0 0 36 18 ] /Subtype /Link /Page 2 /ANN pdfmark")]

def withFiles (trees : Tex.FileAccess) : Tex.FileAccess :=
  { trees with read := fun name => (files.lookup name).elim (trees.read name) fun file => return some file }

/-! ## Pages with one thing on them -/

/-- What comes before all pages here. `\open` and `\close` are braces that need no partner. -/
def preamble : String :=
  "\\catcode`\\<=1 \\catcode`\\>=2 \\catcode`\\{=12 \\catcode`\\}=12 \\def\\open<{>\\def\\close<}>\\catcode`\\{=1 \\catcode`\\}=2 " ++
    "\\hoffset=-72truebp \\voffset=-72truebp \\font\\greek=cmmi10 \\font\\ten=cmr10 \\ten "

/-- A box for a page 300 points wide and high. What is in it stands 10 points from the left, and 20 above the lower edge. -/
def page (content : String) : String :=
  "\\vbox to 300truebp{\\special{papersize=300bp,300bp}\\kern280truebp\\vbox to 0pt{\\vss\\hbox{\\kern10truebp" ++ content ++ "}}\\vss}"

/-- The text of a document that ships out boxes. -/
def textOf (boxes : List String) (settings : String := "") : String :=
  settings ++ preamble ++ String.join (boxes.map fun box => "\\shipout" ++ box) ++ "\\end"

/-- Ships out boxes for a DVI file. -/
def shipOut (access : Tex.FileAccess) (boxes : List String) (settings : String := "") : IO Tex.Document := do
  let text := textOf boxes settings
  let shipped ← IO.mkRef (default : Tex.Document)
  let job : Tex.Engine.Job := {
    config := { initex := true }
    files := { access with
      read := fun name => if name == "text.tex" then return some text.toUTF8 else access.read name
      write := fun _ _ => return }
    terminal := { write := fun _ => return, readLine := return none }
    firstLine? := some "*text.tex".toUTF8
    interaction? := some Tex.Engine.nonstopMode
    writesDvi := true
    marksSources := true
    writePdf? := some fun document => do
      shipped.set document
      return (.empty, #[]) }
  discard job.run
  shipped.get

/-- Prints a document. Also returns what to tell people. -/
def print (access : Tex.FileAccess) (press : Dvips.Press) (document : Tex.Document) : IO (Pdf.Prepared × Array String) := do
  let (order, document) ← Dvips.Order.ofDocument access document
  press.print access order (← Pdf.Prepared.find access document)

/-- What a PDF shows on each page. -/
def draw (prepared : Pdf.Prepared) : IO (Array Drawing) := do
  let pdf ← IO.ofExcept (Reader.ofBytes prepared.write.pdf)
  return (Array.range pdf.pages.size).map pdf.draw

/-- What pages with some boxes show. -/
def look (access : Tex.FileAccess) (boxes : List String) (settings : String := "") : IO (Except String (Array Drawing)) := do
  let (printed, complaints) ← print access (← Dvips.Press.new) (← shipOut access boxes settings)
  if let some complaint := complaints[0]? then return .error complaint
  return .ok (← draw printed)

def red : Color := { red := 1 }

def widthOf (pen : Pen) : Float := pen.width * pen.nib.scaleFactor

/-- The area that a line covers, if it goes along an edge of the paper. Rules are drawn like that. -/
def bar? (path : Path) (pen : Pen) : Option Rectangle := do
  let #[.move x y, .line x' y'] := path | none
  let half := widthOf pen / 2
  let { left, low, right, high } := path.bounds
  if (x - x').abs < 0.001 then return { left := x - half, low, right := x + half, high }
  guard ((y - y').abs < 0.001)
  return { left, low := y - half, right, high := y + half }

/-- What fills an area with one colour. -/
def areas (drawing : Drawing) : Array (Rectangle × Color) := drawing.commands.filterMap fun command => match command with
  | .fill path _ (.solid color) => some (path.bounds, color)
  | .stroke path pen (.solid color) => (bar? path pen).map (·, color)
  | _ => none

/-- Whether lengths in points are the same up to three pixels of `dvips`. -/
def areNear (a b : List Float) : Bool :=
  a.length == b.length && (a.zip b).all fun (a, b) => (a - b).abs < 3 * 72 / Dvips.resolution.toFloat

def Pdf.Rectangle.sides (box : Rectangle) : List Float := [box.left, box.low, box.right, box.high]

/-- The red area of a page, as far as it is to be seen. -/
def redOf (drawing : Drawing) : Option Rectangle := Id.run do
  let whole : Rectangle := { left := 0, low := 0, right := drawing.width, high := drawing.height }
  let mut (clip, outer, red?) := (whole, [], none)
  for command in drawing.commands do
    match command with
    | .save => outer := clip :: outer
    | .restore => (clip, outer) := (outer.headD whole, outer.tail)
    | .clip path _ => clip := clip.intersect path.bounds
    | .fill path _ (.solid color) => if color == red then red? := some ((red?.getD (path.bounds.intersect clip)).join (path.bounds.intersect clip))
    | .stroke path pen (.solid color) => if color == red then if let some bar := bar? path pen then red? := some ((red?.getD bar).join bar)
    | _ => pure ()
  return red?

/-- Everything here has to come to a red box, 36 points wide and 54 high. -/
def boxes : List (String × String) := [
  ("a drawing", "\\special{\" 1 0 0 setrgbcolor 0 0 36 54 rectfill}"),
  ("PostScript as it is", "\\special{ps: gsave currentpoint translate Resolution 72 div dup neg scale 1 0 0 setrgbcolor 0 0 36 54 rectfill grestore}"),
  ("PostScript in three parts",
    "\\special{ps::[begin] gsave currentpoint translate Resolution 72 div dup neg scale}\\kern9bp\\special{ps:: 1 0 0 setrgbcolor}\\special{ps::[end] 0 0 36 54 rectfill grestore}"),
  ("a procedure in three parts", "\\special{ps: \\open gsave currentpoint}\\special{ps:: translate Resolution 72 div dup neg scale}\\special{ps:: 1 0 0 setrgbcolor 0 0 36 54 rectfill grestore \\close exec}"),
  ("a branch that goes on where the other one began",
    "\\special{ps: /part \\open}\\special{\" false \\open}\\kern90bp\\special{\" \\close\\open}\\special{\" 1 0 0 setrgbcolor 0 0 36 54 rectfill}\\special{ps:: \\close ifelse \\close def part}"),
  ("a procedure that comes before all pages", "\\special{! /box \\open 1 0 0 setrgbcolor 0 0 36 54 rectfill \\close def}\\special{\" box}"),
  ("a file that comes before all pages", "\\special{header=box.pro}\\special{\" box}"),
  ("something for every page", "\\special{! userdict begin /bop-hook \\open gsave 1 0 0 setrgbcolor 10 20 36 54 rectfill grestore \\close def end}"),
  ("a file in the middle of a page", "\\special{header=box.pro}\\special{ps: plotfile box.ps}"),
  ("a figure", "\\special{psfile=box.eps}"),
  ("a figure that is packed", "\\special{psfile=box.eps.gz}"),
  ("a figure from an old computer", "\\special{psfile=dos.eps}"),
  ("a figure that is moved and scaled", "\\kern-6bp\\special{psfile=box.eps hoffset=6 vscale=50}\\special{psfile=\"box.eps\" hoffset=6 voffset=27 vscale=50}"),
  ("a figure as LaTeX asks for it", "\\special{psfile=\"far.eps\" llx=100 lly=200 urx=136 ury=254 rwi=360 rhi=540}"),
  ("a figure that is turned", "\\kern36bp\\special{psfile=lying.eps angle=90}"),
  ("a figure that is cut off", "\\special{psfile=large.eps llx=0 lly=0 urx=36 ury=54 rwi=360 clip}"),
  ("a rule in a colour", "\\special{color push rgb 1 0 0}\\vrule width36bp height54bp\\special{color pop}\\vrule width1bp height1bp"),
  ("a rule in PostScript's words for a colour", "\\special{color push \" 1 0 0 setrgbcolor}\\vrule width36bp height54bp\\special{color pop}"),
  ("a rule that PostScript moves and turns",
    "\\kern36bp\\special{ps: gsave currentpoint currentpoint translate 1 0 0 setrgbcolor -90 rotate neg exch neg exch translate}\\vrule width54bp height36bp\\special{ps: grestore}")]

/-- Everything here has to come to a line, 7.2 points wide, from the usual place to one 72 points to the right and 36 above that. -/
def lines : List (String × String) := [
  ("tpic", "\\special{pn 100}\\special{pa 0 0}\\special{pa 1000 -500}\\special{fp}"),
  ("emTeX", "\\special{em:linewidth 7.2bp}\\special{em:moveto}\\kern72bp\\raise36bp\\hbox{\\special{em:lineto}}"),
  ("emTeX with numbered points", "\\special{em:point 1}\\kern72bp\\raise36bp\\hbox{\\special{em:point 2}}\\special{em:line 1,2,7.2bp}")]

def testSpecials (access : Tex.FileAccess) : TestM Unit := do
  for (name, content) in boxes do
    match ← look access [page content] with
    | .error reason => check s!"{name} comes out" false reason
    | .ok pages =>
      let drawing := pages.getD 0 default
      let red := (redOf drawing).elim [] (·.sides)
      check s!"{name} comes out" (drawing.width == 300 && drawing.height == 300 && areNear red [10, 226, 46, 280]) s!"{drawing.width} {drawing.height} {red}"
  for (name, content) in lines do
    match ← look access [page content] with
    | .error reason => check s!"{name} draws a line" false reason
    | .ok pages =>
      let drawn := (pages.getD 0 default).commands.filterMap fun command => match command with
        | .stroke path pen _ => some (path.bounds.sides ++ [widthOf pen])
        | _ => none
      check s!"{name} draws a line" (drawn.size == 1 && areNear drawn[0]! [10, 244, 82, 280, 7.2]) s!"{drawn}"

/-- What a page sets for the ones after it, and what is for the whole document. -/
def testPages (access : Tex.FileAccess) : TestM Unit := do
  let rule := "\\vrule width36bp height54bp"
  let look (boxes : List String) (settings : String := "") : IO (List (List Float × Color)) := do
    let pages ← IO.ofExcept (← look access boxes settings)
    return pages.toList.flatMap fun page => ((areas page).map fun (box, color) => (box.sides.map (·.round), color)).toList
  let box := [10, 226, 46, 280]
  let found ← look [page ("\\special{color push rgb 0 0 1}" ++ rule), page (rule ++ "\\special{color pop}"), page rule]
  check "a colour goes on from page to page" (found == [(box, { blue := 1 }), (box, { blue := 1 }), (box, {})]) s!"{repr found}"
  let found ← look [page rule, page (rule ++ "\\special{background rgb 1 0 0}")]
  check "a page has the colour that its paper gets last" (found == [(box, {}), ([0, 0, 300, 300], red), (box, {})]) s!"{repr found}"
  let found ← look [page "\\kern-5truebp\\special{\" 1 0 0 setrgbcolor 0 0 36 54 rectfill}"] "\\mag=2000 "
  check "a document enlarges its drawings, too" (found == [([5, 172, 77, 280], red)]) s!"{repr found}"
  let size (special : String) : IO (Float × Float) := do
    let pages ← IO.ofExcept (← _root_.look access ["\\hbox{" ++ special ++ rule ++ "}"])
    return ((pages.getD 0 default).width, (pages.getD 0 default).height)
  let found := [← size "", ← size "\\special{landscape}", ← size "\\special{papersize=100bp,50bp}\\special{papersize=70bp,60bp}"]
  let a4 := (595.276, 841.89)
  check "paper is as large as it says last, or as A4" (found == [a4, a4.swap, (70, 60)]) s!"{found}"
  let said (boxes : List String) : IO String := return match ← _root_.look access boxes with
    | .error reason => reason
    | .ok _ => ""
  check "somebody hears which page lacks something" ((← said [page rule, page (rule ++ "\\special{\" nonsense}")]) ==
    "Something may be missing on page 2, because its PostScript ended early: an error called undefined in nonsense")
  check "even if all of them begin with it" ((← said [page (rule ++ "\\special{! userdict begin /bop-hook \\open nonsense \\close def end}"), page rule]) ==
    "Something may be missing on pages 1-2, because their PostScript ended early: an error called undefined in nonsense")
  check "and which files are missing" ((← said [page "\\special{psfile=none.eps}"]) == "there is no file none.eps, which the document asks for")
  let found := [← said [page "\\special{psfile=plot.eps}"], ← said [page "\\special{psfile=b.JPEG}"]]
  check "and which figures are not in PostScript" (found == ["plot.eps is really a PDF. Rename it to plot.pdf and compile with pdfLaTeX",
    "LaTeX cannot show b.JPEG, because it is a JPEG. Compile with pdfLaTeX"]) s!"{found}"

/-! ## Letters -/

/-- Everything that a page shows, with its place and its colour. -/
def shown (drawing : Drawing) : Array (String × List Float) :=
  let look (paint : Paint) : List Float := match paint with
    | .solid { red, green, blue, alpha } => [red, green, blue, alpha]
    | _ => []
  drawing.commands.filterMap fun command => match command with
    | .glyph glyph place paint => some ("a letter", ((drawing.glyphs.getD glyph default).outline.transform place).bounds.sides ++ look paint)
    | .fill path _ paint => some ("an area", path.bounds.sides ++ look paint)
    | .stroke path pen paint => match bar? path pen with
      | some bar => some ("an area", bar.sides ++ look paint)
      | none => some ("a line", path.bounds.sides ++ widthOf pen :: look paint)
    | .image _ place _ => some ("a picture", [place.a, place.b, place.c, place.d, place.e, place.f])
    | _ => none

/-- Letters, rules and drawings have to be at the same places. -/
def checkSame (name : String) (ours theirs : Drawing) : TestM Unit := do
  let (found, expected) := (shown ours, shown theirs)
  let different := (found.zip expected).findIdx? fun ((kind, place), (kind', place')) => kind != kind' || !areNear place place'
  check name (areNear [ours.width, ours.height] [theirs.width, theirs.height] && found.size == expected.size && different.isNone)
    s!"{found.size} and {expected.size} things, {different}: {repr (found[different.getD 0]?)} and {repr (expected[different.getD 0]?)}"

/-- What can stand around letters without changing how they look. PostScript shows them then. -/
def surroundings : List (String × String × String) := [
  ("in a procedure", "\\special{ps: \\open}", "\\special{ps: \\close exec}"),
  ("in the document's own way", "\\special{ps: /show \\open systemdict /show get exec \\close def}", "\\special{ps: currentdict /show undef}")]

def testLetters (access : Tex.FileAccess) : TestM Unit := do
  let text := "Vowels{\\greek\\char22\\char59\\char11} and\\kern5bp\\vrule width5bp height2bp\\raise4bp\\hbox{rules}"
  let first (content : String) : IO Drawing := return (← IO.ofExcept (← look access [page content])).getD 0 default
  let plain ← first text
  check "a page has letters" ((shown plain).size == 18) s!"{(shown plain).size}"
  for (name, before, after) in surroundings do checkSame s!"letters {name} are where they belong" (← first (before ++ text ++ after)) plain
  let failing := "\\special{ps: 9 dict begin gsave 1 0 0 setrgbcolor 2 2 scale nonsense grestore end}"
  let (printed, _) ← print access (← Dvips.Press.new) (← shipOut access [page (failing ++ text)])
  checkSame "letters stay as they are if a program before them fails" ((← draw printed).getD 0 default) plain
  let poor := { access with read := fun name => if name.endsWith ".pro" then return none else access.read name }
  check "without a drawing, nothing needs the files of dvips" ((← look poor [page text]) matches .ok _)

/-! ## Links -/

/-- Has PostScript tell the PDF something. -/
def tell (text : String) : String := "\\special{ps: [ " ++ text ++ " pdfmark}"

/-- A link with its lower left corner here, 36 points wide and 18 high. -/
def link (to : String) : String :=
  tell ("/Rect [ currentpoint 2 copy exch Resolution 2 div add exch Resolution 4 div sub ] /Subtype /Link " ++ to ++ " /ANN")

/-- What the links of a page cover, and where they lead. -/
def linksOf (drawing : Drawing) : List (List Float × LinkTarget) :=
  drawing.links.toList.map fun { x, y, width, height, target } => ([x, y, x + width, y + height].map (·.round), target)

/-- The bookmarks of a PDF with how deep they are, whether those below show, and where they lead. -/
partial def bookmarksOf (items : Array OutlineItem) (depth : Nat := 0) : List (Nat × String × Bool × Option LinkTarget) :=
  items.toList.flatMap fun { title, target, isOpen, children } => (depth, title, isOpen, target) :: bookmarksOf children (depth + 1)

def testLinks (access : Tex.FileAccess) : TestM Unit := do
  let first := link "/Dest /there" ++ link "/Page /Next /View [ /Fit ]" ++ link "/Action << /Subtype /URI /URI (https://example.org/(a)) >>" ++
    tell "/Title <D6> /Count 1 /Dest /there /OUT" ++ tell "/Title <FEFF010C> /Page 1 /View [ /FitH 290 ] /OUT"
  let second := tell "/Dest /there /View [ /XYZ 10 200 null ] /DEST" ++ tell "/Title (Old) /DOCINFO" ++ tell "/Title (New) /Producer (Other) /DOCINFO" ++
    tell "{Catalog} << /Lang (cs) >> /PUT" ++ "\\special{psfile=telling.eps}"
  let (printed, complaints) ← print access (← Dvips.Press.new) (← shipOut access [page first, page second])
  let pdf ← IO.ofExcept (Reader.ofBytes printed.write.pdf)
  let area := [10, 262, 46, 280]
  let expected := [[(area, .page 1 (some 100)), (area, .page 1 none), (area, .uri "https://example.org/(a)")], [(area, .page 1 none)]]
  let found := [0, 1].map (linksOf <| pdf.draw ·)
  check "links cover what programs say, and lead there" (complaints.isEmpty && found == expected) s!"{complaints} {repr found}"
  let expected := [(0, "Ö", true, some (.page 1 (some 100))), (1, "Č", false, some (.page 0 (some 10))), (0, "Last", false, some (.page 1 none))]
  let found := bookmarksOf pdf.outline
  check "bookmarks are in the order of the document, also those in a figure" (found == expected) s!"{repr found}"
  let info := pdf.file.getDict pdf.file.trailer "Info"
  let found := [info.get "Title", info.get "Producer", pdf.file.catalog.get "Lang"]
  check "a document can say something of itself, but its figures cannot" (found == ["New", "Typeproof", "cs"].map (.string ·.toUTF8))
    s!"{found.map (·.toBytes?.map Pdf.Syntax.latin1)}"

/-! ## A press that goes on -/

/-- Where the pictures of a page were read, as bytes on a line. -/
def picturePlaces (page : Tex.Page) : Array Nat :=
  ((Tex.spreadSources page.marks).foldl (init := (#[], 0)) fun (found, place) mark => match mark with
    | .source _ _ place => (found, place)
    | .image .. => (found.push place, place)
    | _ => (found, place)).1

def testPress (access : Tex.FileAccess) : TestM Unit := do
  let rule := "\\vrule width36bp height54bp"
  let box := "\\special{\" box}"
  let document ← shipOut access [page ("\\special{header=box.pro}\\special{background rgb 1 1 0}\\special{color push rgb 0 0 1}" ++ rule),
    page (rule ++ "\\special{color pop}" ++ box ++ link "/Dest /there" ++ link "/Page 1"), page (box ++ rule ++ tell "/Dest /there /DEST")]
  let press ← Dvips.Press.new
  let pdf ← IO.ofExcept (Reader.ofBytes (← print access press document).1.write.pdf)
  let whole := (Array.range pdf.pages.size).map pdf.draw
  check "a page has links" (whole.map (·.links.size) == #[0, 2, 0]) s!"{whole.map (·.links.size)}"
  for index in [0:3] do
    for (kind, press) in [("the same", press), ("another", ← Dvips.Press.new)] do
      let alone := Pdf.OnePage.ofLast { document with pages := document.pages.extract 0 (index + 1) } {}
      let (order, alone) ← Dvips.Order.ofDocument access alone (document.pages.extract 0 index)
      let written := (← press.printPage access order (← Pdf.Prepared.find access alone)).write.pdf
      let alone := (← IO.ofExcept (Reader.ofBytes written (rest := { index, named? := pdf.named? }))).draw 0
      check s!"page {index + 1} is the same by itself from {kind} press"
        (some (shown alone, linksOf alone) == whole[index]?.map fun whole => (shown whole, linksOf whole)) s!"{repr (linksOf alone)}"
  press.pages.set {}
  press.patience.set 0
  let (_, late) ← print access press document
  let (printed, complaints) ← print access press document
  check "pages that had no time left come the next time" (late ==
    #["Something may be missing on pages 1-3, because there was no time left for them. The next compile goes on with them"] &&
    complaints.isEmpty && (← draw printed).map shown == whole.map shown) s!"{late} {complaints}"
  /- From one document to the next, with what a press has to do again. -/
  let word (text : String) : String := "\\hbox to50bp{" ++ text ++ "\\hss}"
  let changes := [("letters", word "ab" ++ box, word "ac" ++ box, true), ("a drawing", word "ab" ++ box, word "ab" ++ "\\kern9bp" ++ box, false),
    ("letters in a procedure", "\\special{ps: \\open}" ++ word "ab" ++ "\\special{ps: \\close exec}", "\\special{ps: \\open}" ++ word "ac" ++ "\\special{ps: \\close exec}", true)]
  for (name, before, after, isKnown) in changes do
    let documents ← [before, after].mapM fun content => shipOut access [page ("\\special{header=box.pro}" ++ content)]
    let press ← Dvips.Press.new
    let keys ← documents.mapM fun document => do
      discard (print access press document)
      return (← press.pages.get).toList.map (·.1)
    let last := documents.getLastD default
    let (again, _) ← print access press last
    let (fresh, _) ← print access (← Dvips.Press.new) last
    check s!"the press knows {if isKnown then "a page" else "no page"} if {name} change" ((keys[0]? == keys[1]?) == isKnown)
    check s!"{name} change on the page" (again.write.pdf == fresh.write.pdf)
  let content := s!"\\special\{header=box.pro}ab{box}c{box}"
  let (printed, _) ← print access (← Dvips.Press.new) (← shipOut access [page content])
  let text := textOf [page content]
  let places := (picturePlaces (printed.document.pages.getD 0 default)).map fun place => (Pdf.Syntax.latin1 (text.toUTF8.extract place text.utf8ByteSize)).take 16 |>.copy
  check "a drawing leads to what draws it" (places == #["\\special{\" box}c", "\\special{\" box}}"]) s!"{places}"

/-! ## Documents -/

/-- A document with what TeX itself leaves to others: figures, colours, boxes that are turned, and a font without outlines. -/
def figures : String := r"\documentclass{article}
\usepackage{graphicx,xcolor}
\font\drawn=punk10
\begin{document}
\rotatebox{30}{Turned words}, \scalebox{1.5}[-1]{scaled ones} and \reflectbox{some in a mirror}.
\includegraphics[width=90bp,angle=20]{box.eps}
\includegraphics[viewport=0 0 20 30,clip]{box.eps}
\includegraphics[trim=10 10 0 0,clip,scale=2]{far.eps}
\colorbox{yellow}{\color{blue}Blue on yellow}, \fcolorbox[cmyk]{1,0,0,0}{0,0.2,0.4,0}{in a frame}, \textcolor[HTML]{A0B0C0}{and grey}.
{\drawn Drawn letters}
\begin{picture}(100,50)
\put(0,0){\line(3,2){60}} \put(30,30){\circle{20}} \put(70,20){\circle*{8}} \qbezier(0,0)(50,50)(100,0) \thicklines \put(10,5){\framebox(40,20){framed}}
\end{picture}
\end{document}
"

/-- A document with links and bookmarks. -/
def linked : String := r"\documentclass{article}
\usepackage[T1]{fontenc}
\usepackage[bookmarksnumbered,bookmarksopen]{hyperref}
\hypersetup{pdftitle={Größe}, pdfauthor={Łukasz Müller}}
\begin{document}
\section{Größe (und Maß)}\label{a}
See \ref{b} and \href{https://example.org/\%20a?b=c#d}{a page}.
\subsection{Příliš žluťoučký kůň}
\newpage
\section{Formulas such as $x^2$}\label{b}
Back to \hyperref[a]{the first one} or \url{https://example.org/~me}.
\end{document}
"

/-- What documents are told first if their links don't matter. `hyperref` breaks the lines of links elsewhere for `dvips`. -/
def withoutLinks : String := "\\PassOptionsToPackage{draft}{hyperref}"

/-- Compiles a document of a folder as often as it takes for its references to settle. -/
def compile (input : System.FilePath) (root : String) (options : Array String) (opening : String := "") : IO Reader := IO.FS.withTempDir fun output => do
  let trees := (← Tex.findTexLive).flatMap fun tree => #["--texmf", tree.toString]
  let mut said := ""
  for _ in [0:3] do
    let { stdout, .. } ← IO.Process.output {
      cmd := ((← IO.appPath).withFileName "leantex").toString, env := #[("SOURCE_DATE_EPOCH", some "1700000000")], args :=
        #["--input", input.toString, "--output", output.toString] ++ trees ++
          #["--format", ".lake/build/latex.fmt", "--before", opening] ++ options.push root } (some "")
    said := stdout
  let file := output / ((System.FilePath.mk root).withExtension "pdf")
  unless ← file.pathExists do throw (.userError s!"{root} has no PDF. {said}")
  IO.ofExcept (Reader.ofBytes (← IO.FS.readBinFile file))

def testDocument (input : System.FilePath) (root : String) : TestM Unit := do
  let pages (options : Array String) : IO (Array Drawing) := do
    let pdf ← compile input root options withoutLinks
    return (Array.range pdf.pages.size).map pdf.draw
  let (ours, theirs) := (← pages #["--dvi"], ← pages #[])
  check s!"{root} has as many pages from both" (ours.size == theirs.size) s!"{ours.size} and {theirs.size}"
  for ours in ours, theirs in theirs, index in [0:ours.size] do checkSame s!"page {index + 1} of {root} is the same from both" ours theirs

/-- pdfTeX's own links are as high as their line, and lead to a place that is a little higher. -/
def testHyperref (input : System.FilePath) (root : String) : TestM Unit := do
  let (ours, theirs) := (← compile input root #["--dvi"], ← compile input root #[])
  let page? (target : LinkTarget) : LinkTarget := match target with
    | .page index _ => .page index none
    | target => target
  let links (pdf : Reader) := (List.range pdf.pages.size).map fun index => (pdf.draw index).links.toList.map fun { x, width, target, .. } => (x, x + width, page? target)
  let (found, expected) := (links ours, links theirs)
  let isSame := found.flatten.length == 4 && found.map (·.map (·.2.2)) == expected.map (·.map (·.2.2)) &&
    (found.flatten.zip expected.flatten).all fun ((left, right, _), (left', right', _)) => areNear [left, right] [left', right']
  check s!"{root} has the same links from both" isSame s!"{repr found} and {repr expected}"
  let bookmarks (pdf : Reader) := (bookmarksOf pdf.outline).map fun (depth, title, isOpen, target?) => (depth, title, isOpen, target?.map page?)
  let (found, expected) := (bookmarks ours, bookmarks theirs)
  check s!"{root} has the same bookmarks from both" (found == expected && found.map (·.2.1) ==
    ["1 Größe (und Maß)", "1.1 Příliš žluťoučký kůň", "2 Formulas such as x2"]) s!"{repr found} and {repr expected}"
  let details (pdf : Reader) := ["Title", "Author", "Creator", "Producer"].map ((pdf.file.getDict pdf.file.trailer "Info").get ·)
  check s!"{root} says the same of itself from both" (details ours == details theirs)

def main (arguments : List String) : IO UInt32 := runTests do
  if let [folder, root] := arguments then testDocument folder root
  else
    let access := withFiles (← texLiveFiles)
    testSpecials access
    testPages access
    testLetters access
    testLinks access
    testPress access
    for root in ["article.tex", "packages.tex"] do testDocument "Tests/Sources" root
    IO.FS.withTempDir fun folder => do
      for (name, content) in ("figures.tex", figures.toUTF8) :: files do IO.FS.writeBinFile (folder / name) content
      testDocument folder "figures.tex"
      IO.FS.writeFile (folder / "linked.tex") linked
      testHyperref folder "linked.tex"
