import Font.Type1.Cipher
import Pdf.Deflate
import Pdf.Reader
import Ps.Convert
import Ps.Document
import Tests.PdfFile
import Tests.PdfSupport

/-! EPS files turned into PDFs, and what PostScript programs print. -/

open Pdf Tests

/-! ## The language -/

/-- What programs print, as Ghostscript has it. Lines are separated by spaces here. -/
def printed : List (String × String × String) := [
  ("sums", "1 2 add = 3 4 mul = 7 2 idiv = -7 2 idiv = -7 2 mod = 1 3 div = 0.1 0.2 add = 5 2 div =", "3 12 3 -3 -1 0.333333 0.3 2.5"),
  ("large and small numbers", "1e10 = 1.5e-7 = 123456.7 = 0.0001 = 100000.0 = 1000000.0 = 16#FF = 8#777 =", "1e+10 1.5e-07 123457.0 0.0001 100000.0 1e+06 255 511"),
  ("functions", "45 sin = 90 cos = 1 1 atan = -1 0 atan = 2 0.5 exp = 100 log = 1 arcsin = 0.5 arccos =", "0.707107 0.0 45.0 270.0 1.41421 2.0 90.0 60.0"),
  ("the larger and the smaller of two", "3 5.0 min = 5 3.0 min = 3 5.0 max = 2 2.0 max =", "3 3.0 5.0 2"),
  ("rounding", "3.5 round = -3.5 round = 2.5 floor = -2.5 ceiling = -2.5 truncate = -3.7 cvi = (12.5) cvi =", "4.0 -3.0 2.0 -2.0 -2.0 -3 12"),
  ("bits", "5 3 and = 5 3 or = 5 3 xor = 5 not = 1 4 bitshift = true false or =", "1 7 6 -6 16 true"),
  ("all kinds of values", "[1 2 3] == {1 add /x (a\\(b) [3 {4}]} == /abc == (abc) cvn == true == null == 1 1.0 eq = /a (a) eq =",
    "[1 2 3] {1 add /x (a\\(b) [ 3 {4} ]} /abc /abc true null true true"),
  ("the stack", "1 2 3 4 5 5 2 roll count { = } repeat 1 2 3 3 -1 roll = = = 7 1 2 3 3 index = clear count =", "3 2 1 5 4 1 3 2 7 0"),
  ("procedures that call themselves", "/f { dup 1 gt { dup 1 sub f mul } if } def 10 f = /g { dup 2 lt { pop 1 } { dup 1 sub g exch 2 sub g add } ifelse } def 15 g =", "3628800 987"),
  ("loops", "0 1 3 { = } for 0 0.5 1 { = } for 5 -2 0 { = } for 2 { (x) = } repeat 0 { 1 add dup 10 eq { exit } if } loop =", "0 1 2 3 0.0 0.5 1.0 5 3 1 x x 10"),
  ("loops that end between two numbers", "0 1 2.5 { = } for 0 -1 -1.5 { = } for 0 1.0 1 { = } for", "0 1 2 0 -1 0.0 1.0"),
  ("arrays", "[1 2 3 4] { 2 mul = } forall [1 2 3] dup 0 99 put 0 get = [1 2 3 4] 1 2 getinterval == [5 6] aload pop = =", "2 4 6 8 99 [2 3] 6 5"),
  ("strings", "(ab) { = } forall (hello) 1 3 getinterval = (hello world) (o w) search { pop pop = } if clear (abc) (abd) lt = 255 16 10 string cvrs = 461 36 10 string cvrs = (ab) (cd) concatstrings =",
    "97 98 ell orld true FF CT abcd"),
  ("dictionaries", "<< /a 1 /b 2 >> dup /a get = length = /x 3 def 1 dict begin /x 4 def x = end x = /q where { pop (def) } { (undef) } ifelse =", "1 2 4 3 undef"),
  ("names that several dictionaries have", "/x 1 def << /x 2 >> begin x = << /x 3 >> begin x = end x = currentdict /x undef x = end x =", "2 3 2 1 1"),
  ("names whose dictionary is gone", "/d << /x 2 >> def d begin x = end { x } stopped = clear d begin x = end save /y 3 def y = restore { y } stopped =", "2 true 2 3 true"),
  ("tokens in a string", "(12 34 abc) token { = = } if (  ) token =", "12 34 abc false"),
  ("names that are looked up at once", "/x 10 def { //x x } == { 1 2 add } bind ==", "{10 x} {1 2 --add--}"),
  ("procedures that are bound once", "/a { { x } } bind def /x /add load def { //a } bind == /f { 0 exec } def /g { //f 1 pop } def //f 0 //g put { //g } bind pop", "{{{x}}}"),
  ("the file that it is in", "currentfile 5 string readstring\nabcde= = currentfile 4 string readhexstring 61 62 6364 = = currentfile 20 string readline\nthis is a line\n= =",
    "true abcde true abcd true this is a line"),
  ("endless calls that it stops", "/f { f 1 } def { f } stopped = $error /errorname get = { { f } exec } stopped =", "true execstackoverflow true"),
  ("errors that it catches", "{ 1 0 div } stopped = $error /errorname get = clear { foo } stopped = $error /errorname get = clear { (a) 1 add } stopped = $error /errorname get = clear { 1e38 10 mul } stopped = $error /errorname get = clear",
    "true undefinedresult true undefined true typecheck true undefinedresult"),
  ("whether a point is inside", "/box { 2 2 6 6 rectangle } def /rectangle { 4 2 roll moveto 1 index 0 rlineto 0 exch rlineto neg 0 rlineto closepath } def 0 0 10 10 rectangle 5 5 infill = 11 5 infill = 10 5 instroke = 5 5 instroke = box 5 5 infill = 5 5 ineofill = 1 1 ineofill = newpath 5 1 { 0 0 9 9 setbbox 0 0 moveto 9 0 lineto 9 9 lineto closepath } inufill =",
    "true false true false true false true true"),
  ("random numbers", "-5 srand rand = 2147483647 srand rand = 7 srand rand = rrand =", "100842 2147466840 117649 117649"),
  ("curves as lines", "/lines { flattenpath { pop pop } { exch = = } { } { (closed) = } pathforall } def 0 0 moveto 0 .1 .1 .1 .1 0 curveto closepath lines",
    "0.0 0.01875 0.05 0.075 0.1 0.01875 0.1 0.0 closed"),
  ("paths that are turned around", "/steps { { exch = = (move) = } { exch = = } { } { (closed) = } pathforall } def 1 2 moveto 3 4 lineto 5 6 lineto closepath 7 8 moveto 9 1 lineto reversepath steps",
    "9.0 1.0 move 7.0 8.0 5.0 6.0 move 3.0 4.0 1.0 2.0 closed"),
  ("what a restore brings back", "/a [1 2 3] def /s (abc) def save a 0 99 put s 0 120 put /a 5 def restore a 0 get = s =", "1 xbc")]

/-- What a program prints, and how it ends. -/
def outcomeOf (program : String) (work : Nat := Ps.mostWork) : Ps.Outcome × String :=
  let outlines := Ps.PrinterFont.all.foldl (init := {}) fun outlines font => outlines.insert font.name none
  let (outcome, s) := Ps.runOn program.toUTF8 Ps.usualBox { outlines } work
  (outcome, Syntax.latin1 s.around.said)

def testLanguage : TestM Unit := do
  for (name, program, expected) in printed do
    let (outcome, said) := outcomeOf program
    let said := " ".intercalate ((said.splitOn "\n").filter (!·.isEmpty))
    check s!"{name} give what they should" (said == expected && outcome matches .finished) s!"{said} instead of {expected}"

/-- Programs that ask for too much, or for what is not theirs. Each of them has to end soon. -/
def testLimits : TestM Unit := do
  let cases := [
    ("a loop without end", "{ } loop", "the program takes too long"),
    ("a path without end", "0 0 moveto { 1 1 rlineto } loop", "the program takes too long"),
    ("ever more arrays", "{ 10000 array } loop", "the program needs too much memory"),
    ("a string that is too long", "[ 100000 { 65535 string } repeat", "the program needs too much memory"),
    ("a procedure that only calls itself", "/f { f 1 } def f", "an error called execstackoverflow"),
    ("ever more values", "{ 1 } loop", "an error called stackoverflow in loop"),
    ("a file of the system", "(/etc/passwd) (r) file", "an error called undefinedfilename in file"),
    ("a glyph that shows itself", "8 dict begin /FontType 3 def /FontMatrix [1 0 0 1 0 0] def /Encoding [256 { /a } repeat] def /BuildGlyph { pop pop 1 0 setcharwidth 0 0 moveto (a) show } def currentdict end /F exch definefont setfont 0 0 moveto (a) show",
      "an error called execstackoverflow in show"),
    ("an error of its own", "/moan { /moan errordict /undefined get exec } def moan", "an error called undefined in moan")]
  for (name, program, expected) in cases do
    let reason := match (outcomeOf program 20000000).1 with
      | .refused reason => reason
      | .finished => "it finished"
      | .wants _ => "it wants something"
    check s!"{name} ends" (reason == expected) s!"{reason} instead of {expected}"

/-- An engine goes on with what a studio reads and waits with. If threads could get at that, Lean would copy all of it for each change. -/
def testThreads : TestM Unit := do
  let notes ← IO.mkRef #[0]
  let note : IO Unit := notes.modify (·.push 1)
  let studio : Ps.Studio := {
    read := fun _ => do note; return none
    supplies := ← IO.mkRef { files? := some {} }
    deadline? := some ((← IO.monoMsNow) + 60000)
    wait := fun task => do note; discard (IO.wait task) }
  discard (studio.runPrologue #["(none.pro) run".toUTF8])
  discard (studio.forPages (fun _ _ _ page => .ok page) (fun _ => false) #[1, 2, 3])
  let notes ← notes.swap #[]
  check "threads get nothing that an engine goes on with" (notes.size == 5 && isAlone notes) s!"{notes.size} notes"

/-! ## Pictures -/

def isNear (a b : Rectangle) : Bool :=
  let close (a b : Float) : Bool := (a - b).abs < 0.002
  close a.left b.left && close a.low b.low && close a.right b.right && close a.high b.high

/-- Everything red that a page shows, whether it is an area, a glyph, or a picture. -/
def redAreas (drawing : Drawing) : Array Rectangle := drawing.commands.filterMap fun command =>
  let isRed (paint : Paint) : Bool := match paint with
    | .solid color => color == { red := 1 }
    | _ => false
  match command with
  | .fill path _ paint => if isRed paint then some path.bounds else none
  | .glyph glyph place paint => if isRed paint then (drawing.glyphs[glyph]?).map fun glyph => (glyph.outline.transform place).bounds else none
  | .image image place _ =>
    match drawing.images[image]? with
    | some { data := .rgba pixels, .. } =>
      if (pixels.extract 0 4).data == #[255, 0, 0, 255] then some (({ left := 0, low := 0, right := 1, high := 1 } : Rectangle).transform place) else none
    | _ => none
  | _ => none

/-- Turns an EPS file into a PDF, and reads its page. No fonts are at hand. -/
def convert (file : ByteArray) : IO (Except String Drawing) := do
  match ← Ps.convert (fun _ => return none) file with
  | .error reason => return .error reason
  | .ok pdf => return (Reader.ofBytes pdf).map (·.draw 0)

/-- Checks that the only thing on the page of an EPS file is a red box, 30 points wide and 40 high. It has to be at
`(left, low)` on a page of some height. -/
def checkBox (name : String) (file : ByteArray) (left : Float := 10) (low : Float := 20) (height : Float := 300) : TestM Unit := do
  let expected : Rectangle := { left, low := height - low - 40, right := left + 30, high := height - low }
  let fault := match ← convert file with
    | .error reason => some reason
    | .ok drawing =>
      match redAreas drawing with
      | #[box] =>
        if drawing.height != height then some s!"the page is {drawing.height} high"
        else if isNear box expected then none else some s!"{repr box}"
      | boxes => some s!"{boxes.size} boxes among {drawing.commands.size} things"
  check name fault.isNone (fault.getD "")

def eps (program : ByteArray) (comments : String := "%%BoundingBox: 0 0 300 300\n") : ByteArray :=
  s!"%!PS-Adobe-3.0 EPSF-3.0\n{comments}%%EndComments\n1 0 0 setrgbcolor\n".toUTF8 ++ program

/-- Paints the red box. -/
def boxProgram : String := "10 20 30 40 rectfill"

/-- A font with a glyph that is as large as the box, for the letter A. `entries` say what draws it. -/
def font (entries : String) : String :=
  s!"12 dict begin /FontName /Box def /FontMatrix [1 0 0 1 0 0] def /FontBBox [0 0 30 40] def /Encoding 256 array def 0 1 255 \{ Encoding exch /.notdef put } for Encoding 65 /box put {entries} currentdict end /F exch definefont pop"

/-- Shows text in the font. -/
def showing (text : String := "(A)") (size : Nat := 1) : String := s!" /F {size} selectfont 10 20 moveto {text} show"

def drawnGlyph : String := "/FontType 3 def /BuildGlyph { pop pop 30 0 0 0 30 40 setcachedevice 0 0 30 40 rectfill } def"

/-- A TrueType font whose second glyph is as large as the box when a program shows it 1000 points large. -/
def trueTypeData : String :=
  s!"<{Syntax.latin1 (hex (lineFont #[(".notdef", []), ("box", [(0, 0), (30, 0), (30, 40), (0, 40)])] 1))}"

def testBoxes : TestM Unit := do
  let cases : List (String × String) := [
    ("a path", "10 20 moveto 30 0 rlineto 0 40 rlineto -30 0 rlineto closepath fill"),
    ("a rectangle", boxProgram),
    ("numbers packed into a string", "<95200004000A0014001E0028> rectfill"),
    ("a user path", "{ 10 20 40 60 setbbox 10 20 moveto 40 20 lineto 40 60 lineto 10 60 lineto closepath } ufill"),
    ("an encoded user path", "[[10 20 40 60 10 20 30 0 0 40 -30 0] <00010404040A>] ufill"),
    ("moved and scaled coordinates", "10 20 translate 3 4 scale 0 0 10 10 rectfill"),
    ("turned coordinates", "40 20 translate 90 rotate 0 0 40 30 rectfill"),
    ("the area of a line", "40 setlinewidth 10 40 moveto 40 40 lineto strokepath fill"),
    ("a colour by its hue", s!"0 1 1 sethsbcolor {boxProgram}"),
    ("a colour from a palette", s!"[/Indexed /DeviceRGB 1 <0000FFFF0000>] setcolorspace 1 setcolor {boxProgram}"),
    ("an ink", s!"[/Separation /Ink /DeviceRGB \{ 0 0 }] setcolorspace 1 setcolor {boxProgram}"),
    ("a transfer function", s!"\{ 1 exch sub } settransfer 0 1 1 setrgbcolor {boxProgram}"),
    ("a program in a string", s!"({boxProgram}) cvx exec"),
    ("an error that it catches", s!"\{ 1 0 div } stopped clear {boxProgram}"),
    ("a restore", s!"/box \{ {boxProgram} } def save /box \{ } def 0 setgray restore box"),
    ("a glyph that a program draws", font drawnGlyph ++ showing),
    ("a glyph with a colour of its own", s!"0 setgray {font "/FontType 3 def /BuildChar { pop pop 30 0 setcharwidth 1 0 0 setrgbcolor 0 0 30 40 rectfill } def"}" ++ showing),
    ("a TrueType glyph", font s!"/FontType 42 def /PaintType 0 def /sfnts [{trueTypeData}] def /CharStrings << /.notdef 0 /box 1 >> def" ++ showing (size := 1000)),
    ("a picture", "10 20 translate 30 40 scale 1 1 8 [1 0 0 -1 0 1] { <FF0000> } false 3 colorimage"),
    ("a picture that it kept", "gsave 5 5 translate 2 2 scale [ /_objdef {box} /BBox [0 0 15 20] /BP pdfmark 0 0 15 20 rectfill [ /EP pdfmark grestore 0 setgray 10 20 translate 2 2 scale [ {box} /SP pdfmark"),
    ("what follows a file for the PDF", s!"[ \{notes} currentfile 0 (END) /SubFileDecode filter /PUT pdfmark\nnot a program END {boxProgram}"),
    ("a picture in a dictionary", "/DeviceRGB setcolorspace 10 20 translate 30 40 scale << /ImageType 1 /Width 1 /Height 2 /BitsPerComponent 8 /Decode [0 1 0 1 0 1] /ImageMatrix [1 0 0 -2 0 2] /DataSource currentfile /ASCIIHexDecode filter >> image\nff0000 ff0000>")]
  for (name, program) in cases do checkBox s!"a box from {name} comes out" (eps program.toUTF8)
  let box := boxProgram.toUTF8
  let encrypted := Font.Type1.Cipher.encrypt Font.Type1.Cipher.privateKey ("salt".toUTF8 ++ box ++ " mark currentfile closefile\n".toUTF8)
  let packed : List (String × String × ByteArray) := [
    ("hexadecimal digits", "/ASCIIHexDecode filter cvx exec", hex box),
    ("Flate and ASCII85", "/ASCII85Decode filter /FlateDecode filter cvx exec", ascii85 (compress box)),
    ("run lengths", "/RunLengthDecode filter cvx exec", runLength box),
    ("LZW", "/LZWDecode filter cvx exec", lzw box 1),
    ("a part up to a mark", "0 (END) /SubFileDecode filter cvx exec", box ++ " END".toUTF8),
    ("an encrypted part", "eexec", encrypted),
    ("an encrypted part in hexadecimal", "eexec", (hex encrypted).extract 0 (2 * encrypted.size))]
  for (name, start, data) in packed do
    checkBox s!"a program in {name} runs" (eps (s!"currentfile {start}\n".toUTF8 ++ data ++ "\n0 setgray\n".toUTF8))

/-- What lets things through shine through in the PDF as well. -/
def testMixing : TestM Unit := do
  let program := "/box { 10 20 30 40 rectfill } def gsave .5 .setopacityalpha box .25 .setfillconstantalpha box grestore box /Multiply .setblendmode box"
  match ← convert (eps program.toUTF8) with
  | .error reason => check "things can let others through" false reason
  | .ok drawing =>
    let seen := drawing.commands.filterMap fun command => match command with
      | .fill _ _ (.solid color) => some s!"{color.alpha}"
      | .blend mode => some s!"{repr mode}"
      | _ => none
    check "things can let others through" (seen == #["0.500000", "0.250000", "1.000000", "Pdf.BlendMode.multiply", "1.000000"]) s!"{seen}"

/-- Fonts that are put together from others, and CIDFonts. -/
def testCompositeFonts : TestM Unit := do
  let parts := "/Other 9 dict begin /FontType 3 def /FontMatrix [1 0 0 1 0 0] def /Encoding [256 { /none } repeat] def /BuildGlyph { pop pop 0 0 setcharwidth 0 0 9 9 rectfill } def currentdict end definefont "
    ++ font drawnGlyph ++ " /F findfont 2 array astore"
  for (kind, entries, text) in [(2, "", "<0141>"), (3, "", "<FF0141>"), (4, "", "<C1>"), (5, "", "<00C1>"), (6, "/SubsVector <0010> def", "<51>"),
      (7, "", "<FF0141>"), (8, "", "<0E41>")] do
    checkBox s!"a font of others that maps them in way {kind} shows the right one"
      (eps s!"{parts} 9 dict begin /FDepVector exch def /Encoding [0 1] def /FontType 0 def /FontMatrix [1 0 0 1 0 0] def /FMapType {kind} def {entries} currentdict end /F exch definefont pop {showing text}".toUTF8)
  let start := "/CIDInit /ProcSet findresource begin 16 dict begin "
  let map (name entries : String) : String :=
    s!"{start} begincmap /CMapName /{name} def {entries} endcmap CMapName currentdict /CMap defineresource pop end end "
  let letters := "1 begincodespacerange <00> <FF> endcodespacerange 1 begincidrange <40> <43> 5 endcidrange"
  let cidFont (entries : String) : String :=
    s!"{start} /CIDFontName /Box def /CIDSystemInfo << /Registry (Own) /Ordering (Own) /Supplement 0 >> def /FontMatrix [1 0 0 1 0 0] def /FontBBox [0 0 30 40] def /CIDCount 7 def {entries} "
  let finish := "CIDFontName currentdict end /CIDFont defineresource pop end "
  let outlines := "/CIDFontType 0 def /CIDMapOffset 0 def /FDBytes 0 def /GDBytes 1 def /FDArray [<< /FontType 1 /PaintType 0 /FontMatrix [1 0 0 1 0 0] /Private << /BlueValues [] /lenIV -1 >> >>] def"
  let charstring := "8BA90D8B8B15A906B3076D06090E"
  let filed := cidFont s!"{outlines} /GlyphDirectory << 6 <{charstring}> >> def" ++ finish
  let compose := "/F /Letters [/Box] composefont pop"
  let cases : List (String × String) := [
    ("outlines in a dictionary", s!"{filed} {map "Letters" letters} {compose} {showing}"),
    ("outlines that follow", cidFont s!"{outlines} (Hex) 22 StartData 0808080808080816 {charstring} >" ++ s!"{map "Letters" letters} {compose} {showing}"),
    ("a procedure", cidFont "/CIDFontType 1 def /BuildGlyph { exch pop 6 eq { 30 0 0 0 30 40 setcachedevice 0 0 30 40 rectfill } { 0 0 setcharwidth 0 0 9 9 rectfill } ifelse } def"
      ++ s!"{finish} {map "Letters" letters} {compose} {showing}"),
    ("TrueType outlines", cidFont s!"/CIDFontType 2 def /GDBytes 2 def /CIDMap <0000000000000000000000000001> def /sfnts [{trueTypeData}] def"
      ++ s!"{finish} {map "Letters" letters} {compose} {showing (size := 1000)}"),
    ("a map that builds on another", s!"{filed} {map "Others" letters} {map "Letters" "/Others usecmap"} {compose} {showing}"),
    ("nothing but its name", s!"{filed} {map "Letters" letters} /Box-Letters 1 selectfont 10 20 moveto (A) show"),
    ("text that runs down", cidFont s!"{outlines} /GlyphDirectory << 6 <{charstring}> >> def /Metrics2 << 6 [0 -50 15 40] >> def"
      ++ s!"{finish} {map "Letters" s!"/WMode 1 def {letters}"} {compose} /F 1 selectfont 25 60 moveto (A) show"),
    ("its number", s!"{filed} /Box /CIDFont findresource setfont 10 20 moveto 6 glyphshow"),
    ("its path", s!"{filed} {map "Letters" letters} {compose} /F 1 selectfont 10 20 moveto \{ pop pop pop (\\006) false charpath } (A) cshow fill")]
  for (name, program) in cases do checkBox s!"a character comes out from {name}" (eps program.toUTF8)

/-- Where a file says that its picture is. -/
def testBoundingBoxes : TestM Unit := do
  let box := boxProgram.toUTF8
  checkBox "the page begins where the bounding box does" (eps box "%%BoundingBox: -10 -20 290 280\n") 20 40
  checkBox "a bounding box can come at the end" (eps (box ++ "\n%%Trailer\n%%BoundingBox: 0 0 300 300\n".toUTF8) "%%BoundingBox: (atend)\n")
  checkBox "a bounding box with fractions counts" (eps box "%%BoundingBox: 0.5 0.5 300.5 300.5\n") 9.5 19.5
  checkBox "the first bounding box counts" (eps box "%%BoundingBox: 0 0 300 300\n%%BoundingBox: 0 0 9 9\n")
  checkBox "a document inside has a bounding box of its own"
    (eps ("%%BeginDocument: a.eps\n%%BoundingBox: 0 0 9 9\n%%EndDocument\n".toUTF8 ++ box ++ "\n%%BoundingBox: 0 0 300 300\n".toUTF8) "%%BoundingBox: (atend)\n")
  checkBox "lines can end as on old Macintoshes" ("%!PS\r%%BoundingBox: 0 0 300 300\r1 0 0 setrgbcolor\r".toUTF8 ++ box)
  checkBox "a file without a bounding box gets a whole page" (eps box "") 10 20 792
  let little (value : Nat) : ByteArray := ⟨(Array.range 4).map fun index => (value / 256 ^ index).toUInt8⟩
  let program := eps box
  checkBox "a file for Windows can have a preview"
    (⟨#[0xc5, 0xd0, 0xd3, 0xc6]⟩ ++ little 40 ++ little program.size ++ little 0 ++ little 0 ++ little 30 ++ little 10 ++ zeros 12 ++ program ++ "junk".toUTF8)
  let pdf := fileOf (book #[(s!"1 0 0 rg 10 20 30 40 re f", "")])
  checkBox "a PDF that goes by the name of an EPS file stays as it is" pdf

/-- Text in a font that the file only names. -/
def testText : TestM Unit := do
  match ← convert (eps "/Times-Roman 20 selectfont 10 20 moveto (Hello, ) show 0 10 rmoveto (World) show".toUTF8) with
  | .error reason => check "text comes out" false reason
  | .ok drawing =>
    let spans := drawing.text.map fun span => (span.text, span.place.e, span.place.f)
    let width : Float := (722 + 444 + 278 + 278 + 500 + 250 + 250) * 0.02
    let isRight := match spans with
      | #[(first, x, y), (second, u, v)] =>
        first.trimAscii.toString == "Hello," && second == "World" && x == 10 && y == 280 && (u - 10 - width).abs < 0.01 && (v - 270).abs < 0.01
      | _ => false
    check "text comes out" isRight s!"{spans}"

def main : IO UInt32 := runTests do
  testLanguage
  testLimits
  testThreads
  testBoxes
  testMixing
  testCompositeFonts
  testBoundingBoxes
  testText
