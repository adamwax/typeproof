import Font.Tfm.PlToTf
import Pdf.Reader
import Pdf.Write
import Tests.TexLive
import Tex.Engine.Run

/-! Virtual fonts, and the way from a typeset page to a PDF and back. -/

open Font Tests

/-! ## Virtual fonts -/

/-- A number in as many bytes as `count` says. -/
def bigEndian (count : Nat) (value : Int) : List UInt8 :=
  (List.range count).reverse.map fun i => ((value % 256 ^ count).toNat / 256 ^ i).toUInt8

/-- A VF file. Its fonts have a number, a name, and a size, and its characters a code and commands. -/
def virtualFile (fonts : List (Nat × String × Int)) (packets : List (Nat × List UInt8)) : ByteArray :=
  let preamble := [247, 202, 4] ++ "made".toUTF8.toList ++ bigEndian 8 0
  let fonts := fonts.flatMap fun (number, name, size) =>
    (if number < 256 then 243 :: bigEndian 1 number else 244 :: bigEndian 2 number)
      ++ bigEndian 4 0 ++ bigEndian 4 size ++ bigEndian 4 0 ++ [0, name.length.toUInt8] ++ name.toUTF8.toList
  let packets := packets.flatMap fun (code, commands) =>
    let length := commands.length
    (if length < 242 then length.toUInt8 :: bigEndian 1 code ++ bigEndian 3 0
      else 242 :: bigEndian 4 length ++ bigEndian 4 code ++ bigEndian 4 0) ++ commands
  ⟨(preamble ++ fonts ++ packets ++ [248, 248]).toArray⟩

def showMark (document : Tex.Document) : Tex.Mark → String
  | .glyph font code x y =>
    let { name, size, .. } := document.fonts[font]!
    s!"{name} {size} {code} at {x} {y}"
  | .rule x y width height => s!"rule {width} {height} at {x} {y}"
  | .special x y content => s!"special {Pdf.Syntax.latin1 content} at {x} {y}"
  | _ => "something else"

/-- Fonts with sizes of `unity` have dimensions in scaled points that are the numbers in their files. -/
def unity : Int := 2 ^ 20

def half : Int := 2 ^ 19

/-- What commands draw for a character at `(1000, 2000)`. The first font has a letter 97 that is half as wide
as the font is high, and a letter 98 a quarter as wide. The virtual font `other` has 98 in the place of 97. -/
def packets : List (String × List UInt8 × List String) :=
  let long := "".pushn 'x' 300
  [ ("one letter", [97], [s!"base {unity} 97 at 1000 2000"]),
    ("two letters", [97, 128, 98], [s!"base {unity} 97 at 1000 2000", s!"base {unity} 98 at {1000 + half} 2000"]),
    ("a letter that does not move", [133, 97, 98], [s!"base {unity} 97 at 1000 2000", s!"base {unity} 98 at 1000 2000"]),
    ("moves to the right", [143, 5, 144, 255, 254, 97], [s!"base {unity} 97 at 1003 2000"]),
    ("moves that repeat", [148, 5, 154, 1, 0, 147, 152, 97, 147, 98],
      [s!"base {unity} 97 at 1522 2000", s!"base {unity} 98 at {1527 + half} 2000"]),
    ("moves down", [157, 7, 158, 255, 255, 97], [s!"base {unity} 97 at 1000 2006"]),
    ("moves down that repeat", [162, 7, 169, 1, 0, 0, 161, 166, 97], [s!"base {unity} 97 at 1000 133086"]),
    ("a place that comes back", [141, 148, 5, 97, 157, 9, 142, 147, 98],
      [s!"base {unity} 97 at 1005 2000", s!"base {unity} 98 at 1000 2000"]),
    ("rules", 132 :: bigEndian 4 20 ++ bigEndian 4 30 ++ 137 :: bigEndian 4 40 ++ bigEndian 4 50 ++ [97],
      ["rule 30 20 at 1000 2000", "rule 50 40 at 1030 2000", s!"base {unity} 97 at 1030 2000"]),
    ("a rule that only moves", 132 :: bigEndian 4 (-1) ++ bigEndian 4 30 ++ [97], [s!"base {unity} 97 at 1030 2000"]),
    ("another font", [178, 97, 98, 171, 97],
      [s!"base {half} 97 at 1000 2000", s!"base {half} 98 at {1000 + half / 2} 2000",
        s!"base {unity} 97 at {1000 + half / 2 + half / 4} 2000"]),
    ("a virtual font", [236, 1, 44, 157, 1, 97, 97],
      [s!"base {unity} 98 at 1000 2001", s!"base {unity} 98 at {1000 + half} 2001"]),
    ("a special", 143 :: 1 :: 240 :: bigEndian 2 300 ++ long.toUTF8.toList, [s!"special {long} at 1001 2000"]),
    ("nothing", [], []) ]

def testVirtualFonts : TestM Unit := do
  let letters (first second : String) := (plToTf s!"(DESIGNSIZE R 10) (CHARACTER D 97 (CHARWD R {first})) \
    (CHARACTER D 98 (CHARWD R {second}))".toUTF8).tfm
  let numbers := List.range packets.length
  let files : Tex.FileAccess := {
    read := fun name => return match name with
      | "made.vf" => some (virtualFile [(0, "base", unity), (7, "base", half), (300, "other", unity)]
        (numbers.zip (packets.map (·.2.1))))
      | "other.vf" => some (virtualFile [(0, "base", unity)] [(97, [98])])
      | "loop.vf" => some (virtualFile [(0, "loop", unity)] [(97, [97, 97])])
      | "base.tfm" => some (letters "0.5" "0.25")
      | "other.tfm" => some (letters "0.5" "0.5")
      | "loop.tfm" => some (letters "0" "0")
      | _ => none
    write := fun _ _ => pure () }
  let expand (font : Tex.FontUse) (code : Nat) : IO Tex.Document :=
    expandVirtualFonts files { fonts := #[font], pages := #[{ width := 0, height := 0, marks := #[.glyph 0 code.toUInt8 1000 2000] }] }
  let show_ (document : Tex.Document) := (document.pages.flatMap (·.marks)).toList.map (showMark document)
  for code in numbers, (name, _, expected) in packets do
    let found := show_ (← expand { name := "made", size := unity } code)
    check s!"a virtual font can have {name}" (found == expected) s!"{found}"
  let wide := show_ (← expand { name := "made", size := unity, expansion := 20 } 1)
  check "letters are further apart in a wider font"
    (wide == [s!"base {unity} 97 at 1000 2000", s!"base {unity} 98 at {1000 + half * 1020 / 1000} 2000"]) s!"{wide}"
  let wanted : Tex.FontUse := { name := "base", size := unity, extras := { attributes := "/X 1".toUTF8 } }
  for expansion in [0, 20] do
    let { fonts, pages, .. } ← expandVirtualFonts files {
      fonts := #[{ name := "made", size := unity, expansion }, wanted]
      pages := #[{ width := 0, height := 0, marks := #[.glyph 0 0 1000 2000] }] }
    let found := pages.flatMap (·.marks) |>.map fun mark => if let .glyph font .. := mark then fonts[font]! else default
    check s!"a virtual font that is {expansion} wider keeps what macros want of the font below" (found == #[{ wanted with expansion }])
  let missing := show_ (← expand { name := "made", size := unity } 200)
  check "a character that a virtual font lacks draws nothing" missing.isEmpty s!"{missing}"
  check "a font that is made of itself has an end" (!(← expand { name := "loop", size := unity } 97).pages.isEmpty)

/-! ## Pages -/

def coordinates (path : Pdf.Path) : Array Float :=
  path.flatMap fun
    | .move x y | .line x y => #[x, y]
    | .curve x₁ y₁ x₂ y₂ x y => #[x₁, y₁, x₂, y₂, x, y]
    | .close => #[]

/-- Whether two outlines differ by less than a hundredth of a point. -/
def isClose (a b : Pdf.Path) : Bool :=
  a.size == b.size && ((coordinates a).zip (coordinates b)).all fun (x, y) => (x - y).abs < 0.01

/-- Writes a page of letters from `cmr10`, upright, leaning, and in a virtual font, and reads it back. -/
def testPage : TestM Unit := do
  let texLive ← texLiveFiles
  let accented := virtualFile [(0, "cmr10", unity)] [(97, [141, 157, 100, 19, 142, 101])]
  let files := { texLive with read := fun name => if name == "accents.vf" then pure (some accented) else texLive.read name }
  let some program ← files.read "cmr10.pfb" | check "TeX Live has cmr10.pfb" false
  let .ok upright := Type1.parse program | check "cmr10.pfb can be read" false
  let leaning := upright.reshape 0.2 1.1
  let height := 200 * 65536
  let marks := "Hello, world".toUTF8.toList.zipIdx.flatMap fun (code, i) =>
    let x : Int := 65536 * 7 * i + 12345
    [Tex.Mark.glyph 0 code x 3000000, .glyph 1 code (x + 777) (5000000 + i)]
  let document : Tex.Document := {
    fonts := #[{ name := "cmr10", size := 655360 }, { name := "cmti10", size := 1000000 }, { name := "accents", size := 655360 },
      { name := "lost", size := 655360 }]
    pages := #[{ width := 300 * 65536, height, marks := marks.toArray.push (.glyph 2 97 4000000 7000000) }]
    extras := { fontMap := #[.line "=cmti10 CMR10 \" .2 SlantFont 1.1 ExtendFont \" <cmr10.pfb"] } }
  let { pdf, complaints, .. } ← Pdf.writeDocument files document
  check "every font of a page is found" complaints.isEmpty s!"{complaints}"
  let document ← expandVirtualFonts files document
  let expected := document.pages[0]!.marks.filterMap fun
    | .glyph font code x y => do
      let program := if document.fonts[font]!.name == "cmti10" then leaning else upright
      let outline ← (← program.outline? (upright.encoding[code.toNat]!)).toOption
      let point := 72 / 72.27 / 65536
      let size := Float.ofInt document.fonts[font]!.size * point
      let m := program.matrix.map (size * ·.toFloat)
      some (outline.path.transform
        { a := m[0], b := -m[1], c := m[2], d := -m[3], e := Float.ofInt x * point, f := Float.ofInt y * point })
    | _ => none
  check "a virtual font puts two glyphs on a page" (expected.size == 26) s!"{expected.size}"
  match Pdf.Reader.ofBytes pdf with
  | .error message => check "the PDF of a page can be read" false message
  | .ok reader =>
    let drawing := reader.draw 0
    let found := drawing.commands.filterMap fun
      | .glyph glyph place _ => some (drawing.glyphs[glyph]!.outline.transform place)
      | _ => none
    check "a PDF shows as many glyphs as the page has" (found.size == expected.size) s!"{found.size}"
    for ours in found, theirs in expected, i in [0:found.size] do
      check s!"glyph {i} of a page is the same in its PDF" (isClose ours theirs)
  let { complaints, .. } ← Pdf.writeDocument files { document with pages := #[{ width := 0, height, marks := #[.glyph 3 97 0 0] }] }
  check "a font without outlines is reported" (complaints == #["the font map has no entry for lost"]) s!"{complaints}"

/-- Where TeX Live's `pdftex` puts destinations with a margin, on a page as it is and on one that is turned by a quarter. -/
def testDestinations : TestM Unit := do
  let places (one two : String) : String :=
    s!"\\pdfdest name \{{one}} xyz\\pdfdest name \{{two}} fitr width 20bp height 10bp depth 4bp"
  let text := s!"\\catcode`\\\{=1 \\catcode`\\}=2 \\pdfoutput=1 \\batchmode \\pdfhorigin=0pt \\pdfvorigin=0pt
\\pdfpagewidth=100bp \\pdfpageheight=100bp \\pdfdestmargin=5bp
\\shipout\\hbox\{\\vrule height 30bp width 0pt \\kern 20bp {places "place" "area"}%
\\pdfsave\\pdfsetmatrix\{0 1 -1 0}{places "turned place" "turned area"}\\pdfrestore}
\\end"
  let found ← IO.mkRef ({ fonts := #[], pages := #[] } : Tex.Document)
  let files : Tex.FileAccess := {
    read := fun name => return if name == "text.tex" then some text.toUTF8 else none
    write := fun _ _ => return }
  let job : Tex.Engine.Job := {
    config := { initex := true }, files, firstLine? := some "*text.tex".toUTF8
    terminal := { write := fun _ => return, readLine := return none }
    writePdf? := some fun document => do found.set document; return (.empty, #[]) }
  discard job.run
  let reader ← IO.ofExcept (Pdf.Reader.ofBytes (← Pdf.writeDocument files (← found.get)).pdf)
  let cases : List (String × List Float) :=
    [("place", [20, 70]), ("area", [15, 61, 45, 85]), ("turned place", [15, 75]), ("turned area", [5, 65, 29, 95])]
  for (name, expected) in cases do
    let numbers := (reader.destinations.get.getD name .null).toItems.toList.filterMap (·.toFloat?)
    check s!"a destination is where pdfTeX has it: {name}" (numbers == expected) s!"{numbers}"

def main : IO UInt32 := runTests do
  testVirtualFonts
  testPage
  testDestinations
