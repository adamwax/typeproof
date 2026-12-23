import Font.OpenType.Sized
import Pdf.Measure
import Pdf.Reader
import Pdf.Sources
import Pdf.Write
import Tests.PdfDrawing
import Tests.PdfSupport
import Tests.TexLive
import Web.PageText

/-! Words in OpenType fonts, written into a PDF and read back. -/

namespace Tests

open Pdf Font.OpenType

/-- A length in PDF points, as TeX has it. -/
def points (length : Float) : Tex.Scaled := Measure.ofPoints length

def setWord (font : Tex.WordFont) (text : String) : IO Word := do
  let face ← IO.ofExcept (Face.ofBytes font.data font.number)
  return (SizedFont.make face "" font.options font.size).word (text.toList.toArray.map (·.val))

/-- How a word in a font with some options looks: the matrix of its glyphs in units of the font's size, their colour, and the width of
the line along their edges. -/
structure Look where
  options : Options
  matrix : Matrix := { d := -1 }
  color : Color := {}
  line? : Option Float := none

def looks : Array Look := #[
  { options := {} },
  { options := { extend := 1.3, slant := 0.2 }, matrix := { a := 1.3, c := 0.2, d := -1 } },
  { options := { letterspace := 10, color := some 0xff330033 }, color := { red := 1, green := 0.2, alpha := 0.2 } },
  { options := { embolden := 4, color := some 0x0000ffff }, color := { blue := 1 }, line? := some 0.482 },
  { options := {} },
  { options := { isVertical := true, extend := 0.9, slant := 0.1 }, matrix := { a := 0.1, b := -1, c := -0.9, d := 0 } },
  { options := { isVertical := true }, matrix := { a := 0, b := -1, c := -1, d := 0 } }]

/-- Glyphs stand where TeX put them, and look as the options of their font say. Text that runs down starts `top` above the baseline of
its first letter, in units of the font's size. TeX Live has the same places. -/
def testLooks (files : Tex.FileAccess) (name : String) (data : ByteArray) (top : Float) : TestM Unit := do
  let face ← IO.ofExcept (Face.ofBytes data)
  let size := 12
  let wordFonts : Array Tex.WordFont := looks.map fun { options, .. } => { file := name, data, size := points size, options }
  let words := (← wordFonts.mapM (setWord · "office")).mapIdx fun index word => (word, 20, 30 + 25 * index.toFloat)
  let { pdf, complaints, .. } ← writeDocument files {
    fonts := #[], wordFonts
    pages := #[{ width := points 200, height := points 200, marks := words.mapIdx fun index (word, x, y) => .word index (points x) (points y) word }] }
  check s!"{name} can be written" complaints.isEmpty s!"{complaints}"
  let drawing := (← IO.ofExcept (Reader.ofBytes pdf)).draw 0
  check s!"words in {name} have their text" (drawing.text.map (·.text) == looks.map fun _ => "office") s!"{drawing.text.map (·.text)}"
  let expected := (looks.zip words).flatMap fun ({ matrix, color, options, .. }, word, x, y) => word.glyphs.map fun glyph =>
    let { left, bottom, right, top := height } := (face.box? glyph.id).getD {}
    let length (units : Int) : Float := .ofInt units / face.unitsPerEm.toFloat
    let (left', up) := if options.isVertical then (length (face.advance glyph.id).toInt / 2, top) else (0, 0)
    let x := x + .ofInt glyph.x * 25 / 1644544 - size * (matrix.a * left' + matrix.c * up)
    let y := y + .ofInt glyph.y * 25 / 1644544 - size * (matrix.b * left' + matrix.d * up)
    ([size * matrix.a, size * matrix.b, size * matrix.c, size * matrix.d, x, y], [left, bottom, right, height].map fun side => length side.toInt, color)
  let found := drawing.commands.filterMap fun command => match command with
    | .glyph glyph { a, b, c, d, e, f } (.solid color) =>
      let { left, low, right, high } := (drawing.glyphs.getD glyph default).outline.bounds
      some ([a, b, c, d, e, f], [left, low, right, high], color)
    | _ => none
  let near (a b : List Float) : Bool := (a.zip b).all fun (a, b) => (a - b).abs < 0.013
  check s!"glyphs of {name} are where they should be, and what they should be"
    (found.size == expected.size && (found.zip expected).all fun ((place, box, color), (place', box', color')) =>
      near place place' && near box box' && color == color') s!"{repr (found.zip expected)}"
  let lines := drawing.commands.filterMap fun command => match command with
    | .stroke _ pen (.solid color) => some (pen.width, color)
    | _ => none
  check s!"only bold letters of {name} have a line around them"
    (lines == looks.flatMap fun { line?, color, .. } => line?.elim #[] fun line => .replicate 4 (line, color)) s!"{repr lines}"
  checkAgainstPoppler pdf #[drawing] #[(s!"a page of words in {name}", 500)]

/-- A word that one copies: the glyphs of Latin Modern that show it, how far they are above the line, and where in the text they start.
Letters are listed from left to right. -/
structure Copied where
  text : String
  glyphs : Array (GlyphId × Float × Nat)
  copy : String := text
  /-- What programs get that only know what single glyphs stand for. -/
  plain : String := copy

/-- Whether glyphs spell a word out by themselves depends on what they stand for elsewhere. A lone accent has a character of its own, a
glyph that only shows letters with others stands for what they leave, and the narrower one of two such glyphs for nothing. -/
def copiedWords : Array Copied := #[
  { text := "AA", glyphs := #[(27, 0, 0), (27, 0, 1)] }, { text := "Α", glyphs := #[(27, 0, 0)], plain := "A" },
  { text := "e", glyphs := #[(50, 0, 0)] }, { text := "é", glyphs := #[(50, 0, 0), (155, 0, 0)], plain := "e´" },
  { text := "é", glyphs := #[(50, 0, 0), (156, 0, 0)], plain := "e\u0301" }, { text := "ệ", glyphs := #[(50, 0, 0), (1, 0, 0)], plain := "e\u0323\u0302" },
  { text := "eA", glyphs := #[(50, 0, 0), (27, 3, 1)] }, { text := "ffi", glyphs := #[(123, 0, 0)] }, { text := "𝐀", glyphs := #[(40, 0, 0)] },
  { text := "", glyphs := #[(299, 0, 0)], copy := "€" }, { text := "", glyphs := #[(123, 0, 0)], copy := "ffi" }, { text := "", glyphs := #[(0, 0, 0)], copy := "\ufffd" },
  { text := "אב", glyphs := #[(35, 0, 1), (36, 0, 0)], copy := "בא" }, { text := "אב", glyphs := #[(35, 0, 0), (36, 0, 0)], copy := "בא" },
  { text := "\u0644\u0627", glyphs := #[(41, 0, 0)], copy := "\u0627\u0644" }, { text := "\u0628", glyphs := #[(4, 0, 0), (2, 0, 0)] }]

/-- One gets the text of a word by copying it, whatever its glyphs stand for elsewhere. Text that they don't spell out is beside them. -/
def testCopying (files : Tex.FileAccess) (font : Tex.WordFont) : TestM Unit := do
  let marks := copiedWords.mapIdx fun line { text, glyphs, .. } =>
    let glyphs := glyphs.mapIdx fun index (id, up, cluster) => { id, cluster, x := points (8 * index.toFloat), y := points (-up) }
    .word 0 (points 10) (points (20 * line.toFloat + 20)) { text := text.toList.toArray.map (·.val), glyphs, width := 0, height := 0, depth := 0 }
  let { pdf, .. } ← writeDocument files {
    fonts := #[], wordFonts := #[font], pages := #[{ width := points 100, height := points 400, marks, compress := false }] }
  let copies (pdf : ByteArray) : TestM (Array String) := do
    let spans := ((← IO.ofExcept (Reader.ofBytes pdf)).draw 0).text
    return copiedWords.mapIdx fun line _ => spans.foldl (init := "") fun copy { text, place, .. } =>
      if ((place.f - 20) / 20).round == line.toFloat then copy ++ text.replace " " "" else copy
  let found ← copies pdf
  check "words are copied as they were written" (found == copiedWords.map (·.copy)) s!"{found}"
  let hidden := (Syntax.latin1 pdf).replace "/ActualText" "/OtherText_"
  let found ← copies ⟨hidden.toList.toArray.map (·.toNat.toUInt8)⟩
  check "glyphs say what they stand for by themselves" (found == copiedWords.map (·.plain)) s!"{found}"
  let file ← IO.ofExcept (File.ofBytes pdf)
  check "programs that turn letters around get one character for a ligature" <| file.objects.fold (init := false) fun isThere _ object =>
    isThere || (Syntax.latin1 (file.streamData object.get)).contains "<0029> <FEFB>"

/-- However far words on a line are from each other, there is a space between them when they are copied, or a tab as in tables. -/
def testGaps (files : Tex.FileAccess) (font : Tex.WordFont) : TestM Unit := do
  let (one, two) := (← setWord font "one", ← setWord font "two")
  let marks := #[1, 5, 40].mapIdx fun line gap =>
    let y := points (20 * line.toFloat + 20)
    #[.word 0 (points 10) y one, .word 0 (points 10 + one.width + points (12 * gap)) y two]
  let { pdf, .. } ← writeDocument files {
    fonts := #[], wordFonts := #[font], pages := #[{ width := points 600, height := points 100, marks := marks.flatten }] }
  let { text, .. } := Web.PageText.ofSpans ((← IO.ofExcept (Reader.ofBytes pdf)).draw 0).text
  check "words far from each other are copied with a gap" (text == "one two\none\ttwo\none\ttwo") text
  if (← IO.Process.output { cmd := "which", args := #["pdftotext"] }).exitCode != 0 then return
  IO.FS.withTempDir fun directory => do
    IO.FS.writeBinFile (directory / "gaps.pdf") pdf
    let text ← run "pdftotext" #["-raw", "gaps.pdf", "-"] directory
    check "Poppler copies them with a space" (((text.replace "\x0c" "\n").splitOn "\n").take 3 == .replicate 3 "one two") text

/-- Sizes and looks of a font share its outlines, also in forms. What a PDF cannot have is left out. -/
def testSharedWordFonts (files : Tex.FileAccess) (font : Tex.WordFont) : TestM Unit := do
  let large := { font with size := points 20, options := { slant := 0.2 } }
  let broken : Tex.WordFont := { file := "folder/broken.ttf", data := "This is no font.".toUTF8, size := points 12 }
  let small ← setWord font "small"
  let form : Tex.Page := { width := points 100, height := points 30, marks := #[.word 1 0 (points 20) (← setWord large "large")] }
  let { pdf, complaints, .. } ← writeDocument files {
    fonts := #[], wordFonts := #[font, large, broken], extras := { objectCount := 1, forms := #[{ object := 1, page := form }] }
    pages := #[{ width := points 100, height := points 100, marks := #[
      .word 0 (points 10) (points 20) small, .word 2 (points 10) (points 40) small, .form 1 (points 10) (points 80)] }] }
  check "a font that is broken is missing" (complaints.size == 1 && (complaints[0]!.startsWith "a PDF cannot have the font broken.ttf (")) s!"{complaints}"
  let programs := (← IO.ofExcept (File.ofBytes pdf)).objects.fold (init := 0) fun count _ object =>
    if object.get.toDict.contains "FontFile3" then count + 1 else count
  check "a font is there once in all its sizes and looks" (programs == 1) s!"{programs} times"
  let found := ((← IO.ofExcept (Reader.ofBytes pdf)).draw 0).text.map fun { text, place, .. } => (text, (place.a * 10).round, (place.c * 10).round)
  check "the page and its form have their words" (found == #[("small", 120, 0), ("large", 200, 40)]) s!"{found}"

/-- Each letter of a word leads to its place in the source, also in text that runs down or to the left, and after a word that the PDF
cannot show. -/
def testWordSources (files : Tex.FileAccess) (font : Tex.WordFont) : TestM Unit := do
  let source := "ab ffix אב no"
  let broken : Tex.WordFont := { file := "broken.ttf", data := .empty, size := points 12 }
  let word (font column : Nat) (text : String) (glyphs : Array (GlyphId × Nat)) : Array Tex.Mark :=
    let glyphs := glyphs.mapIdx fun index (id, cluster) => { id, cluster, x := points (8 * index.toFloat), y := 0 }
    let text := text.toList.toArray.map (·.val)
    #[.source 0 1 column, .word font (points (10 * column.toFloat)) (points 20) { text, glyphs, width := 0, height := 0, depth := 0 }]
  let marks := word 1 0 "ab" #[(1, 0), (2, 1)] ++ word 0 3 "ffix" #[(123, 0), (50, 3)] ++ word 0 8 "אב" #[(35, 1), (36, 0)]
    ++ word 2 13 "no" #[(40, 0), (41, 1)]
  let { pdf, document, .. } ← writeDocument files {
    fonts := #[], wordFonts := #[font, broken, { font with options := { isVertical := true } }], sources := #["main.tex"]
    pages := #[{ width := points 200, height := points 100, marks }] }
  let places := (Sources.ofDocument document #[source.toUTF8]).pages.getD 0 default
  let found := ((← IO.ofExcept (Reader.ofBytes pdf)).draw 0).text.map fun { text, numbers, .. } =>
    (text, String.ofList (numbers.toList.map fun number => ((places.placeOf? number).bind (source.toList[·.position]?)).getD '?'))
  check "each letter of a word leads to its place in the source" (found == #[("ffix", "fffx"), ("בא", "בא"), ("no", "no")]) s!"{found}"

/-- The colour of a font is that of its words alone. What macros set after them stays. -/
def testWordColors (files : Tex.FileAccess) (plain : Tex.WordFont) : TestM Unit := do
  let letter ← setWord plain "n"
  let word (index font : Nat) : Tex.Mark := .word font (points (10 * index.toFloat)) (points 20) letter
  let marks := #[word 0 1, word 1 0, .directLiteral "0 1 0 rg".toUTF8, word 2 0, word 3 1, .directLiteral "0 0 1 rg".toUTF8, word 4 0,
    .glyph 0 65 (points 50) (points 20), word 6 1, .glyph 0 65 (points 70) (points 20)]
  let { pdf, .. } ← writeDocument files {
    fonts := #[{ name := "cmr10", size := points 10 }], wordFonts := #[plain, { plain with options := { color := some 0xff0000ff } }]
    pages := #[{ width := points 100, height := points 30, marks }] }
  let found := ((← IO.ofExcept (Reader.ofBytes pdf)).draw 0).commands.filterMap fun command => match command with
    | .glyph _ _ (.solid color) => some color
    | _ => none
  check "words have their own colour, or that of the page"
    (found == #[{ red := 1 }, {}, { green := 1 }, { red := 1 }, { blue := 1 }, { blue := 1 }, { red := 1 }, { blue := 1 }]) s!"{repr found}"

end Tests
