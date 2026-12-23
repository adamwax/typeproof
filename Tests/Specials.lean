import Pdf.Reader
import Pdf.Write
import Tests.PdfSupport
import Tests.TexLive
import Tex.Engine.Run

/-! What documents for XeTeX ask of its PDF driver by `\special`. -/

open Tests Tex

/-- The PDF of a page with some text in Latin Modern, as XeTeX sets it. -/
def typeset (files : FileAccess) (text : String) : IO ByteArray := do
  let source := "\\catcode`\\{=1 \\catcode`\\}=2 \\font\\lm=\"[lmroman10-regular.otf]\" \\shipout\\hbox{\\lm " ++ text ++ "}\\end"
  let written ← IO.mkRef ByteArray.empty
  let job : Engine.Job := {
    config := { initex := true, isXeTeX := true }
    files := { files with
      read := fun name => if name == "text.tex" then return some source.toUTF8 else files.read name
      write := fun name bytes => if name == "text.pdf" then written.set bytes else return }
    terminal := { write := fun _ => return, readLine := return none }
    firstLine? := some "*text.tex".toUTF8
    interaction? := some Engine.nonstopMode
    writePdf? := some fun document => do
      let { pdf, complaints, .. } ← Pdf.writeDocument files document
      return (pdf, complaints) }
  discard job.run
  written.get

/-- A document can say what copies get in place of a text. Poppler has to find that where the text is. -/
def testMarkedText (files : FileAccess) : TestM Unit := do
  for special in ["content", "literal", "literal direct", "code"] do
    let marked := s!"\\special\{pdf:{special} /Span<</ActualText(two)>>BDC}x\\special\{pdf:{special} EMC}"
    let pdf ← typeset files s!"one\\kern9pt {marked}\\kern9pt three"
    let words := String.join (((← IO.ofExcept (Pdf.Reader.ofBytes pdf)).draw 0).text.toList.map (·.text))
    check s!"pdf:{special} can say what a text stands for" (words == "one two three") words
    IO.FS.withTempDir fun folder => do
      IO.FS.writeBinFile (folder / "text.pdf") pdf
      let text ← run "pdftotext" #["-layout", "-nopgbrk", "text.pdf", "-"] folder
      check s!"Poppler finds the text of pdf:{special} in its place" (text == "one two three\n") text.quote

/-- Fonts of TeX have names for their glyphs that only TeX's list knows, and some that are not even in that one, such as `mapsto`. -/
def testGlyphNames (files : FileAccess) : TestM Unit := do
  let pdf ← typeset files "\\font\\signs=cmsy10 \\signs \\char104 \\char55 \\char105 \\font\\letters=cmmi10 \\letters \\char30"
  IO.FS.withTempDir fun folder => do
    IO.FS.writeBinFile (folder / "text.pdf") pdf
    let text ← run "pdftotext" #["-raw", "-nopgbrk", "text.pdf", "-"] folder
    check "Poppler knows what glyphs of TeX fonts stand for" (["⟨", "⟩", "ϕ"].all (text.contains ·)) text.quote

/-- A link is as high as the font's table `hhea` says. XeTeX's words have their height from another table if the font asks for that. -/
def testLinks (files : FileAccess) : TestM Unit := do
  let link := "\\special{pdf:bann<</Type/Annot/Subtype/Link/A<</S/URI/URI(https://ctan.org)>>>>}x\\special{pdf:eann}"
  let pdf ← typeset files ("\\font\\mono=\"[AtkinsonHyperlegibleMono-Bold.otf]\" at 100bp \\mono " ++ link)
  let heights := ((← IO.ofExcept (Pdf.Reader.ofBytes pdf)).draw 0).links.map (·.height.round)
  check "a link has the height of a line" (heights == #[96]) s!"{heights}"

def main : IO UInt32 := runTests do
  let files ← texLiveFiles
  testMarkedText files
  testGlyphNames files
  testLinks files
