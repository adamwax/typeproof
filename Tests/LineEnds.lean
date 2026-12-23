import Font.OpenType.LineEnds
import Pdf.Encoding
import Pdf.Syntax
import Tests.PdfSupport

/-!
Where a line can end in a text. Unicode's own test for its line breaking algorithm has a text on each line, with `÷` where a line can
end and `×` where it can't. `data/line-ends.txt` has random texts of the same form, each after a language, with what XeTeX makes
of them for `\XeTeXlinebreaklocale`. Another file of this kind can be given as the second argument.
-/

open Font.OpenType Tests

def readHex (text : String) : UInt32 :=
  text.toUTF8.foldl (init := 0) fun number byte => number * 16 + ((Pdf.Syntax.hexValue? byte).getD 0).toUInt32

def testFile (file : System.FilePath) : TestM Unit := do
  let mut count := 0
  for line in ← IO.FS.lines file do
    let line := (line.splitOn "#").headD ""
    let words := Pdf.words line
    let (locale, words) := if (words[0]?.getD "×") == "×" then ("", words) else (words[0]!, words.drop 1)
    let (marks, chars) := words.partition fun word => word == "÷" || word == "×"
    if chars.isEmpty then continue
    let ends := (List.range chars.size).filter fun i => i != 0 && marks[i]! == "÷"
    let found := (LineRules.ofLocale locale).lineEnds (chars.map readHex)
    count := count + 1
    check "lines can end there" (found == ends) s!"{line}\n{found}"
  IO.println s!"{count} texts in {file}"

def main (arguments : List String) : IO UInt32 := runTests do
  testFile ((← referenceFolder arguments) / "unicode" / "LineBreakTest.txt")
  testFile (arguments.getD 1 "Tests/data/line-ends.txt")
