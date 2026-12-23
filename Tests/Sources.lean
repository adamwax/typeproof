import Font.Virtual
import Tests.TexLive
import Tex.Engine.Run
import Tex.Live
import Tex.Project

/-!
Checks where the marks on the pages say that each letter was read.

    lake exe test-sources [TREE]          checks the documents in `Tests/Sources`
    lake exe test-sources TREE DIR ROOT   says what the letters of a document lead to

`TREE` has the packages of TeX Live, which is the one on this computer if none is named. The format comes from
`lake exe latex-format`.

Letters and digits have to lead to themselves. The others, such as those of the word "Theorem", have to lead to what they come
from. After `\end{document}`, each document has a line for each group of them, with their text and what is at their place.
-/

open Tests Tex

/-- A letter or digit on a page, and the place that the marks give it. -/
structure Letter where
  page : Nat
  /-- The position of its glyph or word among the marks of the page. -/
  mark : Nat
  code : UInt8
  file : Nat
  line : Nat
  column : Nat

/-- Typesets a file as often as it takes for its references to settle, and returns its pages. It is for XeLaTeX if its first line says
so. -/
def typeset (tree input output root : String) : IO Document := do
  let isXeTeX := (← IO.FS.readFile s!"{input}/{root}").startsWith "% !TeX program = xelatex"
  let format ← IO.FS.readBinFile s!".lake/build/{if isXeTeX then "xelatex" else "latex"}.fmt"
  let files ← { input, output, root, trees := ← Trees.load [tree] true isXeTeX : Project }.access
  let pages ← IO.mkRef (default : Document)
  let job : Engine.Job := {
    config := { isXeTeX }
    files
    terminal := { write := fun _ => return, readLine := return none }
    format? := some format
    firstLine? := some root.toUTF8
    interaction? := some Engine.nonstopMode
    writePdf? := some fun document => do pages.set (← Font.expandVirtualFonts files document); return (.empty, #[])
    marksSources := true }
  for _ in [0:3] do discard job.run
  pages.get

/-- Whether the codes of a font for letters and digits are those of ASCII. -/
def isText (font : String) : Bool :=
  !["cmsy", "cmbsy", "cmex", "msam", "txsy", "txex", "pxsy", "pzd", "psy", "fmvr", "fontawesome", "rsfs", "wasy", "stmary", "eufm", "bbding",
    "line", "lcircle", "manfnt"].any (font.startsWith ·)

/-- The letters and digits of a document. -/
def lettersOf (document : Document) : Array Letter := Id.run do
  let mut found := #[]
  for (page, number) in document.pages.zipIdx do
    let mut (file, line, column) := (0, 0, 0)
    for (mark, index) in page.marks.zipIdx do
      match mark with
      | .source newFile newLine newColumn => (file, line, column) := (newFile, newLine, newColumn)
      | .glyph font code .. =>
        if code < 128 && (Char.ofNat code.toNat).isAlphanum && isText document.fonts[font]!.name then
          found := found.push { page := number + 1, mark := index, code, file, line, column }
        column := column + 1
      | .word _ _ _ { text, .. } =>
        let mut place := column
        for char in text do
          if char < 128 && (Char.ofNat char.toNat).isAlphanum then
            found := found.push { page := number + 1, mark := index, code := char.toUInt8, file, line, column := place }
          place := place + (Char.ofNat char.toNat).utf8Size
        column := column + mark.sourceSize
      | _ => column := column + mark.sourceSize
  return found

/-- The lines of a file, without the bytes that end them. -/
def linesOf (bytes : ByteArray) : Array ByteArray := Id.run do
  let mut lines := #[]
  let mut start := 0
  for k in [0:bytes.size] do
    if bytes[k]! == 10 then
      lines := lines.push (bytes.extract start k)
      start := k + 1
  return lines.push (bytes.extract start bytes.size)

/-- What a document's letters lead to: how many lead to themselves, and the groups of the others, with the source that they
lead to. Letters are in one group if they have the same place or are in one word of an OpenType font, which has only the place
of its first letter. -/
def survey (tree input root : String) : IO (Nat × Nat × Array (Nat × String × String)) := do
  let output := "/tmp/test-sources"
  IO.FS.createDirAll output
  let document ← typeset tree input output root
  let sources ← document.sources.mapM fun name => return linesOf (← IO.FS.readBinFile s!"{input}/{name}")
  let letters := lettersOf document
  let mut right := 0
  let mut groups := #[]
  let mut last? : Option Letter := none
  for letter in letters do
    let { page, mark, code, file, line, column } := letter
    let text := ((sources.getD file #[]).getD (line - 1) .empty).extract column (column + 60)
    if line > 0 && text.size > 0 && text[0]! == code then
      right := right + 1
      last? := none
    else
      let isNext := line > 0 && last?.any fun last =>
        (last.page, last.mark) == (page, mark) || (last.file, last.line, last.column) == (file, line, column)
      let letterText := (Char.ofNat code.toNat).toString
      if isNext then groups := groups.modify (groups.size - 1) fun (page, word, source) => (page, word ++ letterText, source)
      else groups := groups.push (page, letterText, if line == 0 then "nowhere" else Pdf.Syntax.latin1 text)
      last? := some letter
  return (right, letters.size, groups)

/-- What a document's own last lines say that the groups of its other letters lead to, each as a text and the beginning of the
source at its place. -/
def expectedGroups (text : String) : List (String × String) :=
  let lines := (text.splitOn "\n").dropWhile (· != "\\end{document}") |>.drop 1 |>.filter (!·.isEmpty)
  lines.map fun line => match line.splitOn ": " with
    | word :: source => (word, ": ".intercalate source)
    | [] => (line, "")

/-- Checks that every letter of a document in `Tests/Sources` leads to where it should. -/
def testDocument (tree root : String) : TestM Unit := do
  let input := "Tests/Sources"
  let (right, count, groups) ← survey tree input root
  let expected := expectedGroups (← IO.FS.readFile s!"{input}/{root}")
  check s!"{root} has letters that lead to themselves" (right > 0)
  check s!"{root} has all other groups" (groups.size == expected.length) s!"{groups.size}, not {expected.length}"
  for ((page, word, source), k) in groups.zipIdx do
    let (expectedWord, start) := expected[k]?.getD ("nothing", "")
    check s!"{root}, page {page}, {word}" (word == expectedWord && source.startsWith start)
      s!"it leads to {source}, but should be {expectedWord} at {start}"
  IO.println s!"{root}: {right} of {count} letters lead to themselves"

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [] | [_] =>
    let some tree := arguments.head? <|> (← findTexLive)[0]?.map (·.toString) | throw <| .userError "TeX Live is not installed."
    runTests do
      for (root, needed) in [("article.tex", []), ("journal.tex", []), ("beamer.tex", ["beamer.cls"]),
          ("packages.tex", ["tikz.sty", "enumitem.sty", "endnotes.sty"]), ("words.tex", ["fontspec.sty", "amsmath.sty"]),
          ("kept.tex", ["acronym.sty"])] do
        ifInstalled needed s!"the marks in {root}" (testDocument tree root)
  | [tree, input, root] =>
    let (right, count, groups) ← survey tree input root
    for (page, word, source) in groups do IO.println s!"page {page}: {word}: {source}"
    IO.println s!"{right} of {count} letters lead to themselves"
    return 0
  | _ => IO.eprintln "Usage: test-sources [TREE [DIR ROOT]]"; return 2
