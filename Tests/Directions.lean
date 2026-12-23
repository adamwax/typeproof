import Font.Tfm.PlToTf
import Tests.PdfSupport
import Tex.Engine.Run

/-!
Text from right to left. Every character of the font `grid` is one em wide, so that a page can be written down as lines of
text. The lines here are those of TeX Live's `pdftex`.
-/

open Tests Tex

/-- The letters from `a` to `z`, and an `F` that stands for `fi`. -/
def grid : ByteArray :=
  let letters := (List.range 26).map (97 + ·) ++ [70]
  (Font.plToTf (s!"(DESIGNSIZE R 10) (FONTDIMEN (SPACE R 1) (QUAD R 1) (PARAMETER D 22 R 0)) \
    (LIGTABLE (LABEL C f) (LIG C i C F) (STOP)) "
    ++ " ".intercalate (letters.map fun code => s!"(CHARACTER D {code} (CHARWD R 1) (CHARHT R 1))")).toUTF8).tfm

def em : Scaled := 10 * 65536

/-- What a page shows. A rule is a row of `_`. -/
def linesOf (page : Page) : List String :=
  let column (x : Scaled) := ((x + em / 2) / em).toNat
  let cells := page.marks.toList.flatMap fun
    | .glyph _ code x y => [(y, column x, Char.ofNat code.toNat)]
    | .rule x y width _ => (List.range (column width)).map fun i => (y, column x + i, '_')
    | _ => []
  let rows := (cells.map (·.1)).eraseDups.mergeSort (· ≤ ·)
  rows.map fun row =>
    let cells := (cells.filter (·.1 == row)).mergeSort (·.2.1 ≤ ·.2.1)
    cells.foldl (fun line (_, column, c) => (line.pushn ' ' (column - line.length)).push c) ""

def preamble : String := "\\catcode`\\{=1 \\catcode`\\}=2 \\catcode`\\#=6 \\catcode`\\$=3 \\TeXXeTstate=1
  \\pdfoutput=1 \\pdfhorigin=0pt \\pdfvorigin=0pt \\font\\grid=grid \\grid
  \\textfont2=\\grid \\scriptfont2=\\grid \\scriptscriptfont2=\\grid \\textfont3=\\grid \\scriptfont3=\\grid \\scriptscriptfont3=\\grid
  \\baselineskip=10pt \\pretolerance=10000 \\hbadness=10000 \\vbadness=10000 \\parfillskip=0pt plus 1fil "

/-- Typesets a text, and returns the pages and the log. -/
def typeset (text : String) : IO (List (List String) × String) := do
  let pages ← IO.mkRef #[]
  let log ← IO.mkRef ByteArray.empty
  let job : Engine.Job := {
    config := { initex := true }
    files := {
      read := fun name => return match name with
        | "text.tex" => some (preamble ++ text ++ "\\end").toUTF8
        | "grid.tfm" => some grid
        | _ => none
      write := fun name bytes => if name == "text.log" then log.set bytes else return }
    terminal := { write := fun _ => return, readLine := return none }
    firstLine? := some "*text.tex".toUTF8
    interaction? := some Engine.nonstopMode
    writePdf? := some fun document => do pages.set document.pages; return (.empty, #[]) }
  discard job.run
  return ((← pages.get).toList.map linesOf, String.fromUTF8! (← log.get))

/-- What is wrong with the ends of directions, if anything is, comes last. -/
def cases : List (String × String × List String × String) := [
  ("words between others", "\\hbox{abc \\beginR def ghi\\endR\\ jkl}", ["abc ihg fed jkl"], ""),
  ("other words among those", "\\hbox{ab \\beginR cd \\beginL ef gh\\endL\\ ij\\endR\\ kl}", ["ab ji ef gh dc kl"], ""),
  ("a ligature", "\\hbox{a\\beginR bfic\\endR d}", ["acFbd"], ""),
  ("a box", "\\hbox{\\beginR ab \\hbox{cd ef} gh\\endR}", ["hg fe dc ba"], ""),
  ("a box in the other direction", "\\hbox{\\beginR ab \\hbox{\\beginL cd ef\\endL} gh\\endR}", ["hg cd ef ba"], ""),
  ("glue that stretches", "\\hbox to 12em{a\\hfil\\beginR bc\\hfil de\\endR\\hfil f}", ["a  ed  cb  f"], ""),
  ("leaders", "\\hbox{\\beginR ab\\leaders\\hbox{xy}\\hskip7em cd\\endR}", ["dc yxyxyxba"], ""),
  ("centered leaders", "\\hbox{\\beginR ab\\cleaders\\hbox{xy}\\hskip8em cd\\endR}", ["dcyxyxyxyxba"], ""),
  ("a rule", "\\hbox{\\beginR ab\\vrule height1pt width2em cd\\endR}", ["dc__ba"], ""),
  ("lines", "\\vbox{\\hsize=9em\\noindent ab \\beginR cd ef gh ij kl\\endR\\ mn\\par}", ["ab fe dc", "lk ji hg", "mn"], ""),
  ("a paragraph", "\\vbox{\\hsize=9em\\noindent\\beginR ab cd ef gh ij kl\\par}", ["fe dc ba", " lk ji hg"], ""),
  ("a vbox", "\\hbox{a\\beginR b\\vbox{\\hbox{cd}\\moveright1em\\hbox{ef}\\hrule height1pt width3em \\kern9pt\\hbox{ghij}}k\\endR}",
    ["    dc", "   fe", "   ___", "akjihgb"], ""),
  ("leaders in a vbox", "\\hbox{\\beginR a\\vbox to 30pt{\\hbox{bcd}\\leaders\\hbox{xy}\\vfil}e\\endR}",
    [" dcb", "  yx", "e yxa"], ""),
  ("a display", "\\vbox{\\hsize=11em\\noindent\\beginR ab cd$$\\hbox{xyz}$$ef gh\\par}", ["      dc ba", "    xyz", "      hg fe"], ""),
  ("an end that is missing", "\\vbox{\\hsize=11em\\noindent ab \\beginR cd ef\\TeXXeTstate=0 \\par}", ["ab    fe dc"],
    "1 missing, 0 extra"),
  ("an end too many", "\\hbox{ab \\beginR cd\\endR\\endR\\ ef}", ["ab dc ef"], "0 missing, 1 extra") ]

def main : IO UInt32 := runTests do
  for (name, text, lines, problem) in cases do
    let (pages, log) ← typeset s!"\\shipout{text}"
    check s!"right-to-left text can have {name}" (pages == [lines]) s!"{pages}"
    let reports := (log.splitOn "\\endL or \\endR problem (").drop 1 |>.map fun rest => (rest.splitOn ")")[0]!
    check s!"problems are reported with {name}" (reports == if problem.isEmpty then [] else [problem]) s!"{reports}"
