import Tests.TexLive
import Tex.Live

/-!
The list of commands that `leantex` leaves for the editor, made from `Tests/Latex/commands.tex`:

    lake exe test-commands

It needs a TeX Live with the packages of that document, and the format that `lake exe latex-format` makes.
-/

open Tests
open System (FilePath)

/-- Commands and environments as the list must have them. -/
def expected : List String := [
  -- What the document defines, in all the ways there are
  "\\R", "\\norm{}", "\\inner[]{}{}", "\\vect{}", "\\starred{}{}", "\\onlyoptional[]", "\\nested{}", "\\half", "\\tr",
  "\\argmin", "\\abs*[]{}", "\\important{}", "\\pair*[]{}{}", "\\withdefault[]{}", "\\expandable{}{}", "\\old{}{}",
  "\\eps", "\\strong{}", "\\ifdraft",
  "\\begin{remark}{}", "\\begin{leaning}[]{}", "\\begin{fancy}[]{}", "\\begin{theorem}[]",
  -- LaTeX
  "\\section*[]{}", "\\footnote[]{}", "\\caption[]{}", "\\label[]{}", "\\textbf{}", "\\emph{}", "\\frac{}{}",
  "\\sqrt[]{}", "\\input{}", "\\item[]", "\\newcommand*{}[][]{}", "\\setcounter{}{}", "\\appendix", "\\alpha", "\\hat{}",
  "\\AtBeginDocument[]{}", "\\begin{itemize}", "\\begin{tabular}[]{}", "\\begin{document}",
  -- Packages
  "\\includegraphics*[]{}", "\\text{}", "\\operatorname*{}", "\\binom{}{}", "\\tag*{}", "\\begin{align*}",
  "\\begin{alignat}{}", "\\xrightarrow[]{}", "\\url{}", "\\href[]{}{}", "\\hyperlink{}{}", "\\autopageref*{}", "\\cref*{}"]

/-- What the list must not have: names that nobody can type, and names without a meaning. -/
def absent : List String := ["\\inner@part", "\\mispelt", "\\endremark", "\\@gobble", "\\begin{@float}"]

/-- Typesets the document, and returns the list of its commands. Its first line is not one of them. -/
def list (trees : Array FilePath) (output : FilePath) : IO (Array String) := do
  let build : FilePath := ".lake" / "build"
  let arguments := #["--input", ("Tests" / "Latex" : FilePath).toString, "--output", output.toString] ++
    trees.flatMap (#["--texmf", ·.toString]) ++ #["--format", (build / "latex.fmt").toString, "commands.tex"]
  discard <| IO.Process.output { cmd := (build / "bin" / "leantex").toString, args := arguments }
  IO.FS.lines (output / "commands.commands")

/-- What a line names, without the arguments. -/
def named (line : String) : String :=
  if line.startsWith "\\begin{" then (line.takeWhile (· != '}')).copy ++ "}"
  else "\\" ++ ((line.drop 1).takeWhile fun c => c.isAlpha || c == '@').copy

def testList : TestM Unit := do
  let trees ← Tex.findTexLive
  IO.FS.withTempDir fun output => do
    let lines := (← list trees output).drop 1
    for line in expected do
      let found := (lines.find? (named · == named line)).getD "nothing"
      check line (found == line) s!"the list has {found}"
    check "no name that nobody can type" (lines.all fun line => !absent.contains (named line))
    check "the next pass has the same commands" ((← list trees output).drop 1 == lines)
    let file := output / "commands.commands"
    let before := (← file.metadata).modified
    IO.sleep 20
    discard <| list trees output
    check "the list stays as it is when nothing changes" ((← file.metadata).modified == before)

def main : IO UInt32 := runTests do
  ifInstalled ["mathtools.sty", "cleveref.sty"] "the commands of a document" testList
