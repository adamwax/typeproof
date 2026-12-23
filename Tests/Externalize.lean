import Pdf.Reader
import Tests.PdfDrawing
import Tests.Typesetting

/-!
Documents whose pictures become PDFs of their own, for which they run LaTeX on themselves. `leantex` does that itself, and in TeX
Live, `pdflatex` starts another `pdflatex`. Both have to leave the same files, and PDFs that look the same.
-/

open Tests

/-- How many commands a document has run. -/
def Tests.Result.commands (result : Result) : Nat := (result.log.splitOn "runsystem(").length - 1

/-- Checks that both programs leave the same for a document, after as many commands. -/
def compare (bench : Bench) (name document : String) (others : List (String × String) := []) (passes : Nat := 2) :
    TestM Unit := do
  let files := ("job.tex", document) :: others
  let (ours, theirs) ← IO.FS.withTempDir fun folder =>
    return (← bench.ours folder files passes, ← bench.theirs folder files passes (needsShell := true))
  checkResults name ours theirs
  check s!"{name}: the commands" (ours.commands == theirs.commands) s!"{ours.commands} should be {theirs.commands}"
  unless ← hasPoppler do return
  for (pdf, content) in ours.pdfs do
    let some expected := theirs.pdfs.lookup pdf | continue
    let pages := (← IO.ofExcept (Pdf.Reader.ofBytes expected)).pages.size
    for index in [0:pages] do
      let page := s!"{name}: page {index + 1} of {pdf}"
      checkPictures page (← popplerPicture expected index page) (← popplerPicture content index page) 10000

/-- A document with TikZ's library. -/
def document (body : String) (options : String := "") : String :=
  "\\documentclass{article}\n\\usepackage{pgfplots}\n\\pgfplotsset{compat=1.18}\n\\usepgfplotslibrary{external}\n"
    ++ s!"\\tikzexternalize{options}\n\\begin\{document}\n{body}\n\\end\{document}\n"

def picture (body : String) (options : String := "") : String :=
  s!"\\begin\{tikzpicture}{options}\n{body}\n\\end\{tikzpicture}\n"

/-- Pictures that refer to what comes later, and a text that refers to parts of a picture. These are pictures, too. -/
def references : String := String.join [
  "\\section{First}\n", picture "\\node[draw] (a) {Section~\\ref{last}, \\cite{knuth}};" "[baseline=(a.base)]",
  picture "\\begin{axis}[legend to name=common, width=5cm]\n\\addplot {x^2}; \\label{square} \\addlegendentry{square}\n\
    \\addplot {x}; \\addlegendentry{line}\n\\end{axis}",
  "The square is \\ref{square}, and this is the legend: \\ref{common}\n",
  "\\section{Last}\\label{last}\n\\begin{thebibliography}{9}\\bibitem{knuth} Knuth.\\end{thebibliography}"]

/-- Pictures with names of their own, and some that stay in the document. -/
def names : String := String.join [
  "\\tikzsetnextfilename{my-circle}\n", picture "\\draw (0,0) circle (1);", "\\tikz \\fill[red!50] (0,0) rectangle (1,1);\n",
  s!"\{\\tikzset\{external/export next=false}\n{picture "\\draw (0,0) -- (2,1);"}}\n",
  s!"\\tikzexternaldisable\n{picture "\\draw (0,0) -- (1,2);"}\\tikzexternalenable\n",
  "\\tikzsetfigurename{part_}\n", picture "\\draw[dashed] (0,0) -- (2,1);", picture "\\draw[dotted] (0,0) -- (2,1);"]

/-- Pictures with something wrong, the last one in a file of its own. -/
def mistakes : String := String.join [
  picture "\\draw (0,0) circle (1);", picture "\\draw (0,0) -- (2,1)\n  node[right] {A \\wrong label};",
  picture "\\draw (0,0) -- (1,1)\n\\draw (1,0) -- (0,1);", picture "\\input{inner}"]

/-- Boxes of the package `tcolorbox`. -/
def boxes : String := String.join [
  "\\documentclass{article}\n\\usepackage[external]{tcolorbox}\n\\tcbset{external/prefix=ext-}\n\\tcbEXTERNALIZE\n",
  "\\newtcbexternalizetcolorbox{ebox}{tcolorbox}{}{}\n\\begin{document}\nBefore.\n",
  "\\begin{ebox}{first}[title=A box]\nIn a box of its own.\n\\end{ebox}\n",
  "\\begin{tcbexternal}{second}\n\\begin{tcolorbox}[colback=red!10]\nAnother one.\n\\end{tcolorbox}\n\\end{tcbexternal}\n",
  "After.\n\\end{document}\n"]

/-- A picture that is a document. -/
def standalone : String := String.join [
  "\\documentclass[tikz]{standalone}\n\\begin{document}\n", picture "\\draw (0,0) circle (1) node {A circle};", "\\end{document}\n"]

def testDocuments (bench : Bench) : TestM Unit := do
  -- The third pass has nothing to run.
  compare bench "references" (document references) (passes := 3)
  compare bench "names" (document names "[prefix=figures/]") [("figures/about.txt", "")]
  compare bench "mistakes" (document mistakes) (passes := 1)
    [("inner.tex", "\\draw (0,0) -- (1,0);\n\\draw[no such key] (0,0) -- (1,1);\n")]
  compare bench "boxes" boxes
  compare bench "pictures that are documents" (others := [("picture.tex", standalone)]) <|
    "\\documentclass{article}\n\\usepackage[mode=buildnew]{standalone}\n\\usepackage{tikz}\n\\begin{document}\nBefore.\n\n\
      \\includestandalone{picture}\n\nAfter.\n\\end{document}\n"

def main : IO UInt32 := runTests <|
  ifInstalled ["pgfplots.sty", "tcolorbox.sty", "standalone.sty"] "pictures with PDFs of their own" (Bench.using testDocuments)
