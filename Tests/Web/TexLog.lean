import Tests.Web.Check
import Web.TexLog

open Web

namespace WebTests

def sampleLog : String := "This is pdfTeX, Version 3.141592653 (preloaded format=pdflatex)
entering extended mode
**main.tex
(./main.tex
LaTeX2e <2025-11-01>
(/usr/local/texlive/texmf-dist/tex/latex/base/article.cls
Document Class: article 2025/01/22 v1.4n Standard LaTeX document class
(/usr/local/texlive/texmf-dist/tex/latex/base/size10.clo))
(./chapters/intro.tex
! Undefined control sequence.
l.7 some \\foo
             bar
The control sequence at the end of the top line
of your error message was never \\def'ed.

) (a remark in brackets) (./chapters/method.tex

LaTeX Warning: Reference `fig:x' on page 1 undefined on input line 12.


Package hyperref Warning: Token not allowed in a PDF string (Unicode):
(hyperref)                removing `math shift' on input line 44.

Overfull \\hbox (15.2pt too wide) in paragraph at lines 23--25
[]\\OT1/cmr/m/n/10 text
 []

)
! LaTeX Error: Environment itemze undefined.

See the LaTeX manual or LaTeX Companion for explanation.
Type  H <return>  for immediate help.
 ...

l.31 \\begin{itemze}

Underfull \\vbox (badness 10000) has occurred while \\output is active []

! ==> Fatal error occurred, no output PDF file produced!
)
"

/-- What the log of a document says about a picture that is to have a PDF of its own. Its error is in line 13. -/
def pictureProblem : String := "This is Typeproof TeX, Version 3.141592653 (preloaded format=pdflatex)
**main.tex
(./main.tex
! Package tikz Error: Sorry, the system call 'pdflatex -shell-escape -halt-on-e
rror -interaction=batchmode -jobname \"main-figure0\" \"\\def\\tikzexternalrealjob{m
ain}\\input{main}\"' did NOT result in a usable output file 'main-figure0' (expec
ted one of .pdf:.jpg:.jpeg:.png:). If you continue now, I'll try to typeset the
 picture.

See the tikz package documentation for explanation.
Type  H <return>  for immediate help.
 ...                                              
                                                  
l.14 \\end{tikzpicture}
                      
! Undefined control sequence.
l.1 ... \\draw (0,0) -- (2,1) node[right] {A \\wrong
                                                   label};
l.14 \\end{tikzpicture}
                      
The control sequence at the end of the top line
of your error message was never \\def'ed.

LaTeX Warning: Reference `fig:x' on page 1 undefined on input line 20.

)
"

/-- The log of that picture, which has none of the text around it. -/
def pictureLog : String := "This is Typeproof TeX, Version 3.141592653 (preloaded format=pdflatex)
**\\def\\tikzexternalrealjob{main}\\input{main}
(./main.tex

LaTeX Warning: Reference `fig:x' on page 1 undefined on input line 13.

! Undefined control sequence.
l.13     node[right] {A \\wrong
                               label}; 
Here is how much of TeX's memory you used:

!  ==> Fatal error occurred, no output PDF file produced!
"

def texLogTests : Check Unit := do
  expect "problems in a log" (TexLog.problems sampleLog) #[
    { severity := .error, file := some "chapters/intro.tex", line := some 7
      message := "Undefined control sequence.", excerpt := "some \\foo" },
    { severity := .warning, file := some "chapters/method.tex", line := some 12
      message := "Reference `fig:x' on page 1 undefined" },
    { severity := .warning, file := some "chapters/method.tex", line := some 44
      message := "hyperref: Token not allowed in a PDF string (Unicode): removing `math shift'" },
    { severity := .layout, file := some "chapters/method.tex", line := some 23
      message := "Overfull \\hbox (15.2pt too wide)" },
    { severity := .error, file := some "main.tex", line := some 31
      message := "Environment itemze undefined.", excerpt := "\\begin{itemze}" },
    { severity := .layout, page := some 1, message := "Underfull \\vbox (badness 10000)" }]
  let layout (message : String) (page line : Option Nat) (file : Option String := none) : Problem :=
    { severity := .layout, page, line, file, message }
  expect "a box that is made for a page leads to it, whatever number the page has" (TexLog.problems "(./main.tex [1{/usr/share/pdftex.map}]
Chapter 1.
 [2 <./figures/plot.png>] [1 <./a.pdf> <./b.pdf>
] [1.-2]
Applying: [2024-11-01] Use figureversions if present on input line 74.
Overfull \\vbox (3.0pt too high) has occurred while \\output is active []

[2] [see [3x] below]
Underfull \\vbox (badness 10000) has occurred while \\output is active []

)
") #[layout "Overfull \\vbox (3.0pt too high)" (some 5) none, layout "Underfull \\vbox (badness 10000)" (some 6) none]
  expect "brackets in the words of a line that is too long open and close no file" (TexLog.problems "(./main.tex (./chapters/intro.tex
Overfull \\hbox (9.0pt too wide) in paragraph at lines 3--4
[]\\OT1/cmr/m/n/10 as many others have seen as well) in [7] and (twice
 []


Overfull \\hbox (1.0pt too wide) in alignment at lines 5--9
 [] []
 []

)
Overfull \\hbox (2.0pt too wide) detected at line 12
[]\\OT1/cmr/m/n/10 last)
 []

Underfull \\vbox (badness 10000) has occurred while \\output is active []

)
") #[layout "Overfull \\hbox (9.0pt too wide)" none (some 3) (some "chapters/intro.tex"),
    layout "Overfull \\hbox (1.0pt too wide)" none (some 5) (some "chapters/intro.tex"),
    layout "Overfull \\hbox (2.0pt too wide)" none (some 12) (some "main.tex"),
    layout "Underfull \\vbox (badness 10000)" (some 1) none]
  expect "an error in file:line form" (TexLog.problems "./a/b.tex:12: Missing $ inserted.\n<inserted text>\nl.12 x_\n  1\n")
    #[{ severity := .error, file := some "a/b.tex", line := some 12, message := "Missing $ inserted."
        excerpt := "x_" }]
  expect "a stop with nothing else to blame" (TexLog.problems "(./main.tex\n! Emergency stop.\n<*> main.tex\n")
    #[{ severity := .error, file := some "main.tex", message := "Emergency stop." }]
  let long := "LaTeX Warning: Citation `a-rather-long-key-for-this-purpose' on page 1 undefined on input line 123."
  let broken := (long.take 79).copy ++ "\n" ++ (long.drop 79).copy ++ "\n"
  expect "a warning broken for length" (TexLog.problems broken)
    #[{ severity := .warning, line := some 123
        message := "Citation `a-rather-long-key-for-this-purpose' on page 1 undefined" }]
  expect "an error in an argument, shown in lines as long as those that TeX breaks" (TexLog.problems "
! Undefined control sequence.
<argument> Proof of \\texorpdfstring 
                                    {\\Cref {thm:x}}{Theorem 1} for $\\hat x \\...
l.13 ...f{thm:x}}{Theorem 1} for $\\hat x \\le \\pi$}
                                                  
The control sequence at the end of the top line
")
    #[{ severity := .error, line := some 13, message := "Undefined control sequence."
        excerpt := "...f{thm:x}}{Theorem 1} for $\\hat x \\le \\pi$}" }]
  expect "errors that go on in the next lines" (TexLog.problems "
! LaTeX Error: Unicode character 你 (U+4F60)
               not set up for use with LaTeX.

See the LaTeX manual or LaTeX Companion for explanation.
l.3 你

! Package fontspec Error: 
(fontspec)                The font \"Foo\" cannot be found; this may be but
(fontspec)                usually is not a fontspec bug.

l.4 \\setmainfont{Foo}
") #[
    { severity := .error, line := some 3, message := "Unicode character 你 (U+4F60) not set up for use with LaTeX.", excerpt := "你" },
    { severity := .error, line := some 4, excerpt := "\\setmainfont{Foo}"
      message := "fontspec: The font \"Foo\" cannot be found; this may be but usually is not a fontspec bug." }]
  expect "fonts that LaTeX has to replace" (TexLog.problems "
LaTeX Font Warning: Font shape `TU/Geist(0)/b/n' undefined
(Font)              using `TU/Geist(0)/m/n' instead on input line 5.

LaTeX Font Warning: Size substitutions with differences
(Font)              up to 0.5pt have occurred.
") #[
    { severity := .warning, line := some 5, message := "Font shape `TU/Geist(0)/b/n' undefined, using `TU/Geist(0)/m/n' instead" },
    { severity := .warning, message := "Size substitutions with differences up to 0.5pt have occurred" }]
  expect "fonts that are missing in the PDF" (TexLog.problems "
leantex Warning: Some text looks wrong, because there are no outlines for ecrm1
000, ecbx1440, tcrm1000. They are in TeX Live's package cm-super.
leantex Warning: Some text may look wrong: the font map has no entry for manfnt
. Its package may be missing in TeX Live, or you can choose another font.
Output written on main.pdf (1 page, 1372 bytes).
") #[
    { severity := .warning, message := "Some text looks wrong, because there are no outlines for \
        ecrm1000, ecbx1440, tcrm1000. They are in TeX Live's package cm-super" },
    { severity := .warning, message := "Some text may look wrong: the font map has no entry for manfnt. \
        Its package may be missing in TeX Live, or you can choose another font" }]
  -- Some of these lines are as long as those that TeX breaks.
  expect "letters that are missing in the PDF" (TexLog.problems "
(./main.tex (./chapters/intro.tex)
leantex Warning: Amiri has no “α”, so 3 of them are missing in the PDF. \\fontspec{FreeSerif} has it.
   -- chapters/intro.tex, line 4: The angle α
leantex Warning: Shofar has no “你” for \\maketitle, so it is missing in the PDF.
   -- main.tex, line 12: ...the title of these works comes from here \\maketitle
Output written on main.pdf (1 page, 1372 bytes).
") #[
    { severity := .warning, file := some "chapters/intro.tex", line := some 4, excerpt := "The angle α"
      message := "Amiri has no “α”, so 3 of them are missing in the PDF. \\fontspec{FreeSerif} has it" },
    { severity := .warning, file := some "main.tex", line := some 12, excerpt := "...the title of these works comes from here \\maketitle"
      message := "Shofar has no “你” for \\maketitle, so it is missing in the PDF" }]
  let undefined (line : Nat) (excerpt : String) : Problem :=
    { severity := .error, file := some "main.tex", line := some line, message := "Undefined control sequence.", excerpt }
  let warning : Problem :=
    { severity := .warning, file := some "main.tex", line := some 20, message := "Reference `fig:x' on page 1 undefined" }
  expect "an error in a picture, from its own log" (TexLog.problems s!"{pictureProblem}\n{pictureLog}")
    #[undefined 13 "node[right] {A \\wrong", warning]
  expect "an error in a text that a macro reads like a file" ((TexLog.problems pictureProblem).extract 1)
    #[undefined 14 "\\end{tikzpicture}", warning]
  expect "what the server leaves out of a latexmkrc" (TexLog.problems "
.latexmkrc Warning: This server runs no programs for a latexmkrc, so `make all` is left out on input line 3.

This is Typeproof TeX, Version 3.141592653
(./main.tex)
") #[{ severity := .warning, file := some ".latexmkrc", line := some 3
       message := "This server runs no programs for a latexmkrc, so `make all` is left out" }]
  let replaced := "Helvetica isn't here, TeX Gyre Heros was used instead, in figures/flow chart.svg and 9 other drawings"
  let remark := s!"leantex Warning: parts/one.tex:4: {replaced}."
  expect "what our engine says about drawings" (TexLog.problems
      s!"{remark.take 79}\n{remark.drop 79}\nleantex Warning: the image b.png is not in the project, in a.svg.\n")
    #[{ severity := .warning, file := some "parts/one.tex", line := some 4, message := replaced },
      { severity := .warning, message := "the image b.png is not in the project, in a.svg" }]
  let log := "(./main.tex (./main.bbl
! Missing $ inserted.
<inserted text> 
                $
l.5 \\newblock Foo_
                   bar.

Underfull \\hbox (badness 10000) in paragraph at lines 9--12

! Undefined control sequence.
l.2 \\foo
         
) )
"
  let error (file : String) (line : Nat) (message excerpt : String) : Problem :=
    { severity := .error, file := some file, line := some line, message, excerpt }
  let underfull : Problem := { severity := .layout, file := some "main.bbl", line := some 9, message := "Underfull \\hbox (badness 10000)" }
  let undefined := error "main.bbl" 2 "Undefined control sequence." "\\foo"
  expect "what is wrong in the finished bibliography of a paper" (TexLog.problems log)
    #[error "main.bbl" 5 "Missing $ inserted." "\\newblock Foo_", underfull, undefined]
  let origins := [(5, some "refs.bib, line 17: title = {Foo_bar},"), (9, some "refs.bib, line 40: @book{knuth84,"), (2, none)]
  let lines := origins.map fun (line, origin) => TexLog.originLine "main.bbl" line origin
  expect "in one that the server has made, the entries are to blame"
    (TexLog.problems ("\n".intercalate (log :: TexLog.originsStart :: lines))) #[
      error "refs.bib" 17 "Missing $ inserted." "title = {Foo_bar},",
      { underfull with file := some "refs.bib", line := some 40, excerpt := "@book{knuth84," },
      { undefined with file := none, line := none, message := "In the bibliography: Undefined control sequence." }]
  expect "times and prose are not errors" (TexLog.problems "Run at 12:30: fine\nnote: 3: x\n") #[]

end WebTests
