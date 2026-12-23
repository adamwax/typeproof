import Tests.Web.Check
import Web.Report

open Web

namespace WebTests

/-- The log of a document that asks for this package in line 2. TeX has read on to line 3 when it stops. -/
private def withoutPackage (file : String) : String := s!"(./main.tex

! LaTeX Error: File `{file}' not found.

Type X to quit or <RETURN> to proceed,
or enter new name. (Default extension: sty)

Enter file name: 
! Emergency stop.
<read *> 
         
l.3 \\begin
          \{document}^^M
*** (cannot \\read from terminal in nonstop modes)

!  ==> Fatal error occurred, no output PDF file produced!
"

/-- The log of a document with an unknown command in line 3. -/
private def withMistake : String := "(./main.tex
! Undefined control sequence.
l.3 Hello \\unknown
                   
The control sequence at the end of the top line
of your error message was never \\def'ed.

[1"

def missingFileTests : Check Unit := do
  let problems (log : String) : Array Problem := (({} : Report).next (succeeded := false) log (waiting := false)).problems
  let error (message : String) (line : Option Nat := none) (excerpt := "") : Problem :=
    { severity := .error, file := some "main.tex", line, message, excerpt }
  let mistake := error "Undefined control sequence." (some 3) "Hello \\unknown"
  let somewhere (message : String) : Problem := { severity := .error, message }
  for (kind, file, log, place) in [
      ("package", "some.sty", withoutPackage "some.sty", error "" (some 3) "\\begin"),
      ("file that is read without LaTeX", "some.def", "(./main.tex\n! I can't find file `some.def'.\nl.4 \\input some.def\n\n",
        error "" (some 4) "\\input some.def"),
      ("font", "some10.tfm", "(./main.tex\n! Font \\x=some10 not loadable: Metric (TFM) file not found.\nl.5 \\font\\x=some10\n\n)",
        error "" (some 5) "\\font\\x=some10"),
      ("style for the references", "some.bst", "(./main.tex)\nThis is BibTeX, Version 0.99d\nI couldn't open style file some.bst\n\
        ---line 3 of file main.aux\n : \\bibstyle{some\n :               }\nI'm skipping whatever remains of this command\n", somewhere ""),
      ("style for an index", "some.ist", "(./main.tex)\n\nIndex style file some.ist not found.\nUsage: makeindex [-ilqrcgLT]\n",
        somewhere "")] do
    for said in [MissingFile.failed file "There is no network.", MissingFile.unknown file] do
      expect s!"a {kind} that the server cannot get is one problem" (problems s!"{log}\n! {said}") #[{ place with message := said }]
  let other := MissingFile.failed "awesome.sty" "There is no network."
  expect "what the server says about another file is a problem of its own"
    (problems s!"{withoutPackage "some.sty"}\n! {other}")
    #[error "File `some.sty' not found." (some 3) "\\begin", error other]
  expect "the server's other reasons are listed with TeX's errors" (problems s!"{withMistake}\n! Stopped after 240 seconds.")
    #[mistake, error "Stopped after 240 seconds."]
  expect "but not that TeX gives up after an error"
    (problems s!"{withMistake}\n! Emergency stop.\n<*> main.tex\n\n!  ==> Fatal error occurred, no output PDF file produced!\n")
    #[mistake]

end WebTests
