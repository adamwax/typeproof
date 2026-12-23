import Tests.Web.TexLog
import Web.Report

open Web

namespace WebTests

/-- What `biblatex` says about references. Only the last is not from Biber or for whoever runs it. -/
def sampleBiblatexLog : String := "(./main.tex (./main.bbl)

Package biblatex Warning: Biber reported the following issues
(biblatex)                with 'knuth84':
(biblatex)                - book entry 'knuth84' (refs.bib): Invalid format '19
84-13' of date field 'date' - ignoring.


Package biblatex Warning: The following entry could not be found
(biblatex)                in the database:
(biblatex)                missing
(biblatex)                Please verify the spelling and rerun
(biblatex)                LaTeX afterwards.


Package biblatex Warning: Please (re)run Biber on the file:
(biblatex)                main
(biblatex)                and rerun LaTeX afterwards.


Package biblatex Warning: Month out of range or not an integer
(biblatex)                at entry 'month' on input line 9.

)
"

/-- What Biber says about databases with mistakes in them, and where the server says that these are. -/
def sampleBiberLog : String := "[0] leanbiber> INFO - This is Biber 2.24 (leanbiber)
[8] leanbiber> INFO - Reading 'main.bcf'
[13] leanbiber> INFO - Found BibTeX data source 'refs.bib'
[14] leanbiber> ERROR - BibTeX subsystem: refs.bib, line 4, syntax error: found \"publisher\", expected end of entry (\"}\" or \")\") (skipping to next \"@\")
   -- thesis/refs.bib, line 4: publisher = {Addison-Wesley},
[16] leanbiber> ERROR - Name \"A, B, C, D\" has too many commas, skipping entry 'commas'
   -- thesis/refs.bib, line 18: author = {A, B, C, D},
[26] leanbiber> WARN - book entry 'knuth84' (refs.bib): Invalid format '1984-13' of date field 'date' - ignoring
   -- thesis/refs.bib, line 6: date      = {1984-13},
[26] leanbiber> WARN - ISBN '978-3-16-148410-1' in entry 'isbn' is invalid - run biber with '--validate_datamodel' for details.
   -- thesis/refs.bib, line 36: isbn   = {978-3-16-148410-1},
[26] leanbiber> WARN - I didn't find a database entry for 'missing' (section 0)
[26] leanbiber> INFO - WARNINGS: 3
[26] leanbiber> INFO - ERRORS: 2
"

def biberLogTests : Check Unit := do
  let refs (severity : Severity) (line : Nat) (message excerpt : String) : Problem :=
    { severity, file := some "thesis/refs.bib", line := some line, message, excerpt }
  let problems (log : String) : Array Problem := (({} : Report).next true log (waiting := false)).problems
  let own : Problem := { severity := .warning, file := some "main.tex", line := some 9
                         message := "biblatex: Month out of range or not an integer at entry 'month'" }
  expect "Biber's problems come with TeX's, and biblatex does not repeat them" (problems s!"{sampleBiblatexLog}\n{sampleBiberLog}") #[
    refs .error 4 "Biber: syntax error: found \"publisher\", expected end of entry (\"}\" or \")\") (skipping to next \"@\")"
      "publisher = {Addison-Wesley},",
    refs .error 18 "Biber: Name \"A, B, C, D\" has too many commas, skipping entry 'commas'" "author = {A, B, C, D},",
    own,
    refs .warning 6 "Biber: book entry 'knuth84' (refs.bib): Invalid format '1984-13' of date field 'date' - ignoring"
      "date      = {1984-13},",
    refs .warning 36 "Biber: ISBN '978-3-16-148410-1' in entry 'isbn' is invalid" "isbn   = {978-3-16-148410-1},",
    { severity := .warning, message := "Biber: I didn't find a database entry for 'missing' (section 0)" }]
  expect "without Biber, all that biblatex says is told" ((problems sampleBiblatexLog).map (·.message)) #[
    "biblatex: Biber reported the following issues with 'knuth84': - book entry 'knuth84' (refs.bib): Invalid format '1984-13' of date field 'date' - ignoring",
    "biblatex: The following entry could not be found in the database: missing Please verify the spelling and rerun LaTeX afterwards",
    "biblatex: Please (re)run Biber on the file: main and rerun LaTeX afterwards", own.message]
  let cited := "(./main.tex (./main.bbl

Package biblatex Warning: The following entry could not be found
(biblatex)                in the database:
(biblatex)                missing
(biblatex)                Please verify the spelling and rerun
(biblatex)                LaTeX afterwards.

)

LaTeX Warning: Citation 'missing' on page 1 undefined on input line 5.

)
"
  let ofBiber := "[0] leanbiber> INFO - This is Biber 2.24 (leanbiber)
[26] leanbiber> WARN - I didn't find a database entry for 'missing' (section 0)
   -- main.tex, line 5: Some \\cite{missing}
"
  let missing (message : String) : Problem := { severity := .warning, file := some "main.tex", line := some 5, message }
  expect "the places in Biber's log say nothing about the lines of the finished bibliography"
    (problems ("\n".intercalate [cited, TexLog.originsStart, TexLog.originLine "main.bbl" 0 none, "", ofBiber])) #[
      missing "Citation 'missing' on page 1 undefined",
      { missing "Biber: I didn't find a database entry for 'missing' (section 0)" with excerpt := "Some \\cite{missing}" }]
  expect "Biber's problems change nothing about TeX's"
    ((problems s!"{sampleLog}\n{sampleBiberLog}").filter (!·.message.startsWith "Biber: ")) (problems sampleLog)

end WebTests
