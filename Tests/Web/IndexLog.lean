import Tests.Web.TexLog
import Web.Report

open Web

namespace WebTests

/-- What makeindex says about entries and styles with mistakes in them, and where the server says that these entries are. -/
def sampleIndexLog : String := "This is makeindex, version 2.18 (leanindex).
Scanning style file ./styles/plain.ist..
** Input style error (file = ./styles/plain.ist, line = 3):
   -- Unknown specifier heading.
.done (3 attributes redefined, 1 ignored).
Scanning input file main.idx...
!! Input index error (file = main.idx, line = 1):
   -- Extra `@' at position 4 of first argument.
   -- chapters/intro.tex, line 12: Nothing is \\index{a@b@c}
.
!! Input index error (file = main.idx, line = 3):
   -- Illegal null field.
done (4 entries accepted, 2 rejected).
Sorting entries....done (9 comparisons).
Generating output file main.ind....
## Warning (input = main.idx, line = 5; output = main.ind, line = 7):
   -- Unmatched range closing operator ).
   -- main.tex, line 9: ...d with a colon, line 4: \\index{range|)}
done (9 lines written, 1 warning).
Output written in main.ind.
Transcript written in main.ilg.

This is makeindex, version 2.18 (leanindex).
Scanning style file /usr/local/texlive/2026/texmf-dist/makeindex/iso/iso.ist.....
** Input style error (file = /usr/local/texlive/2026/texmf-dist/makeindex/iso/iso.ist, line = 27):
   -- Unknown specifier \\endinput.
done (5 attributes redefined, 1 ignored).

Index style file nomencl.ist not found.
Usage: makeindex [-ilqrcgLT] [-s sty] [-o ind] [-t log] [-p num] [idx0 idx1 ...]
"

def indexLogTests : Check Unit := do
  let problems (log : String) : Array Problem := (({} : Report).next true log (waiting := false)).problems
  let (index, others) := (problems s!"{sampleLog}\n{sampleIndexLog}\nThis is BibTeX\n").partition (·.message.startsWith "makeindex: ")
  expect "makeindex's problems come with TeX's" index #[
    { severity := .error, file := some "styles/plain.ist", line := some 3, message := "makeindex: Unknown specifier heading." },
    { severity := .error, file := some "chapters/intro.tex", line := some 12
      message := "makeindex: Extra `@' at position 4 of first argument.", excerpt := "Nothing is \\index{a@b@c}" },
    { severity := .error, message := "makeindex: Illegal null field." },
    { severity := .error, message := "makeindex: Index style file nomencl.ist not found." },
    { severity := .warning, file := some "main.tex", line := some 9
      message := "makeindex: Unmatched range closing operator ).", excerpt := "...d with a colon, line 4: \\index{range|)}" }]
  expect "and change nothing about those" others (problems sampleLog)

end WebTests
