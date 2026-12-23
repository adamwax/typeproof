import Biber.Renewal
import Net.Citations
import Net.Databases
import Tests.Server.Check

namespace Tests.Server

open Net

/-- A database with mistakes in it. -/
private def refs : String := "% Written by knuth84@example.org
@book{knuth84,
  author = {Donald E. Knuth},
  title  = {The Book},
  date   = {1984-13},
}
@article{ lamport94,
  year = 1994, title = {knuth84},
  date = {1995-05},
}
@string{twice = {Not an entry}}
@book{twice, title = {First} }
@book (
  twice, title = {Second} )
@book{commas, note = {Something about names in general, and about those of too many people in particular},
  AUTHOR = \"A, B, C, D\" }
@inbook{parent, crossref = {nowhere} }"

/-- What Biber complains about, and where that is. -/
private def complaints : List (String × Option String) := [
  ("WARN - book entry 'knuth84' (refs.bib): Invalid format '1984-13' of date field 'date' - ignoring",
    "thesis/refs.bib, line 5: date   = {1984-13},"),
  ("WARN - Overwriting field 'year' with year value from field 'date' for entry 'lamport94'",
    "thesis/refs.bib, line 8: year = 1994, title = {knuth84},"),
  ("WARN - Duplicate entry key: 'twice' in file 'refs.bib', skipping ...", "thesis/refs.bib, line 14: twice"),
  ("WARN - Duplicate entry key: 'knuth84' in file 'more.bib', skipping ...", "more.bib, line 1: @book{knuth84"),
  ("WARN - Possible typo (case mismatch) between citation and datasource keys: 'Twice' and 'twice' in file 'refs.bib'",
    "thesis/refs.bib, line 12: @book{twice"),
  ("ERROR - Name \"A, B, C, D\" has too many commas, skipping entry 'commas'",
    "thesis/refs.bib, line 16: AUTHOR = \"A, B, C, D\" }"),
  ("WARN - Entry with key 'commas' in section '0' is cited and found but not created",
    "thesis/refs.bib, line 15: @book{commas"),
  ("WARN - I didn't find a database entry for crossref 'nowhere' in entry 'parent' - ignoring (section 0)",
    "thesis/refs.bib, line 17: @inbook{parent"),
  ("ERROR - BibTeX subsystem: refs.bib, line 15, syntax error: found \"number\", expected \",\"",
    "thesis/refs.bib, line 15: @book{commas, note = {Something about names in general, and"),
  ("WARN - I didn't find a database entry for 'missing' (section 0)", none),
  ("WARN - I didn't find a database entry for 'cited' (section 0)", "chapters/intro.tex, line 5: as in \\cite{cited}"),
  ("ERROR - Cannot find 'other.bib'!", none)]

/-- What BibTeX and its styles complain about, and where that is. -/
private def complaintsOfBibtex : List (String × Option String) := [
  ("Warning--empty journal in knuth84", "thesis/refs.bib, line 2: @book{knuth84"),
  ("Warning--can't use both volume and title fields in knuth84", "thesis/refs.bib, line 4: title  = {The Book},"),
  ("Warning--empty journal in LAMPORT94", "thesis/refs.bib, line 7: @article{ lamport94"),
  ("Warning--empty year in elsewhere", none),
  ("Warning--I didn't find a database entry for \"cited\"", "chapters/intro.tex, line 5: as in \\cite{cited}"),
  ("Warning--I didn't find a database entry for \"\"", "main.tex, line 9: \\cite{}"),
  ("Warning--I didn't find a database entry for \"missing\"", none),
  ("A bad cross reference---entry \"parent\"\nrefers to entry \"nowhere\", which doesn't exist",
    "thesis/refs.bib, line 17: @inbook{parent"),
  ("Too many commas in name 1 of \"A, B, C, D\" for entry commas\nwhile executing---line 1049 of file plain.bst",
    "thesis/refs.bib, line 15: @book{commas"),
  ("Warning--string name \"twice\" is undefined\n--line 4 of file more.bib", none),
  ("Repeated entry---line 7 of file refs.bib", none),
  ("You've used 6 entries,", none)]

private def checkPlaces : Checks Unit := do
  let databases := [Databases.Database.ofText "refs.bib" "thesis/refs.bib" refs, .ofText "more.bib" "more.bib" "@book{knuth84,}"]
  let cited? (key : String) : Option String :=
    [("cited", "chapters/intro.tex, line 5: as in \\cite{cited}"), ("", "main.tex, line 9: \\cite{}")].lookup key
  for (complaint, place) in complaints.map (fun (complaint, place) => (s!"[12] leanbiber> {complaint}", place)) ++ complaintsOfBibtex do
    checkEq s!"the place is found for: {complaint}" (Databases.explain s!"before\n{complaint}\nafter" databases cited?)
      ("\n".intercalate (["before", complaint] ++ (place.map (s!"   -- {·}")).toList ++ ["after"]))
  let read := ["INFO - Found BibTeX data source 'refs.bib'", "INFO - Found BibTeX data source 'it's.bib'"].map ("[5] leanbiber> " ++ ·)
  checkEq "without complaints, no database is read again" (Databases.readFor ("\n".intercalate read)) []
  checkEq "with one, all are" (Databases.readFor ("\n".intercalate (read ++ ["[6] leanbiber> WARN - Oh"]))) ["refs.bib", "it's.bib"]
  let missing := "[6] leanbiber> WARN - I didn't find a database entry for 'x' (section 0)\nWarning--I didn't find a database entry for \"\""
  checkEq "but not to look for a key that none of them has" (Databases.readFor ("\n".intercalate (read ++ [missing])), Databases.missingIn missing)
    ([], ["x", ""])
  checkEq "the same goes for BibTeX" (Databases.readFor "Database file #1: refs.bib\nDatabase file #2: a: b.bib\nWarning--empty year in x")
    ["refs.bib", "a: b.bib"]
  let said := "Repeated entry---line 7 of file refs.bib\n : @book{twice\nWarning--string name \"x\" is undefined\n--line 4 of file more.bib\n1 of file refs.bib"
  checkEq "the complaints of BibTeX name files by their paths" (← Databases.withPaths said fun name => return s!"thesis/{name}")
    "Repeated entry---line 7 of file thesis/refs.bib\n : @book{twice\nWarning--string name \"x\" is undefined\n--line 4 of file thesis/more.bib\n1 of file refs.bib"

/-- A bibliography as the styles of BibTeX write it. The first item is as those for `natbib` do it, the second as the ACM's. -/
private def bibliography : String := r"\begin{thebibliography}{2}
\providecommand{\url}[1]{#1}
\bibitem[{Knuth[1](1984) and a name that BibTeX breaks because it is
  too long}]{knuth84}
Donald~E. Knuth.
\newblock The book by A \& B.
\bibitem[Lamport(1994)]%
        {Lamport94}
\bibitemStop
\newblock Knuth84.
\bibitem{gone}
\newblock Gone.
\end{thebibliography}
\relax"

/-- Places in it with what TeX has read there, and where that is in the databases. -/
private def origins : List (Nat × String × Option String) := [
  (2, "", none),
  (3, "", "thesis/refs.bib, line 2: @book{knuth84,"),
  (5, "Donald~E. Knuth", "thesis/refs.bib, line 3: author = {Donald E. Knuth},"),
  (6, "\\newblock The book", "thesis/refs.bib, line 4: title  = {The Book},"),
  (6, "\\newblock \\em", "thesis/refs.bib, line 2: @book{knuth84,"),
  (7, "", "thesis/refs.bib, line 7: @article{ lamport94,"),
  (10, "\\newblock Knuth84", "thesis/refs.bib, line 8: year = 1994, title = {knuth84},"),
  (12, "", none), (13, "", none), (14, "", none)]

private def checkOrigins : Checks Unit := do
  let databases := [Databases.Database.ofText "refs.bib" "thesis/refs.bib" refs]
  let items := Databases.itemsIn bibliography
  checkEq "the items of a bibliography" items.toList
    [(3, some "knuth84"), (7, some "Lamport94"), (11, some "gone"), (13, none)]
  checkEq "those of Biber" (Databases.itemsIn "\\refsection{0}\n    \\entry{knuth84}{book}{}{}\n      \\field{title}{One}").toList
    [(2, some "knuth84")]
  for (line, passage, origin) in origins do
    checkEq s!"line {line} comes from {origin}" (Databases.origin? databases items line passage) origin
  let signs := Databases.Database.ofText "a.bib" "a.bib"
    "@article{a,\n title = {A and B},\n journal = {A & B},\n doi = {10.1/a_b},\n note = {A B}}"
  checkEq "signs that mean something to TeX count as words, and what is everywhere tells nothing"
    (["J. A &", "10.1/a_", "A"].map (Databases.origin? [signs] #[(1, some "a")] 1 ·))
    ["a.bib, line 3: journal = {A & B},", "a.bib, line 4: doi = {10.1/a_b},", "a.bib, line 1: @article{a,"]
  checkEq "the databases that BibTeX has read"
    (Databases.readIn "The style file: plain.bst\nDatabase file #1: refs.bib\nDatabase file #12: a: b.bib\nWarning--x") ["refs.bib", "a: b.bib"]

/-- Auxiliary files, and what `leantex` notes about them. The one of a chapter is written after the main one. -/
private def checkCitations : Checks Unit := do
  let files := [
    ("main.aux", "\\relax \n\\citation{one,two}\n\\citation{}\n\\@input{parts/a.aux}\n\\citation{lost}\n"),
    ("parts/a.aux", "\\relax \n\\citation{three}\n\\abx@aux@cite{0}{four}\n\\abx@aux@segm{0}{0}{four}\n\\citation{one}\n"),
    ("./main.tex", "\\documentclass{article}\n  as \\cite{one,two} say\nand \\cite{} too\n"),
    ("parts/a.tex", "\\cite{three}\n\\cite{four} \\cite{one}")]
  let notes := "\n".intercalate <| [
    ["main.aux", "8", "./main.tex", "2", "18"], ["main.aux", "27", "./main.tex", "3", "10"], ["main.idx", "0", "./main.tex", "1", "3"],
    ["parts/a.aux", "8", "parts/a.tex", "1", "11"], ["parts/a.aux", "25", "parts/a.tex", "2", "10"],
    ["parts/a.aux", "74", "parts/a.tex", "2", "21"]].map ("\t".intercalate ·)
  let places ← Citations.find ["two", "", "three", "four", "one", "five"] notes fun name =>
    return ((files.lookup name).getD "").toUTF8
  checkEq "a key leads to where the document has it first" (["two", "", "three", "four", "one", "five"].map (places[·]?)) [
    some "main.tex, line 2: as \\cite{one,two}", some "main.tex, line 3: and \\cite{}", some "parts/a.tex, line 1: \\cite{three}",
    some "parts/a.tex, line 2: \\cite{four}", some "main.tex, line 2: as \\cite{one,two}", none]

/-- Lines of reference lists as Biber wrote them in some format, and as it does now. -/
private def renewals : List (String × String × String) := [
  ("2.8", "  \\sortlist[list]{shorthand/global/}", "  \\datalist[list]{shorthand:shorthand/global//global/global/global}"),
  ("2.8", "  \\sortlist[entry]{ydnt/global/P}", "  \\datalist[entry]{ydnt/global/44C29EDB103A2872F519AD0C9A0FDAAA/global/global/global}"),
  ("2.8", "  \\endsortlist", "  \\enddatalist"),
  ("2.8", "    \\entry{knuth84}{book}{}", "    \\entry{knuth84}{book}{}{}"),
  ("2.8", "    \\entry{knuth84}{book}{dataonly}", "    \\entry{knuth84}{book}{skipbib=true,skipbiblist=true,skiplab=true}{}"),
  ("2.8", "        {{uniquename=0,hash=5d0ddda3}{%", "        {{un=0,uniquepart=base,hash=5d0ddda3}{%"),
  ("2.8", "        {{uniquename=2,hash=5d0ddda3}{%", "        {{un=2,uniquepart=given,hash=5d0ddda3}{%"),
  ("2.8", "      \\annotation{item}{author}{1}{}{highlight}", "      \\annotation{item}{author}{default}{1}{}{0}{highlight}"),
  ("2.8", "      \\field{extrayear}{2}", "      \\field{extradatescope}{labelyear}\\field{extradate}{2}"),
  ("2.8", "      \\field{origlanguage}{german}", "      \\list{origlanguage}{1}{%\n        {german}%\n      }"),
  ("2.8", "      \\name{author}{4}{uniquelist=2}{%", "      \\name{author}{4}{ul=2}{%"),
  ("2.9", "  \\datalist[list]{shorthand/global//global/global}", "  \\datalist[list]{shorthand:shorthand/global//global/global/global}"),
  ("2.9", "  \\datalist[entry]{ydnt/global/P/global/global}", "  \\datalist[entry]{ydnt/global/44C29EDB103A2872F519AD0C9A0FDAAA/global/global/global}"),
  ("2.9", "        {{uniquename=2,uniquepart=given,hash=5d0ddda3}{%", "        {{un=2,uniquepart=given,hash=5d0ddda3}{%"),
  ("3.0", "      \\annotation{item}{author}{default}{1}{}{0}{highlight}", "      \\annotation{item}{author}{default}{1}{}{0}{highlight}"),
  ("3.1", "      \\field{season}{spring}", "      \\field{yeardivision}{spring}"),
  ("3.1", "      \\field{eventendseason}{autumn}", "      \\field{eventendyeardivision}{autumn}"),
  ("3.1", "    \\entry{knuth84}{book}{skipbib=true,skipbiblist=true,skiplab=true}", "    \\entry{knuth84}{book}{skipbib=true,skipbiblist=true,skiplab=true}{}"),
  ("3.2", "  \\datalist[list]{shorthand:shorthand/global//global/global}", "  \\datalist[list]{shorthand:shorthand/global//global/global/global}"),
  ("3.2", "  \\datalist[entry]{ydnt/global/44C29EDB103A2872F519AD0C9A0FDAAA/global/global}", "  \\datalist[entry]{ydnt/global/44C29EDB103A2872F519AD0C9A0FDAAA/global/global/global}"),
  ("3.2", "        {{un=0,uniquepart=base,hash=5d0ddda3}{%", "        {{un=0,uniquepart=base,hash=5d0ddda3}{%"),
  ("3.2", "      \\field{title}{A {uniquelist=1} in {season}{s} \\entry{a}{b}{c}}", "      \\field{title}{A {uniquelist=1} in {season}{s} \\entry{a}{b}{c}}")]

private def checkRenewal : Checks Unit := do
  let list (format : String) (line : String) : String :=
    s!"% $ biblatex auxiliary file $\n% $ biblatex bbl format version {format} $\n% Do not modify the above lines!\n{line}\n\\endinput\n"
  for (format, before, now) in renewals do
    checkEq s!"what was {before.trimAscii} in format {format}" (Biber.Renewal.renew? (list format before)) (list "3.3" now)
  for (what, text) in [("format 3.3", list "3.3" ""), ("format 2.6", list "2.6" ""), ("BibTeX", "\\begin{thebibliography}{1}\n"), ("nothing", "")] do
    check s!"a list for {what} stays as it is" (Biber.Renewal.renew? text).isNone

/-- Checks what is done with databases and reference lists besides running programs for them. -/
def bibliographies : Checks Unit := do
  checkPlaces
  checkOrigins
  checkCitations
  checkRenewal

end Tests.Server
