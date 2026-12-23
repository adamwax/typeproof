import Tests.Web.TexLog
import Web.Report

open Web

namespace WebTests

/-- What the BibTeX of TeX Live says about files with mistakes in them. -/
def sampleBibLog : String := "This is BibTeX, Version 0.99d (TeX Live 2023/Debian)
Capacity: max_strings=4000, hash_size=5000, hash_prime=4253
The top-level auxiliary file: main.aux
The style file: plain.bst
I couldn't open database file nofile.bib
---line 9 of file main.aux
 : \\bibdata{refs,nofile
 :                     }
I'm skipping whatever remains of this command
Database file #1: refs.bib
Warning--string name \"cj\" is undefined
--line 4 of file refs.bib
Repeated entry---line 7 of file refs.bib
 : @article{knuth84
 :                 ,
I'm skipping whatever remains of this entry
I was expecting a `,' or a `}'---line 12 of file refs.bib
 :   \n :   title = \"LaTeX\",
(Error may have been on previous line)
I'm skipping whatever remains of this entry
A bad cross reference---entry \"child\"
refers to entry \"nowhere\", which doesn't exist
Warning--I didn't find a database entry for \"missing\"
Too many commas in name 1 of \"A, B, C, D, E\" for entry names
while executing---line 1049 of file plain.bst
Too many commas in name 1 of \"A, B, C, D, E\" for entry names
while executing---line 1049 of file plain.bst
Warning--empty journal in knuth84
You've used 6 entries,
            2118 wiz_defined-function locations,
and the built_in function-call counts, 1197 in all, are:
- -- 10
(There were 5 error messages)
"

def bibLogTests : Check Unit := do
  let refs (severity : Severity) (line : Nat) (message : String) (excerpt := "") : Problem :=
    { severity, file := some "refs.bib", line := some line, message, excerpt }
  let error (message : String) : Problem := { severity := .error, message }
  let warning (message : String) : Problem := { severity := .warning, message }
  let problems (succeeded : Bool) (log : String) : Array Problem :=
    (({} : Report).next succeeded log (waiting := false)).problems
  let cited (key : String) : String := s!"LaTeX Warning: Citation `{key}' on page 1 undefined on input line 8.\n\n"
  let tex := s!"{sampleLog}\n{cited "missing"}"
  let reported := problems false s!"{tex}\n{sampleBibLog}"
  expect "BibTeX's problems come with TeX's" (reported.filter (·.message.startsWith "BibTeX: ")) #[
    error "BibTeX: I couldn't open database file nofile.bib",
    refs .error 7 "BibTeX: Repeated entry" "@article{knuth84,",
    refs .error 12 "BibTeX: I was expecting a `,' or a `}' (error may have been on previous line)" "title = \"LaTeX\",",
    error "BibTeX: A bad cross reference---entry \"child\" refers to entry \"nowhere\", which doesn't exist",
    { severity := .error, file := some "plain.bst", line := some 1049
      message := "BibTeX: Too many commas in name 1 of \"A, B, C, D, E\" for entry names" },
    refs .warning 4 "BibTeX: string name \"cj\" is undefined",
    warning "BibTeX: I didn't find a database entry for \"missing\"",
    warning "BibTeX: empty journal in knuth84"]
  expect "and change nothing about those" (reported.filter (!·.message.startsWith "BibTeX: "))
    (problems false tex)
  let told (said : String) : Array Problem := problems true s!"(./main.tex)\nThis is BibTeX\n{said}\n"
  expect "a document need not cite anything" (told "I found no \\citation commands---while reading file main.aux")
    #[warning "BibTeX: I found no \\citation commands"]
  expect "but it needs a style" (told "I found no \\bibstyle command---while reading file main.aux")
    #[error "BibTeX: I found no \\bibstyle command"]
  expect "a mistake that several bibliographies have in common is told once, and one that `chapterbib` causes is not"
    (told "The top-level auxiliary file: chapters/one.aux\nWarning--empty journal in a\nWarning--empty year in a\n\
      The top-level auxiliary file: chapters/two.aux\nI found no \\citation commands---while reading file chapters/two.aux\n\
      The top-level auxiliary file: main.aux\nIllegal, another \\bibdata command---line 9 of file main.aux\n : \\bibdata\n\
       :         {refs}\nI'm skipping whatever remains of this command\nWarning--empty journal in a")
    #[warning "BibTeX: empty journal in a", warning "BibTeX: empty year in a",
      warning "BibTeX: I found no \\citation commands in chapters/two.aux"]
  expect "a second list of databases in a document with one bibliography is an error"
    (told "The top-level auxiliary file: main.aux\nIllegal, another \\bibdata command---line 9 of file main.aux")
    #[error "BibTeX: Illegal, another \\bibdata command"]
  expect "what the server says about a place comes before what BibTeX does, which can be in a style"
    (told "Warning--I didn't find a database entry for \"\"\n   -- chapters/intro.tex, line 5: Some \\cite{}\n\
      Warning--empty journal in knuth84\n   -- refs.bib, line 7: @article{knuth84\n\
      Too many commas in name 1 of \"A, B, C, D\" for entry names\nwhile executing---line 1049 of file plain.bst\n\
      \u0020  -- refs.bib, line 9: author = {A, B, C, D},")
    #[refs .error 9 "BibTeX: Too many commas in name 1 of \"A, B, C, D\" for entry names" "author = {A, B, C, D},",
      { warning "BibTeX: I didn't find a database entry for \"\"" with
        file := some "chapters/intro.tex", line := some 5, excerpt := "Some \\cite{}" },
      refs .warning 7 "BibTeX: empty journal in knuth84" "@article{knuth84"]
  let missed (keys : List String) : String := String.join (keys.map (s!"Warning--I didn't find a database entry for \"{·}\"\n"))
  let unknown := "LaTeX Warning: Citation `listed' undefined on input line 9.\n\n\
    Package natbib Warning: Citation `O'Hara' on page 12 undefined on input line 10.\n\n\
    LaTeX Warning: Citation 'biblatex' on page 12 undefined on input line 11.\n\n\
    LaTeX Warning: Citation `chapterbib' in file `one' undefined on input line 12.\n\n"
  let keys := ["first", "listed", "O'Hara", "biblatex", "chapterbib", ""]
  expect "a key matters if LaTeX does not know it either, but not if the document has the reference in itself"
    ((problems true s!"(./main.tex\n{cited "first"}{unknown})\nThis is BibTeX\n{missed ("known" :: keys)}").filterMap
      fun { message, .. } => (message.dropPrefix? "BibTeX: ").map (·.copy))
    (keys.toArray.map (s!"I didn't find a database entry for \"{·}\""))
  expect "a BibTeX that was stopped is an error" (told "\n! Stopped after 60 seconds.")
    #[error "Stopped after 60 seconds."]
  expect "a document that prints the heading itself hides nothing"
    (problems true "(./main.tex\nThis is BibTeX\n! Undefined control sequence.\nl.3 \\foo\n)\nThis is BibTeX\n")
    #[{ severity := .error, file := some "main.tex", line := some 3, message := "Undefined control sequence."
        excerpt := "\\foo" }]

end WebTests
