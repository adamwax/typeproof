import Latex.Engine
import Latex.Index
import Latex.MainFile
import Latex.Meaning
import Tests.Server.Check

/-! What is read from the files of a project, so that it can be offered while someone types. -/

open Collab (Label Publication)
open Tests.Server (Checks check checkEq)

namespace Tests.LatexIndex

/-- The labels that a source has, each written as its kind, its name, its line and its title. -/
def labels (source : String) : List String :=
  (Latex.index "main.tex" source).labels.map fun label => s!"{label.kind} {label.name} {label.line}: {label.title}"

/-- Sources, and the labels that they must have. -/
def sources : List (String × String × List String) := [
  ("headings", r"\section{First}\label{sec:first}
Some text. \label{here}
\subsection*[Short]{A \emph{long} title % with a comment }
  on two lines}
\label{sec:long}",
    ["section sec:first 0: First", "section here 1: First", "subsection sec:long 4: A long title on two lines"]),
  ("a label inside a heading", r"\chapter{Trees\label{ch:trees}}", ["chapter ch:trees 0: Trees"]),
  ("titles with a text of their own for outlines", r"\section{On \texorpdfstring{$L^2$}{L2} spaces}\label{a}
\section{Proof of \texorpdfstring {\Cref{thm:main}} {}}\label{b}",
    ["section a 0: On L2 spaces", "section b 1: Proof of thm:main"]),
  ("commands in titles", r"\section{The bound for $\ell\ge n^{\beta}$ in \ours{} and \textbf{R}}\label{a}
\section{$\mathbb{R}^n$, $\mathcal P$ and $\left(\frac{\pi}{2}, \max{x}\right)$}\label{b}
\section{Setup for Theorem~\ref{thm:low} on $\many$}\label{c}
\section{The mean of $\hat V$ in ${\rm L}_2$}\label{d}",
    [r"section a 0: The bound for $\ell\ge n^{\beta}$ in \ours{} and \textbf{R}", "section b 1: R^n, P and (π/2, maxx)",
      r"section c 2: Setup for Theorem~\ref{thm:low} on $\many$", "section d 3: The mean of V in L_2"]),
  ("floats, with the label before or after the caption", r"\section{Results}
\begin{figure}[ht]
  \label{fig:before}
  \includegraphics{plot}
  \caption[Short]{A plot of $x^2$, see~\cite{knuth}.}\label{fig:after}
\end{figure}
\begin{table*}\label{tab:none}\end{table*}
\label{sec:results}",
    ["figure fig:before 2: A plot of x^2, see .", "figure fig:after 4: A plot of x^2, see .", "table tab:none 6: ",
      "section sec:results 7: Results"]),
  ("figures in figures", r"\begin{figure}
\begin{subfigure}{0.5\textwidth}\caption{Left}\label{fig:left}\end{subfigure}
\begin{subfigure}{0.5\textwidth}\caption{Right}\label{fig:right}\end{subfigure}
\caption{Both}\label{fig:both}
\end{figure}",
    ["subfigure fig:left 1: Left", "subfigure fig:right 2: Right", "figure fig:both 3: Both"]),
  ("formulas", r"\begin{equation}\label{eq:euler}
  e^{i\pi} + 1 % the best one
    = 0
\end{equation}",
    [r"equation eq:euler 0: e^{i\pi} + 1 = 0"]),
  ("formulas of several rows", r"\begin{align}
  a &= b \label{eq:a} \\
  c &= \begin{cases} 0 \\ 1 \end{cases} \label{eq:c} \\[2pt]
  d &= e \nonumber
\end{align}",
    ["equation eq:a 1: a = b", r"equation eq:c 2: c = \begin{cases} 0 \\ 1 \end{cases}"]),
  ("theorems", r"\begin{theorem}[Euclid]\label{thm:primes}There are infinitely many primes.\end{theorem}
\begin{lemma}
  \label{lem:odd}
  Let $n$ be odd. \begin{proof} \label{inside} \end{proof}
\end{lemma}",
    ["theorem thm:primes 0: Euclid", "lemma lem:odd 2: Let n be odd.",  "lemma inside 3: Let n be odd."]),
  ("entries of lists", r"\begin{enumerate}
  \item\label{it:one} The first
  \item[(b)] The second \label{it:two}
\end{enumerate}",
    ["item it:one 1: The first", "item it:two 2: The second"]),
  ("listings", r"\begin{lstlisting}[caption={Sorting, fast}, label=lst:sort]
\label{no}
\end{lstlisting}
\lstinputlisting[label={lst:file},caption=From a file]{sort.c}",
    ["listing lst:sort 0: Sorting, fast", "listing lst:file 3: From a file"]),
  ("what is no label", r"% \label{comment}
\verb|\label{verb}| \begin{verbatim}
\label{verbatim}
\end{verbatim}
\newcommand{\eq}[1]{\begin{equation}\label{#1}} \\label{line} 10\% \label{yes}",
    [" yes 4: "]),
  ("letters with accents", r#"\section{Schr\"odinger, Erd\H{o}s, \'Etale and na{\"\i}ve \ss}\label{sec:names}"#,
    ["section sec:names 0: Schrödinger, Erdős, Étale and naïve ß"]),
  ("a label before anything", r"\label{start}", [" start 0: "])]

/-- Definitions, and what they add. -/
def definitions : List (String × List String) := [
  (r"\newcommand{\norm}[1]{\left\|#1\right\|}", [r"\norm{}"]),
  (r"\renewcommand*\inner[3][x]{}", [r"\inner[]{}{}"]),
  (r"\providecommand{\R}{\mathbb{R}}", [r"\R"]),
  (r"\def\pair#1#2{(#1, #2)}", [r"\pair{}{}"]),
  (r"\def\point(#1){}", [r"\point"]),
  (r"\let\eps\varepsilon", [r"\eps"]),
  (r"\newif\ifdraft", [r"\ifdraft", r"\drafttrue", r"\draftfalse"]),
  (r"\DeclareMathOperator*{\argmin}{arg\,min}", [r"\argmin"]),
  (r"\DeclarePairedDelimiter{\abs}{\lvert}{\rvert}", [r"\abs*[]{}"]),
  (r"\NewDocumentCommand{\field}{s O{x} +m >{\Trim} m}{}", [r"\field*[]{}{}"]),
  (r"\NewDocumentEnvironment{fancy}{o m}{}{}", [r"\begin{fancy}[]{}"]),
  (r"\newenvironment{leaning}[2][x]{}{}", [r"\begin{leaning}[]{}"]),
  (r"\newtheorem{remark}[theorem]{Remark}", [r"\begin{remark}[]"]),
  (r"\makeatletter\newcommand{\my@part}{}", []),
  (r"\newcommand{\huge}[1000000000]{}", [r"\huge{}{}{}{}{}{}{}{}{}"]),
  (r"\newcommand", []), (r"\newcommand{\", []), (r"\def", [])]

/-- Titles, and what readers see of them once it is known what the commands in `explained` stand for. -/
def titles : List (String × String) := [
  (r"The \ours{} method", "The Splan method"), (r"\ours\ and \ours, \fast is", "Splan and Splan, FAST is"),
  (r"On \norm{x_1} and \norm y", "On ‖x_1‖ and ‖y‖"), (r"$\many$ for $\R^n$ in $\Splan$", "R^n for R^n in S_plan"),
  (r"\pair{a} and \pair[c]{b}", "(x,a) and (c,b)"), (r"\swap{a}{b}", "ba"), (r"\again{x}", "[x]"), (r"\loop", ""), (r"$\argmin f$", "arg min f"),
  (r"\textcolor{red}{Red} \note[inline]{words} \unknown{here}", "Red words here"), (r"\href{http://x.org}{Link} \norm", "Link ‖‖"),
  ("Plain", "Plain"), (r"50\% of \é", "50% of é"), (r"\ours: \ours Website", "Splan: Splan Website"),
  (r"The \code{norm} command, \styled Word", "The norm command, Word"), (r"\indexed{norm} here", "norm here"), (r"\nested{\nested{x}}", "((x))"),
  (r#"\texttt{\bs foo}, \char`\\foo, \char`a, \char'134foo, \char92 foo, \char"5C foo and \char"#, r"\foo, \foo, a, \foo, \foo, \foo and"),
  (r"\refname", "References"), (r"\begin{a}\blowup", "")]

def explained : String := r"\newcommand{\ours}{\textsc{Splan}\xspace} \def\fast{FAST } \newcommand\norm[1]{\ensuremath{‖#1‖}}
\let\many=\reals \newcommand{\reals}{\R^n} \newcommand{\R}{\mathbb{R}} \newcommand{\Splan}{S_{\mathrm{plan}}}
\newcommand{\pair}[2][x]{(#1,#2)} \def\swap#1#2{#2#1} \NewDocumentCommand{\again}{m}{\once{#1}} \newcommand{\once}[1]{[#1]}
\newcommand{\loop}{\loop} \newcommand{\mono}{\normalfont\ttfamily} \newcommand{\code}[1]{{\protect\mono#1}} \newcommand{\styled}{\bfseries}
\DeclareRobustCommand{\indexed}[1]{{\mono#1}\autoindex{#1@\string\indexed{#1}, term}} \newcommand{\nested}[1]{(#1)}
\newcommand{\bs}{\texorpdfstring{\char`\\}{}} \newcommand{\blowup}{\twice\twice} \newcommand{\twice}{\thrice\thrice}
\newcommand{\thrice}{\blowup\blowup} \DeclareMathOperator*{\argmin}{arg\,min} \newcommand{\note}[2][]{\textcolor{blue}{#2}}"

/-- Sources, and the dictionaries for the languages that they say they are in: in a comment, and for the document. -/
def languages : List (String × Option String × Option String) := [
  (r"\usepackage[english,ngerman]{babel}", none, some "de_DE"), (r"\usepackage[main=french, english]{babel}", none, some "fr_FR"),
  (r"\documentclass[a4paper,ngerman]{article}\usepackage{babel}", none, some "de_DE"), (r"\documentclass[12pt, italian]{amsart}", none, some "it_IT"),
  (r"\usepackage[T1]{fontenc}\usepackage[provide=*, spanish]{babel}", none, some "es_ES"), (r"\usepackage{ngerman}", none, some "de_DE"),
  (r"\PassOptionsToPackage{ngerman,american}{babel}\usepackage{babel}", none, some "en_US"),
  (r"\setdefaultlanguage[variant=british]{english}\setotherlanguage{german}", none, some "en_GB"), (r"\setmainlanguage{greek}", none, some "el_GR"),
  ("% !TeX program = xelatex\n%!TEX spellcheck = de-CH\n\\usepackage[english]{babel}", some "de_CH", some "en"),
  ("% !TeX spellcheck = en_GB", some "en_GB", none), ("% spellcheck = en_GB\n\\usepackage{graphicx} % \\usepackage[german]{babel}", none, none)]

/-- Projects, whose main file is `thesis/main.tex`, and the engine that each gets. -/
def projects : List (String × List (String × String) × Latex.Engine) := [
  ("nothing special", [("thesis/main.tex", r"\documentclass{article} % \usepackage{fontspec}
\usepackage{amsmath}\begin{document}\usepackage{fontspec}\end{document}")], .pdflatex),
  ("a package for OpenType fonts", [("thesis/main.tex", r"\documentclass{article}\usepackage[no-math]{amsmath, fontspec}[2020/01/01]")], .xelatex),
  ("a class for Chinese", [("thesis/main.tex", r"\documentclass[UTF8]{ctexart}")], .xelatex),
  ("a package in Lua", [("thesis/main.tex", "\\documentclass{article}\n\\usepackage{fontspec}\n\\usepackage\n  {luacode}")], .lualatex),
  ("a class of the project, next to the main file", [("thesis/main.tex", r"\documentclass{cv}"), ("thesis/cv.cls", r"\LoadClass{article}\RequirePackage{fontspec}"),
    ("cv.cls", r"\LoadClass{article}")], .xelatex),
  ("one at the top", [("thesis/main.tex", r"\documentclass{cv}"), ("cv.cls", r"\RequirePackageWithOptions{fontspec}")], .xelatex),
  ("files that read each other", [("thesis/main.tex", r"\documentclass{article}\input{../setup/all}\begin{document}"),
    ("setup/all.tex", r"\input{thesis/main}\input{./setup/fonts.tex}"), ("setup/fonts.tex", r"\usepackage{fontspec}")], .xelatex),
  ("a document for all engines", [("thesis/main.tex", r"\documentclass{article}\usepackage{iftex}
\ifPDFTeX \usepackage[T1]{fontenc} \else \usepackage{fontspec} \fi")], .pdflatex),
  ("one that asks too late", [("thesis/main.tex", r"\documentclass{article}\usepackage{fontspec}\ifxetex\setmainfont{Lato}\fi")], .xelatex),
  ("drawings in PostScript", [("thesis/main.tex", r"\documentclass{article}\usepackage{pst-plot}")], .latex),
  ("such drawings, which a package brings into PDFs", [("thesis/main.tex", r"\documentclass{article}\usepackage{pstricks,pst-pdf}")], .pdflatex),
  ("the same with a package that need not", [("thesis/main.tex", r"\documentclass{article}\usepackage{pstricks,pst-pdf,auto-pst-pdf}")], .latex),
  ("such drawings and OpenType fonts", [("thesis/main.tex", r"\documentclass{article}\usepackage{psfrag,fontspec}")], .xelatex)]

/-- Comments at the top of a file, and the engine that each asks for. -/
def comments : List (String × Option Latex.Engine) := [
  ("% !TEX program = xelatex", some .xelatex), ("%!TEX TS-program = xelatex", some .xelatex), ("% !TeX program=XeLaTeX", some .xelatex),
  ("% !TEX TS-program = xelatexmk", some .xelatex), ("% ! TeX program = lualatex", some .lualatex), ("% !TeX program = pdflatex", some .pdflatex),
  ("% !TeX TXS-program:compile = txs:///xelatex/[--shell-escape]", some .xelatex), ("% !LW recipe = latexmk (lualatex)", some .lualatex),
  ("% !TeX encoding = UTF-8\n%% !TeX program = xelatex -shell-escape", some .xelatex), ("% !TeX program = latexmk", none),
  ("% !TeX program = LaTeX", some .latex), ("% !TeX TXS-program:compile = txs:///latex | txs:///dvips | txs:///ps2pdf", some .latex),
  ("% !BIB program = biber", none), ("!TeX program = xelatex", none), ("".pushn '\n' 30 ++ "% !TeX program = xelatex", none)]

/-- Files that ask for LuaTeX, and how XeLaTeX reads them in its place. -/
def insisting : List (String × String) := [
  ("\\RequirePackage{iftex}\n\\ifluatex\\else\\ClassError{cv}{LuaLaTeX is required}{}\\expandafter\\endinput\\fi",
    "\\RequirePackage{iftex}\n\\iftrue  \\else\\ClassError{cv}{LuaLaTeX is required}{}\\expandafter\\endinput\\fi"),
  ("\\é\\RequireLuaTeX % für \\LaTeX\n\\ifxetex a\\fi", "\\é\\relax         % für \\LaTeX\n\\iffalse a\\fi"),
  ("a\\\\ifluatex \\newif\\ifluatex \\ifdefined\\ifluatex \\ifluatexa \\", "a\\\\ifluatex \\newif\\ifluatex \\ifdefined\\ifluatex \\ifluatexa \\")]

/-- What a file can say about Lua, and whether it runs programs. -/
def luaUses : List (String × Bool) := [
  ("50\\% \\directlua{tex.print(1)}", true), ("\\lua_now:n { tex.print(1) }", true), ("\\usepackage[x]{color, luacolor}", true),
  ("\\ifluatex\\else\\expandafter\\endinput\\fi\\RequirePackage{luacode}", true), ("\\tag{emoji}", false),
  ("% \\directlua{tex.print(1)}\n\\RequireLuaTeX\\usepackage{fontspec} % and not \\usepackage{luacode}", false)]

/-- What logs of pdfLaTeX say, and the engine that packages ask for there. -/
def complaints : List (String × Option Latex.Engine) := [
  ("(fontspec.sty\n! Fatal Package fontspec Error: The fontspec package requires either XeTeX or\n(fontspec)                      LuaTeX.\n\nType", some .xelatex),
  ("! Package unicode-math Error: Cannot be run with pdftex!\n(unicode-math)                Use XeLaTeX or LuaLaTeX instead.", some .xelatex),
  ("! Package luacode Error: LuaTeX is required for this package. Aborting..\n\n! Class cv Error: XeLaTeX is required.", some .xelatex),
  ("! Package luatexja-core Error: This package requires Lua(HB)(La)TeX.", some .lualatex),
  ("! Package hyperref Error: Wrong DVI mode driver option `dvips',\n(hyperref)                because pdfTeX or LuaTeX is running in PDF mode.", none),
  ("! Package hyperref Error: Wrong driver option `xetex',\n(hyperref)                because XeTeX is not detected.", some .xelatex),
  ("! \\directlua needs LuaTeX, which is not here.\nl.3 \\directlua", some .lualatex),
  (" * XeTeX is required to compile this document.\n * Sorry!\n\n! Emergency stop.\n<read *>", some .xelatex),
  (" * LuaHBTeX is required to compile this document.\n * Sorry!\n\n! Emergency stop.\n<read *>", some .lualatex),
  ("! LaTeX Error: Command \\XeLaTeX already defined.\n\nl.3 \\newcommand{\\XeLaTeX", none),
  ("! Undefined control sequence.\nl.7 In XeTeX \\foo\n", none), ("Package iftex Info: This is not XeTeX.", none),
  ("(./main.tex (./book.cls\n! Undefined control sequence.\nl.7 \\xeCJKsetup\n             {A}\n", some .xelatex),
  ("(./main.tex\n! Undefined control sequence.\n\\fonts ...: \\setmainfont \n                      {A}\nl.7 \\loadfonts\n", some .xelatex),
  ("(./main.tex (./book.cls)\n! Undefined control sequence.\nl.7 \\setmainfont\n              {A}\n", none)]

/-- What logs of pdfLaTeX say about a project with the picture `figures/logo.ps`, and whether LaTeX shows more of it. -/
def leftOut : List (String × Bool) := [
  ("Non-PDF special ignored!\n<special> PSfile=\"plot.eps\" llx=0 lly=0 urx=100 ury=100 rwi=1000 ", true),
  ("Non-PDF special ignored!\n<special> \" 0 0 moveto 10 10 lineto stroke", true), ("<special> ps:: gsave\n<plot-eps-converted-to.pdf, id=1, 9pt x 9pt>", true),
  ("Non-PDF special ignored!\n<special> papersize=595.0pt,842.0pt", false), ("<special> ps: gsave\n<photo.png, id=1, 9pt x 9pt>", false),
  ("! Undefined control sequence.\n\\c@lor@to@ps ->\\PSTricks \n _Not_Configured_For_This_Format\n<photo.png, id=1, 9pt x 9pt>", true),
  ("! LaTeX Error: Unknown graphics extension: .ps.", true), ("! LaTeX Error: Unknown graphics extension: .psd.", false),
  ("! LaTeX Error: File `logo' not found.", true), ("! LaTeX Error: File `figures/logo' not found.", true), ("! LaTeX Error: File `go' not found.", false)]

/-- What logs of LaTeX say about a project with the picture `photo.png`, and whether pdfLaTeX shows more of it. -/
def unreadable : List (String × Bool) := [
  ("! LaTeX Error: Cannot determine size of graphic in photo.png (no BoundingBox).", true), ("! LaTeX Error: File `photo' not found.", true),
  ("! LaTeX Error: Cannot determine size of graphic in plot.eps (no BoundingBox).", false), ("! LaTeX Error: File `plot' not found.", false)]

/-- Projects, and their main files. -/
def mainFiles : List (String × List (String × String) × Option String) :=
  let start := r"\documentclass{a}\begin{document}"
  [("a preamble in a file of its own", [("preamble.tex", r"\documentclass{a}"), ("thesis.tex", r"\input{preamble} \begin {document}")], some "thesis.tex"),
    ("both parts in files of their own",
      [("class.tex", r"\documentclass{a}"), ("text.tex", r"\begin{document}"), ("whole.tex", r"\input class \input{text.tex}")], some "whole.tex"),
    ("names that start from the folder of the main file",
      [("a/set/all.tex", r"\input{set/class}"), ("a/set/class.tex", r"\documentclass{a}"), ("a/x.tex", r"\input{set/all}\begin{document}")], some "a/x.tex"),
    ("parts that can be compiled alone",
      [("a.tex", r"\documentclass[b]{subfiles}\begin{document}" ++ "".pushn 'x' 99), ("b.tex", start ++ r"\subfile{a}")], some "b.tex"),
    ("another way to compile a document",
      [("draft.tex", r"\def\isDraft{}\renewcommand{\part}{}\input{paper}"), ("paper.tex", start ++ r"\ifdefined\isDraft\isDraft\fi\part{A}")],
      some "paper.tex"),
    ("a document that needs what another file defines",
      [("a4-long.tex", r"\input{a4}\input{main}"), ("a4.tex", r"\input{size}\input{main}"), ("main.tex", r"\documentclass[\size]{a}\begin{document}"),
        ("size.tex", r"\def\size{12pt}")], some "a4.tex"),
    ("the longest of several", [("a.tex", start), ("b.tex", start ++ r"\include{c}"), ("c.tex", "text")], some "b.tex"),
    ("a paper before what is sent with it", [("Cover_letter.tex", start ++ "text"), ("paper.tex", start), ("paper-SI.tex", start ++ "text")], some "paper.tex"),
    ("one that is further out", [("a/b.tex", start ++ "text"), ("c.tex", start), (".d.tex", start ++ "text")], some "c.tex"),
    ("one called main.tex", [("a/b.tex", start ++ "text"), ("a/main.tex", start), ("c/d.tex", "")], some "a/main.tex"),
    ("two that read each other", [("a.tex", start ++ r"\input{b}"), ("b.tex", start ++ r"\input{a}")], some "a.tex"),
    ("a class without a text", [("a.tex", r"\documentclass{a}"), ("b.tex", r"\section{B}")], some "a.tex"),
    ("no document", [("a.tex", "% \\documentclass{a}\r\\input{b}"), ("b.tex", r"\section{B}")], none)]

/-- A main file that reads others in several ways. -/
def reader : String := r"\documentclass[ngerman]{book}\input{preamble}
\begin{document}
\include{chapters/one} % \input{no}
\begin{otherlanguage}{english}\input two.tex
\end{otherlanguage}\selectlanguage{french} \input{three} \selectlanguage{italian}\subfile{four}
\import{parts/}{five}\verb|\input{no}|
\end{document}"

/-- A database with everything that can go wrong while someone writes it. -/
def database : String := r#"
Text between entries. @comment{anything}
@string{ams = "American Mathematical Society"}
@book{knuth1984, author = {Donald E. Knuth}, title = "The {\TeX}book", year = 1984}
@article{ErdosRenyi, author = {Erd{\H o}s, P. and R{\'e}nyi, Alfr{\'e}d}, title = {On {Random}
  Graphs~{I}}, date = {1959-11-02}}
@InProceedings{many, author = "Ludwig van Beethoven and {The {CERN} Group} and C C and D D and E E and F F and G G and H H and I I",
  booktitle = ams # {, 2nd}}
@misc{others, editor = {Aho, A. and others}, title = {}}
@book{unfinished, title = {Never closed, year = 1999
"#

def publications : List Publication := [
  { key := "knuth1984", author := "Knuth", title := "The TeXbook", year := "1984" },
  { key := "ErdosRenyi", author := "Erdős, Rényi", title := "On Random Graphs I", year := "1959" },
  { key := "many", author := "van Beethoven, The CERN Group, C, D, E, F, G, H and others",
    title := "American Mathematical Society, 2nd", year := "" },
  { key := "others", author := "Aho, others", title := "", year := "" },
  { key := "unfinished", author := "", title := "", year := "" }]

/-- A list of references that is written out in the document. -/
def written : String := r"\begin{thebibliography}{9}
\bibitem{knuth} D. E. Knuth. \newblock \emph{The \TeX{}book}, 1984.

\bibitem[Lamport(1994)]{lamport} Leslie Lamport,
  \LaTeX.
\end{thebibliography}"

/-- The main file of a project. -/
def mainFileOf (files : List (String × String)) : Option String :=
  (files.foldl (init := ({} : Latex.Sources)) fun sources (path, text) => sources.add path text.toUTF8).main?

/-- Checks that the time for something grows with its size and not with the square of it: `whole` is four times as large as `part`. Other
programs on the computer can hold up one try. -/
def checkGrowth {α β : Type} (label : String) (part whole : α) (work : α → β) : Checks Unit := do
  let time (input : α) : IO Nat := do
    let started ← IO.monoNanosNow
    discard <| IO.mkRef (work input)
    return ((← IO.monoNanosNow) - started) / 1000
  let mut (short, long) := (0, 0)
  for _ in [0:4] do
    (short, long) := (← time part, ← time whole)
    if long ≤ 8 * short + 5000 then break
  check s!"{label} takes {long / 1000} ms, a quarter of that {short / 1000} ms" (long ≤ 8 * short + 5000)

/-- Sources that make a slow reader take the longest. -/
def hard : List String := [
  "\\section{", "\\begin{a}", "\\begin{a}\\end{b}", "\\label{a}", "\\def\\a", "\\bibitem{a}", "\\begin{align}\\label{a}\\\\",
  "\\begin{verbatim}", "@book{a,", "{", "\\verb|", "\\caption{\\"]

def all : Checks Unit := do
  for (name, source, expected) in sources do
    checkEq s!"labels: {name}" (labels source) expected
  for (source, expected) in definitions do
    checkEq s!"definition: {source}" (Latex.index "main.sty" source).commands expected
  let meanings := .ofList ((Latex.index "main.sty" explained).meanings.map fun meaning => (meaning.name, meaning))
  for (source, expected) in titles do
    checkEq s!"title: {source}" (Latex.readableWith meanings source) expected
  checkEq "a definition that is long, and one for insiders"
    (Latex.index "main.sty" (r"\makeatletter\def\my@part{x}\newcommand{\long}{" ++ "".pushn 'x' 300 ++ "}")).meanings []
  for (source, expected) in languages do
    let index := Latex.index "main.tex" source
    checkEq s!"language: {source}" (index.language, index.mainLanguage) expected
  for (name, files, expected) in projects do
    let choice := Latex.Engine.choose (List.lookup · files) "thesis/main.tex"
    checkEq s!"engine: {name}" (choice.engine, choice.isAsked) (expected, false)
  for (name, files, expected) in mainFiles do
    checkEq s!"main file: {name}" (mainFileOf files) expected
  for (source, expected) in comments do
    checkEq s!"engine: {source.trimAscii}" (Latex.Engine.asked? source) expected
  for (log, expected) in complaints do
    checkEq s!"engine asked for: {log}" (Latex.Engine.wantedIn? log [.xelatex, .lualatex]) expected
  checkEq "one that is not among the others is not chosen"
    ([[.lualatex], []].map (Latex.Engine.wantedIn? "! Class cv Error: This needs LuaLaTeX, not XeLaTeX.")) [some .lualatex, none]
  for (log, isLatexBetter) in leftOut do
    checkEq s!"pdfLaTeX leaves something out: {log}" (Latex.Engine.wantedIn? log [.xelatex, .latex] #["main.tex", "figures/logo.ps"])
      (if isLatexBetter then some .latex else none)
  for (log, isPdflatexBetter) in unreadable do
    checkEq s!"LaTeX leaves something out: {log}" (Latex.Engine.wantedIn? log [.xelatex, .pdflatex] #["photo.png", "plot.eps"])
      (if isPdflatexBetter then some .pdflatex else none)
  for (source, expected) in insisting do
    checkEq s!"answered as by LuaLaTeX: {source}" (Latex.Engine.answered source) expected
  for (source, expected) in luaUses do
    checkEq s!"runs programs in Lua: {source}" (Latex.Engine.usesLua source) expected
  let choose (comment : String) (configured : Option Latex.Engine) : Latex.Engine × Bool :=
    let { engine, isAsked, .. } := Latex.Engine.choose (some s!"{comment}\n{·}{r"\documentclass{article}\usepackage{fontspec}"}") "a.tex" configured
    (engine, isAsked)
  checkEq "a comment counts before what the project is configured for, and that before what is loaded"
    [choose "% !TeX program = pdflatex" (some .lualatex), choose "%" (some .lualatex), choose "%" none]
    [(.pdflatex, true), (.lualatex, true), (.xelatex, false)]
  checkEq "files that are read" (Latex.index "main.tex" reader).reads
    [("preamble", none), ("chapters/one", none), ("two.tex", some "en"), ("three", some "fr_FR"), ("four", some "it_IT"), ("parts/five", some "it_IT")]
  checkEq "how many words a file has" (Latex.index "main.tex" "\\section{One two}\nThree four \\input{five} six.").words { text := 3, headings := 2 }
  checkEq "how often commands are used"
    ((Latex.index "main.tex" r"\section*{A} \alpha\alpha_1 \begin{proof} \end{proof} \my@part \% $\beta$").uses.toArray.qsort
      (·.1 < ·.1)).toList
    [(r"\alpha", 2), (r"\begin{proof}", 1), (r"\beta", 1), (r"\section", 1)]
  checkEq "a database" (Latex.index "refs.bib" database).publications publications
  checkEq "references in the document" ((Latex.index "main.tex" written).publications.map fun entry => (entry.key, entry.title))
    [("knuth", "D. E. Knuth. The TeXbook, 1984."), ("lamport", "Leslie Lamport, LaTeX.")]
  checkEq "a file of another kind" (Latex.index "notes.txt" r"\label{a}").labels []
  let ordinary := "\n\n".intercalate (sources.map (·.2.1) ++ definitions.map (·.1) ++ [written])
  for (name, piece) in ("such sources", ordinary) :: hard.map fun piece => (piece, piece) do
    let long (size : Nat) : String := String.join (List.replicate (size / piece.utf8ByteSize) piece)
    for path in ["main.tex", "refs.bib"] do
      checkGrowth s!"a megabyte of {name} in {path}" (long 250000) (long 1000000) (Latex.index path)
  -- Each of them reads 100 others.
  let crowd (size : Nat) : List (String × String) :=
    ("class.tex", r"\documentclass{a}\begin{document}") :: (List.range size).map fun number =>
      (s!"{number}.tex", r"\input{class}" ++ String.join ((List.range 100).map fun other => s!"\\input\{{(number + other) % size}}"))
  checkEq "the main file among many that read each other" (mainFileOf (crowd 500)) (some "class.tex")
  checkGrowth "the main file among 1000 of them" (crowd 250) (crowd 1000) mainFileOf

end Tests.LatexIndex

def main : IO UInt32 := do
  let (_, failed) ← Tests.LatexIndex.all.run 0
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
