import Net.Labels
import Tests.TexLive
import Tex.Live
import Web.TexLog

/-!
The server against TeX Live's `latexmk`, for projects with a `latexmkrc`. Their documents tell in the log what they find, and that has to
be the same, as well as the lists of references and the indexes:

    lake exe test-latexmk

It needs the formats that `lake exe latex-format` makes.
-/

open Net Tests
open System (FilePath)

/-- A project, whose document is `main.tex`. -/
structure Project where
  name : String
  files : List (String × String)
  /-- The files that both have to write. -/
  products : List String := []
  /-- Whether TeX Live needs `advice` for it. Then a warning of the server has to name that. -/
  needsAdvice : Bool := false
  /-- Whether TeX Live has errors in it that the server must not have. -/
  isMended : Bool := false

/-- A class that lets a document tell something. In the end it tells how many pages it has. -/
def telling : String := r"\LoadClass{article}\newcommand\tell[1]{\typeout{TOLD #1}}\AtEndDocument{\tell{pages: \arabic{page}}}"

/-- A database for BibTeX. -/
def references : String := "@misc{a, title = {A}, author = {Ann Other}}\n@misc{b, title = {B}, author = {Bob Other}}\n\
  @misc{c, title = {C}, author = {Cleo Other}, year = 2001}"

/-- What TeX Live needs in front of a document in RevTeX, or else some tables never end. -/
def advice : String := r"\makeatletter\appdef\@mkpream@relax{\let\@endpbox\relax\let\ar@align@mcell\relax}\makeatother"

/-- A document in RevTeX with such tables, and a version of the package for them. -/
def revtex (version : String) : String := r"\documentclass{revtex4-2}\usepackage{array}" ++ version ++ r"\begin{document}
\newcommand\tell[1]{\setbox0\vbox{\begin{tabular}#1 long enough for two lines & b\\ c & d\\ \end{tabular}}%
  \typeout{TOLD \the\wd0, \the\ht0, \the\dp0}\box0}
\tell{{p{2cm}l}}\tell{{|b{2cm}|>{\raggedright}p{3cm}|}}\tell{{m{2cm}m{1mm}} x & \multicolumn{1}{m{1cm}}{two lines}\\}\tell{{*2{p{2cm}}} \begin{tabular}{p{1cm}}in\end{tabular}}\end{document}"

def projects : List Project := [
  { name := "folders to search"
    files := [
      ("latexmkrc", r"$pdf_mode = 1;
$ENV{'TEXINPUTS'} = './styles//:' . $ENV{'TEXINPUTS'};
ensure_path('TEXINPUTS', './parts', 'more//');"),
      ("main.tex", r"\documentclass{own}\usepackage{deep,near,twice,geometry}
\begin{document}\input{chapter}\input{two/note}\IfFileExists{old.tex}{\tell{hidden}}{\tell{nothing hidden}}x\end{document}"),
      ("styles/own.cls", telling), ("styles/a/b/deep.sty", r"\tell{deep}"), ("near.sty", r"\tell{near}"),
      ("styles/near.sty", r"\tell{not so near}"), ("styles/twice.sty", r"\tell{twice in styles}"),
      ("more/x/twice.sty", r"\tell{twice in more}"),
      ("styles/geometry.sty", r"\tell{another geometry}"), ("parts/chapter.tex", r"\tell{chapter}"), ("more/two/note.tex", r"\tell{note}"),
      ("styles/.git/old.tex", "")] },
  { name := "an engine, and folders for its files"
    files := [
      (".latexmkrc", "$pdf_mode = 5;\n$xelatex = 'xelatex -shell-escape %O %S';\nensure_path('TEXINPUTS', './styles');"),
      ("main.tex", r"\documentclass{own}\usepackage{fontspec}\begin{document}
\ifdefined\XeTeXversion\tell{XeTeX}\fi\setmainfont{texgyretermes-regular.otf}\tell{\fontname\font}x\end{document}"),
      ("styles/own.cls", telling)] },
  { name := "what is read before the document, and a time zone"
    files := [
      (".latexmkrc", r"$pdf_mode = 1;
$pre_tex_code = '\newcommand\final{yes}\PassOptionsToPackage{dvipsnames}{color}';
alt_tex_cmds();
$ENV{TZ} = 'Asia/Kathmandu';"),
      ("latexmkrc", "$pdflatex = 'none of this counts';"),
      ("main.tex", r"\documentclass{own}\usepackage{color}\begin{document}\tell{final: \final}\tell{job: \jobname}\tell{clock \the\time}
\makeatletter\@ifpackagewith{color}{dvipsnames}{\tell{names of colours}}{}x\end{document}"),
      ("own.cls", telling)] },
  { name := "references by BibTeX", products := ["main.bbl"]
    files := [
      ("latexmkrc", r#"$pdf_mode = 1; $bibtex_use = 2;
foreach my $path ('BIBINPUTS', 'BSTINPUTS') { ensure_path($path, './lists//'); }
$bibtex = 'bibtex -min-crossrefs=1 %O %B';"#),
      ("main.tex", r"\documentclass{own}\begin{document}\nocite{child}\bibliographystyle{short}\bibliography{deep}\end{document}"),
      ("own.cls", telling ++ r"\AtEndDocument{\tell{entries: \arabic{enumiv}}}"),
      ("lists/styles/short.bst", "ENTRY { title } {} {}\nFUNCTION { misc } { \"\\bibitem{\" cite$ * \"} \" * title * write$ newline$ }\n\
        READ\nFUNCTION { begin } { \"\\begin{thebibliography}{9}\" write$ newline$ }\nEXECUTE { begin }\nITERATE { call.type$ }\n\
        FUNCTION { end } { \"\\end{thebibliography}\" write$ newline$ }\nEXECUTE { end }\n"),
      ("lists/of/books/deep.bib", "@misc{child, title = {A}, crossref = {parent}}\n@misc{other, title = {B}}\n\
        @misc{parent, title = {C}}")] },
  { name := "a list of references for each chapter", products := ["parts/one.bbl", "parts/two.bbl"]
    files := [
      ("latexmkrc", "$pdf_mode = 1;"),
      ("main.tex", r"\documentclass{own}\usepackage[numbers]{natbib}\usepackage{chapterbib}
\begin{document}\include{parts/one}\include{parts/two}\end{document}"),
      ("own.cls", telling), ("parts/one.tex", r"\section{One}\cite{b}\bibliographystyle{plainnat}\bibliography{refs}"),
      ("parts/two.tex", r"\section{Two}\cite{a,c}\bibliographystyle{unsrtnat}\bibliography{refs}"),
      ("refs.bib", references), ("parts/refs.bib", "@misc{b, title = {Not this one}}")] },
  { name := "a list of references for some kinds", products := ["main.bbl", "web.bbl", "more.bbl"]
    files := [
      ("latexmkrc", "$pdf_mode = 1;"),
      ("main.tex", r"\documentclass{own}\usepackage{multibib}\newcites{web,more}{Pages,More}\begin{document}
\cite{a}\citeweb{b}\citemore{c,a}\bibliographystyle{plain}\bibliography{refs}\bibliographystyleweb{alpha}\bibliographyweb{refs}
\bibliographystylemore{unsrt}\bibliographymore{refs}\end{document}"),
      ("own.cls", telling), ("refs.bib", references)] },
  { name := "a list of references for some parts", products := ["main.bbl", "bu1.bbl", "bu2.bbl"]
    files := [
      ("latexmkrc", "$pdf_mode = 1;"),
      ("main.tex", r"\documentclass{own}\usepackage{bibunits}\begin{document}
\begin{bibunit}[plain]\cite{c}\putbib[refs]\end{bibunit}\begin{bibunit}[unsrt]\cite{c,a}\putbib[refs]\end{bibunit}
\cite{b}\bibliographystyle{alpha}\bibliography{refs}\end{document}"),
      ("own.cls", telling), ("refs.bib", references)] },
  { name := "a finished list of references"
    files := [
      ("latexmkrc", "$pdf_mode = 1;"),
      ("main.tex", r"\documentclass{revtex4-2}\begin{document}\cite{a}\footnote{b}\bibliography{refs}
\typeout{TOLD entries: \arabic{enumiv}}\end{document}"),
      ("main.bbl", r"\begin{thebibliography}{1}\bibitem{a}A\bibitem{Note1}B\bibitem{c}C\end{thebibliography}")] },
  { name := "what LaTeX mends in packages of others"
    files := [("main.tex", r"\documentclass{own}\begin{document}\tell{\LaTeXFirstAidVersion}x\end{document}"), ("own.cls", telling)] },
  { name := "tables of RevTeX that never end in TeX Live", needsAdvice := true, files := [("main.tex", revtex "")] },
  { name := "tables of RevTeX with a version that the author names", files := [("main.tex", revtex "[=2016-10-06]")] },
  { name := "theorems that share the counter of their own name", isMended := true
    files := [
      ("main.tex", r"\documentclass{own}\usepackage{amsthm}\newcounter{claim}\newtheorem{claim}[claim]{Claim}\usepackage{thmtools,hyperref}
\declaretheorem[numberwithin=section]{theorem}\declaretheorem[sibling=theorem]{lemma}
\usepackage{aliascnt}\newtheorem{fact}[lemma]{Fact}
\newcommand\state[1]{\begin{#1}\tell{\csname the#1\endcsname, \csname @currentHref\endcsname}\end{#1}}
\begin{document}\section{A}\state{theorem}\state{lemma}\state{fact}\state{claim}\state{claim}\section{B}\state{lemma}\end{document}"),
      ("own.cls", telling)] },
  { name := "references by Biber", products := ["main.bbl"]
    files := [
      ("latexmkrc", "$pdf_mode = 1;\n$biber = 'biber -l sv %O %S';\n$ENV{'BIBINPUTS'} = './lists//:' . $ENV{'BIBINPUTS'};"),
      ("main.tex", r"\documentclass{own}\usepackage{biblatex}\addbibresource{deep.bib}
\begin{document}\nocite{*}\printbibliography\end{document}"),
      ("own.cls", telling),
      ("lists/a/deep.bib", "@misc{a, author = {Åström, A.}, title = {A}}\n@misc{o, author = {Örn, B.}, title = {B}}\n\
        @misc{z, author = {Zorn, C.}, title = {C}}\n@misc{b, author = {Berg, D.}, title = {D}}")] },
  { name := "an index and a nomenclature", products := ["main.ind", "main.nls"]
    files := [
      ("latexmkrc", r#"$pdf_mode = 1;
my @styles = glob('*.ist');
$makeindex = "makeindex -l -s $styles[0] %O -o %D %S";
add_cus_dep('nlo', 'nls', 0, 'nomenclature');
sub nomenclature {
  my ($base, $path) = fileparse($_[0]);
  my $style = -e 'signs.sty' ? 'signs' : 'nomencl';
  return system("makeindex -s $style.ist -o ${path}$base.nls $path$base.nlo");
}"#),
      ("main.tex", r"\documentclass{own}\usepackage{makeidx,nomencl}\makeindex\makenomenclature
\begin{document}a\index{b c}\index{bb}\nomenclature{$c$}{Speed}\nomenclature{$a$}{Area}\printnomenclature\printindex\end{document}"),
      ("own.cls", telling),
      ("dots.ist", "delim_0 \"\\\\dotfill \"\nheadings_flag 1\nheading_prefix \"{\\\\bfseries \"\nheading_suffix \"}\\n\"")] }]

/-- What a document tells. -/
def toldIn (log : String) : List String := (log.splitOn "\n").filterMap fun line => (line.dropPrefix? "TOLD ").map (·.copy)

/-- The time that a document tells is right if it is the same up to some minutes. -/
def isSame (ours theirs : String) : Bool :=
  let minutes? (line : String) : Option Nat := (line.dropPrefix? "clock ").bind (·.toNat?)
  match minutes? ours, minutes? theirs with
  | some one, some other => (one + 24 * 60 - other + 5) % (24 * 60) ≤ 10
  | _, _ => ours == theirs

/-- What both make of a project: what the document tells, and the products. -/
structure Outcome where
  told : List String
  products : List (Option String)
  problems : Array Web.Problem := #[]

def readIn (folder : FilePath) (products : List String) : IO (List (Option String)) :=
  products.mapM fun (name : String) => do
    if ← (folder / name).pathExists then some <$> IO.FS.readFile (folder / name) else return none

def Project.byLatexmk (project : Project) (folder : FilePath) : IO Outcome := do
  for (name, text) in project.files do
    IO.FS.createDirAll ((folder / name).parent.getD folder)
    IO.FS.writeFile (folder / name) <|
      if project.needsAdvice then text.replace r"\begin{document}" (advice ++ r"\begin{document}") else text
  discard <| IO.Process.output { cmd := "latexmk", args := #["-interaction=nonstopmode", "main.tex"], cwd := folder }
  let log := String.fromUTF8Lossy (← IO.FS.readBinFile (folder / "main.log"))
  return { told := toldIn log, products := ← readIn folder project.products }

def Project.byServer (project : Project) (compiler : Compiler) (folder : FilePath) : IO Outcome := do
  let sources := project.files.toArray.map fun (path, text) => ({ path, content := .text text } : Compiler.Source)
  let { log, .. } ← compiler.compile folder sources "main.tex" fun made _ => return made
  return { told := toldIn log, products := ← readIn (folder / "output") project.products, problems := Web.TexLog.problems log }

def testProjects (compiler : Compiler) : TestM Unit := do
  let tasks ← projects.mapM fun project => IO.asTask (prio := .dedicated) <| IO.FS.withTempDir fun folder => do
    let folder ← IO.FS.realPath folder
    return (← project.byServer compiler (folder / "ours"), ← project.byLatexmk (folder / "theirs"))
  for (project, task) in projects.zip tasks do
    let (ours, theirs) ← IO.ofExcept task.get
    let areSame := ours.told.length == theirs.told.length && (ours.told.zip theirs.told).all fun (our, their) => isSame our their
    check s!"{project.name}: what the document finds" (areSame && !theirs.told.isEmpty) s!"{ours.told} should be {theirs.told}"
    for ((name, our), their) in (project.products.zip ours.products).zip theirs.products do
      check s!"{project.name}: {name}" (our == their && their.isSome) s!"{repr our} should be {repr their}"
    let messages := ours.problems.map (·.message)
    check s!"{project.name}: advice" (messages.any (·.contains advice) == project.needsAdvice) s!"{messages}"
    check s!"{project.name}: no errors" (!project.isMended || ours.problems.all (·.severity != .error)) s!"{messages}"

def main : IO UInt32 := runTests do
  let build : FilePath := ".lake" / "build"
  let programs := (← IO.appPath).parent.getD "."
  let compiler : Compiler := {
    sandbox := ← Sandbox.Tool.find?
    leantex := programs / "leantex", leanbib := programs / "leanbib"
    leanbiber := programs / "leanbiber", leanindex := programs / "leanindex"
    texmf := ← Tex.findTexLive
    format := build / "latex.fmt", xelatexFormat := build / "xelatex.fmt" }
  let packages := ["aliascnt.sty", "biblatex.sty", "bibunits.sty", "chapterbib.sty", "fontspec.sty", "multibib.sty", "natbib.sty",
    "nomencl.sty", "revtex4-2.cls", "texgyretermes-regular.otf", "thmtools.sty"]
  ifInstalled packages "projects with a latexmkrc" (testProjects compiler)
