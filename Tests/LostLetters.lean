import Font.OpenType.Open
import Pdf.LostLetters
import Tests.TexLive
import Tex.Live

/-!
What the log says about letters that are missing in the PDF:

    lake exe test-lost-letters

It needs a TeX Live with the fonts of the documents below, and the formats that `lake exe latex-format` makes.
-/

open Tests
open System (FilePath)

/-- A document, and what its log has to say about its letters. -/
structure Case where
  name : String
  engine : String := "xelatex"
  /-- Whether the pages go to a DVI file. -/
  writesDvi : Bool := false
  /-- What `main.tex` has. -/
  text : String
  /-- What the project has besides. -/
  files : List (String × String) := []
  /-- Whether TeX says itself that fonts do not have some letters. -/
  isShort : Bool := true
  said : List String := []

def cases : List Case := [
  { name := "letters that the author has typed", text := r"\documentclass{article}
\usepackage{fontspec}
\begin{document}
\section{The angle α}
The angles α and β, and \textbf{α}.
\end{document}", said := [
      r"leantex Warning: Latin Modern Roman has none of the characters α and β, so 4 characters are missing in the PDF. \setmainfont{NewCM10-Regular} looks the same and has them all.",
      r"   -- main.tex, line 4: \section{The angle α"] },
  { name := "a long text in a font that has none of its letters", text := r"\documentclass{article}
\usepackage{fontspec}
\begin{document}
\newcount\n \loop\ifnum\n<100 \advance\n1 天地玄黄宇宙洪荒 \repeat
\end{document}", said := [
      r"leantex Warning: Latin Modern Roman has none of the characters 天, 地, 玄 and 5 others, so 800 characters are missing in the PDF. \usepackage{xeCJK} brings a font with them all.",
      r"   -- main.tex, line 4: \newcount\n \loop\ifnum\n<100 \advance\n1 天"] },
  { name := "letters from commands and from a class of the project", text := r"\documentclass{my}
\newcommand{\badge}{★}
\newenvironment{claim}{▶}{◀}
\newcommand{\phone}{☎}\newcommand{\mobile}{✆}
\begin{document}
It's a\badge\ and a ``b''\badge.
\begin{claim}Yes.\end{claim}
\'Etude (\phone\mobile): caf\'e\badge
\end{document}", files := [("my.cls", r"\LoadClass{article}
\RequirePackage{fontspec}
\AtBeginDocument{✓}")], said := [
      r"leantex Warning: Latin Modern Roman has no “✓” for my.cls, so it is missing in the PDF. \fontspec{FreeSerif.otf} has it.",
      r"   -- main.tex, line 1: \documentclass",
      r"leantex Warning: Latin Modern Roman has no “★” for \badge, so 3 of them are missing in the PDF. \fontspec{FreeSerif.otf} has it.",
      r"   -- main.tex, line 6: It's a\badge",
      r"leantex Warning: Latin Modern Roman has no “▶” for \begin{claim}, so it is missing in the PDF. \fontspec{FreeSerif.otf} has it.",
      r"   -- main.tex, line 7: \begin{claim}",
      r"leantex Warning: Latin Modern Roman has no “◀” for \end{claim}, so it is missing in the PDF. \fontspec{FreeSerif.otf} has it.",
      r"   -- main.tex, line 7: \begin{claim}Yes.\end{claim}",
      r"leantex Warning: Latin Modern Roman has no “☎” for \phone, so it is missing in the PDF. \fontspec{FreeSerif.otf} has it.",
      r"   -- main.tex, line 8: \'Etude (\phone",
      r"leantex Warning: Latin Modern Roman has no “✆” for \mobile, so it is missing in the PDF. \fontspec{FreeSerif.otf} has it.",
      r"   -- main.tex, line 8: \'Etude (\phone\mobile"] },
  { name := "what the author is told to use", text := r"\documentclass{article}
\usepackage{fontspec,polyglossia,xeCJK,unicode-math}
\setmainfont{NewCM10-Regular}\setsansfont{NewCMSans10-Regular}\setmonofont{NewCMMono10-Regular}
\newfontfamily\arabicfont[Script=Arabic]{Amiri-Regular.ttf}\newfontfamily\hebrewfont[Script=Hebrew]{DavidCLM-Medium.otf}
\begin{document}
saṁskr̥ta α ж \textbf{α ж} \emph{α ж} \textsf{α ж} \texttt{α ж} $α$ 天地 {\arabicfont مرحبا} {\hebrewfont שלום} {\fontspec{FreeSerif.otf} ✓}
\end{document}", isShort := false },
  { name := "letters that nobody would see", text := r"\documentclass{article}
\usepackage{fontspec}
\newlength{\size}
\begin{document}
\settowidth{\size}{α}\phantom{β}{\nullfont γ}\emph{saṁ} a^^^^2061b
\end{document}" },
  { name := "a hyphen that TeX adds", text := r"\documentclass{article}
\usepackage{fontspec}
\begin{document}
\fontspec{FonetikaDaniaIwonaeRegular.ttf}
\parbox{1.5cm}{\hspace{0pt}representative and more representatives}
\end{document}", said := [
      r"leantex Warning: FonetikaDaniaIwonae has no “-”, so 2 of them are missing in the PDF.",
      r"   -- main.tex, line 5: \parbox{1.5cm}{\hspace{0pt}repres"] },
  { name := "formulas", text := r"\documentclass{article}
\begin{document}
$α + \alpha$
\end{document}", said := [
      r"leantex Warning: Computer Modern has no “α”, so it is missing in the PDF. \usepackage{unicode-math} brings Latin Modern Math, which has it.",
      r"   -- main.tex, line 3: $α"] },
  { name := "formulas with pdfLaTeX", engine := "latex", text := r"\documentclass{article}
\usepackage{mathrsfs}
\begin{document}
$\mathscr{ABa\Gamma}$
\end{document}", said := [
      r"leantex Warning: rsfs has none of the characters a and \Gamma, so 2 characters are missing in the PDF.",
      r"   -- main.tex, line 4: $\mathscr{ABa"] },
  { name := "a drawing in PostScript beside virtual fonts", engine := "latex", writesDvi := true, text := r"\documentclass{article}
\usepackage{mathptmx,mathrsfs,pstricks}
\begin{document}
The frame \psframebox{$x + \mathscr{Bc}$} has $\mathscr{d}$ beside it.
\end{document}", said := [
      r"leantex Warning: rsfs has none of the characters c and d, so 2 characters are missing in the PDF.",
      r"   -- main.tex, line 4: The frame \psframebox{$x + \mathscr{Bc"] }]

def testCase (trees : Array FilePath) (case : Case) : TestM Unit := IO.FS.withTempDir fun folder => do
  let { name, engine, writesDvi, text, files, isShort, said } := case
  let build : FilePath := ".lake" / "build"
  for (path, text) in ("main.tex", text) :: files do IO.FS.writeFile (folder / path) text
  let arguments := #["--input", folder.toString, "--output", folder.toString] ++ trees.flatMap (#["--texmf", ·.toString]) ++
    #["--format", (build / s!"{engine}.fmt").toString, "--sources"] ++ (if writesDvi then #["--dvi"] else #[]).push "main.tex"
  discard <| IO.Process.output { cmd := (build / "bin" / "leantex").toString, args := arguments }
  let lines := (← IO.FS.lines (folder / "main.log")).toList
  let found := (lines.zip (lines.drop 1)).flatMap fun (line, next) =>
    if line.startsWith "leantex Warning: " && line.contains "missing in the PDF" then [line, next] else []
  check name (found == said) (String.join (found.map ("\n" ++ ·)))
  check s!"{name}, without an error" (!lines.any (·.startsWith "! "))
  check s!"{name}, and what TeX says itself" (lines.any (·.startsWith "Missing character") == isShort)

/-- The letters that a remedy helps with. -/
def lettersOf (remedy : Pdf.LostLetters.Remedy) : List Char :=
  (remedy.runs.toList.flatMap fun (first, last) => List.range' first (last + 1 - first)).filterMap fun number =>
    if remedy.has number.toUInt32 && (Pdf.LostLetters.written? number.toUInt32).isSome then some (.ofNat number) else none

/-- A font may have letters that a package takes from elsewhere. So this sets all that the packages are said to bring. TeX takes long for
a paragraph with all of them. -/
def packages : Case :=
  let lettersFor (name : String) : List Char := (Pdf.LostLetters.remedies.get.filter (·.words.contains name)).flatMap lettersOf
  { name := "what packages bring", isShort := false, text := s!"\\documentclass\{article}
\\usepackage\{unicode-math,xeCJK}
\\begin\{document}
{" ".intercalate ((lettersFor "unicode-math").map fun letter => s!"${letter}$")}

{"\n".intercalate ((lettersFor "xeCJK").map fun letter => if letter.toNat % 32 == 0 then s!"\n{letter}" else letter.toString)}
\\end\{document}" }

/-- What the author is told to use must have the letters. -/
def testRemedies : TestM Unit := do
  let files ← texLiveFiles
  let library ← Font.OpenType.Library.make files
  let encoded := ((← files.read "t1enc.dfu").bind String.fromUTF8?).getD ""
  for remedy@{ audience, words, .. } in Pdf.LostLetters.remedies.get do
    let named := (((words.splitOn "{").getLastD "").splitOn "}").headD ""
    let name := ([("xeCJK", "Yinshui Song"), ("fontenc", "Latin Modern Roman"), ("unicode-math", "Latin Modern Math")].lookup named).getD
      (if named.contains '.' then s!"[{named}]" else named)
    let font? ← library.open? name 655360
    let has (letter : Char) : Bool :=
      if audience == "old" then
        encoded.contains s!"\\DeclareUnicodeCharacter\{{(String.ofList ((Nat.toDigits 16 (0x10000 + letter.toNat)).drop 1)).toUpper}}"
      else font?.any (·.font.face.has letter.val)
    let letters := lettersOf remedy
    let missing := letters.filter (!has ·)
    check s!"{words}: that is right" (!letters.isEmpty && missing.isEmpty) s!"{missing.take 20}"

def main : IO UInt32 := runTests do
  let trees ← Tex.findTexLive
  for case in cases ++ [packages] do testCase trees case
  testRemedies
