import Tests.Web.Editor
import Web.Slot

/-! What is being typed at the caret. -/

open Web

namespace WebTests

private def slotIn (text : String) : Option Slot :=
  let editor := marked text
  Slot.at? editor.sheet editor.selections.main.head

def slotTests : Check Unit := do
  for (text, subject, start, word) in ([
      ("\\|", .command, 0, "\\"),
      ("a \\inc|", .command, 2, "\\inc"),
      ("a \\\\\\inc|", .command, 4, "\\inc"),
      ("\\begin{|}", .environment, 7, ""),
      ("\\begin{align*|", .environment, 7, "align*"),
      ("\\end{al|}", .ending, 5, "al"),
      ("\\ref{eq:on|}", .label, 5, "eq:on"),
      ("\\cref{a, b|}", .label, 9, "b"),
      ("\\crefrange{a}{b|}", .label, 14, "b"),
      ("\\hyperref[se|]{here}", .label, 10, "se"),
      ("\\cite{kn|}", .publication, 6, "kn"),
      ("\\cite{a,\n  b|}", .publication, 11, "b"),
      ("\\citep*[see][p. 2]{a,|}", .publication, 21, ""),
      ("\\textcites(see)[2]{a}[3]{b|}", .publication, 25, "b"),
      ("\\autocite[see \\emph{x}]{k|", .publication, 24, "k"),
      ("\\cite{Knuth 84|}", .publication, 6, "Knuth 84"),
      ("\\input{chapters/in|}", .file ["tex", "tikz", "pgf"] "tex", 7, "chapters/in"),
      ("\\includegraphics[width=1cm]{pl|}", .file ["pdf", "png", "jpg", "jpeg", "eps"], 28, "pl"),
      ("\\addbibresource{r|}", .file ["bib"], 16, "r"),
      ("\\bibliography{a,b|}", .file ["bib"] "bib", 16, "b"),
      ("\\usepackage[utf8]{inp|}", .package, 18, "inp"),
      ("\\documentclass{ar|}", .documentClass, 15, "ar"),
      ("\\bibliographystyle{pl|}", .bibliographyStyle, 19, "pl")] : List (String × Subject × Nat × String)) do
    expect s!"what is typed in {repr text}" ((slotIn text).map ({ · with isListed := false })) (some { subject, start, word })
  for (text, isListed) in ([("\\cite{a|}", true), ("\\usepackage{a|}", true), ("\\bibliography{a|}", true), ("\\includeonly{a|}", true),
      ("\\Cref{a|}", true), ("\\crefrange{a}{b|}", false), ("\\eqref{a|}", false), ("\\input{a|}", false)] : List (String × Bool)) do
    expect s!"whether another name can follow in {repr text}" ((slotIn text).map (·.isListed)) (some isListed)
  for text in ["\\renewcommand{\\no|}", "\\renewcommand\\no|"] do
    expect s!"a command that is only named in {repr text}" ((slotIn text).map (·.isNamed)) (some true)
  for text in ["|", "word|", "\\\\|", "\\\\inc|", "\\emph{a|}", "\\frac{a}{b|}", "\\cite{a}|", "\\cite[p. 2|]{a}", "a, b|",
      "\\newcommand{\\no|}", "\\def\\no|", "\\let\\no|", "\\section{\\ref{a} b|}", "\\href{a|}{b}", "% \\inc|",
      "a % \\cite{b|}", "\\begin{verbatim}\n\\inc|\n\\end{verbatim}", "\\verb+\\inc|+", "\\cite{a\n\nb|}", "{a|}",
      "\\setcitestyle{a|}"] do
    expect s!"nothing to offer in {repr text}" (slotIn text) none
  let bib := Editor.open_ .bib 40 { text := .ofString "\\inc" }
  expect "nothing to offer in a file of another kind" (Slot.at? bib.sheet 4) none

  for (word, next, goesOn) in ([("\\inc|", some 'l', true), ("\\inc|", some '{', false), ("\\inc|", none, false),
      ("\\ref{a|}", some '}', false), ("\\ref{a|}", some ',', false), ("\\ref{a|}", some 'b', true),
      ("\\ref{a|}", some ':', true), ("\\ref{a|", some '\\', false)] : List (String × Option Char × Bool)) do
    expect s!"whether {repr word} goes on with {repr next}" ((slotIn word).map (·.goesOn next)) (some goesOn)

end WebTests
