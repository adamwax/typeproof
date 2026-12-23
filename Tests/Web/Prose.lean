import Latex.Prose
import Tests.Web.Check

/-! What readers read in a source: its words, their languages, and how many there are. -/

namespace WebTests

open Collab (WordCount)
open Latex (Word usualDictionary)
open Web

/-- The words of a source, each with its dictionary in front if that is not the usual one. -/
private def wordsOf (text : String) (dictionary : String := usualDictionary) : List String :=
  ((text.splitOn "\n").foldl (init := (([] : List String), ([] : Highlight.State))) fun (words, state) line =>
    let here := (Word.ofLine line state dictionary).toList.map fun word =>
      if word.dictionary == usualDictionary then word.text else s!"{word.dictionary}:{word.text}"
    (words ++ here, Highlight.after .tex line state)).1

/-- Sources, and the words with a spelling that they have. -/
private def wordings : List (String × String × List String) := [
  ("signs", "Some words, don't: (well-known) “quotes” and l’été -- 'so' it---goes.",
    ["Some", "words", "don't", "well-known", "quotes", "and", "l'été", "so", "it", "goes"]),
  ("accents", r#"Schr\"odinger's na{\"\i}ve \'Etale Gr\"o\ss e, \v{S}koda and s{\oe}ur"#,
    ["Schrödinger's", "naïve", "Étale", "Größe", "Škoda", "and", "sœur"]),
  ("a word in pieces", r"\emph{un}likely dis\-cussion auto\textbf{mati}cally, Text\footnote{Below}ual",
    ["unlikely", "discussion", "automatically", "Text", "Below", "ual"]),
  ("what is only for TeX", r"\label{sec:intro} See \ref{fig:a}, \cite[compare][Section 3]{knuth} or \includegraphics[width=3cm]{plot}.",
    ["See", "compare", "Section", "or"]),
  ("settings", r"\textcolor{red}{Seen} \hspace{unseen} \vskip -2mm plus 1fil Seen \parindent=0pt \color{unseen}seen \setlength{\foo}{unseen}",
    ["Seen", "Seen", "seen"]),
  ("formulas", r"the $n$-th term, $k$-ary, $T_\text{eff}$, $\gamma<1$ and $x>0$, $x \text{ for all large } n$, \[\mbox{if so then}\]",
    ["the", "term", "and", "for", "all", "large", "if", "so", "then"]),
  ("what goes on after a formula", r"$n$th-order $k$'th $j$-\textit{th} $2$\textsuperscript{nd} \(m\)-th n-th 4-th-order (i,j)th (un)likely sub-$k$ $n$ th $x$~th $n$-dimensional",
    ["order", "order", "likely", "th", "th", "dimensional"]),
  ("hyphens at the end", "Vor- und (Forschungs-) sub-$k$ so-- it- ", ["Vor-", "und", "Forschungs-", "so", "it-"]),
  ("code and addresses", r"Run \texttt{foo} or \verb|bar| from main.tex at www.example.org, ask someone@example.org about foo_bar and tab:foo. e.g. this",
    ["Run", "or", "from", "at", "ask", "about", "and", "this"]),
  ("names", r"PyTorch GPUs B2B 3rd GPU-based Smith-Jones DNA iPhone \LaTeX{} I a", ["based", "Smith-Jones"]),
  ("environments without text", "Before\n\\begin{verbatim}\n unseen\n\\end{verbatim}\n\\begin{tikzpicture}[unseen]\n\\node {unseen};\n\\end{tikzpicture}\n\
    \\begin{comment}\nunseen\n\\end{comment}\nAfter % unseen", ["Before", "After"]),
  ("a preamble", "\\documentclass[unseen]{article}\nunseen\n\\newcommand{\\ours}{unseen}\n\\title{Seen}\n\\author{Unseen}\n\\newtheorem{thm}{Theorem}\n\
    \\begin{document}\nSeen\n\\end{document}\nunseen", ["Seen", "Theorem", "Seen"]),
  ("a table", "\\begin{tabular}{lcr}\nName & Value \\\\ \\hline\n\\multicolumn{2}{c}{Both} \\\\[2pt]\n\\end{tabular}", ["Name", "Value", "Both"]),
  ("slides", "\\begin{frame}<1->{Title}{Subtitle}\n\\only<2-3>{Words}\n\\item<+-| alert@4> here, a \\foo<b>", ["Title", "Subtitle", "Words", "here"]),
  ("languages", "One \\selectlanguage{ngerman} zwei \\foreignlanguage{french}{trois} vier\n\nfünf \\begin{otherlanguage}{english} six \\end{otherlanguage} sieben \
    \\selectlanguage{english} eight \\textitalian{nove} ten",
    ["One", "de_DE:zwei", "fr_FR:trois", "de_DE:vier", "de_DE:fünf", "six", "de_DE:sieben", "eight", "it_IT:nove", "ten"]),
  ("a language in an argument", r"\footnote{Eins \selectlanguage{german}zwei} three", ["Eins", "de_DE:zwei", "three"]),
  ("a language that nobody knows", r"\foreignlanguage{klingon}{Qapla} Done", ["klingon:Qapla", "Done"]),
  ("writing without blanks between words", "ภาษาไทยไม่เว้นวรรค and ខ្មែរ", ["and"])]

/-- Sources, and how many words readers find in them. -/
private def lengths : List (String × String × WordCount) := [
  ("sentences", "One word, two--three; well-known 1{,}856 and/or $x$ don't.\n5 % none", { text := 9 }),
  ("everything", "\\title{A Title}\n\\begin{document}\n\\begin{abstract}\nThree more words.\n\\end{abstract}\n\\section[Short]{A longer one}\n\
    Text\\footnote{Below it}, with \\texttt{code} and \\gls{abc}.\n\\begin{figure}\n\\caption[Short]{A plot of $f(x)$}\n\\end{figure}\n\
    \\begin{tabular}{ll}\na & b \\\\\n\\end{tabular}\n\\begin{thebibliography}{9}\n\\bibitem{x} None\n\\end{thebibliography}\n\\end{document}\nNone",
    { text := 5, abstract := 3, headings := 5, captions := 3, footnotes := 2, tables := 2 }),
  ("nothing", "$\\text{no words here}$ \\begin{lstlisting}[style=none]\nnone\n\\end{lstlisting}\n\\newtheorem{thm}{Theorem} \\Description{A plot}\n\
    \\includegraphics{none} \\label{none} \\vskip 2mm", {}),
  ("signs of their own", "漢字かな 한국어 слово", { text := 6 })]

private def countOf (text : String) : WordCount :=
  ((text.splitOn "\n").foldl (init := (({} : WordCount), ([] : Highlight.State))) fun (count, state) line =>
    (count + WordCount.ofLine line state, Highlight.after .tex line state)).1

def proseTests : Check Unit := do
  for (name, source, expected) in wordings do
    expect s!"words of {name}" (wordsOf source) expected
  expect "quotes in German" (wordsOf "\"`Größe\"' sch\"on Stra\"se Zucker\"-guß" "de_DE")
    ["de_DE:Größe", "de_DE:schön", "de_DE:Straße", "de_DE:Zuckerguß"]
  let line := "A \\emph{well-known} Gr\\\"o\\ss e"
  expect "where words are" ((Word.ofLine line []).toList.map fun word => (word.text, Text.between line word.start word.stop))
    [("well-known", "well-known"), ("Größe", "Gr\\\"o\\ss e")]
  expect "parts of a word" ((Word.ofLine line []).toList.map fun word => word.parts.map fun part => Text.between line part.start part.stop)
    [["well", "known"], []]
  for (name, source, expected) in lengths do
    expect s!"length of {name}" (countOf source) expected
  let line := "\\emph{One} two $x$ three-four five"
  expect "words that start in a part of a line"
    ([(0, 10), (6, 7), (7, 9), (0, 20), (11, 14), (12, 14), (20, 35), (25, 35)].map fun (first, last) => (WordCount.ofLine line [] first last).total)
    [1, 1, 0, 3, 1, 0, 1, 1]
  -- Wherever a selection ends, no word is lost or counted twice.
  for source in lengths.map (·.2.1) ++ wordings.map (·.2.1) do
    let mut state : Highlight.State := []
    for line in source.splitOn "\n" do
      for index in [0:line.utf8ByteSize + 1] do
        if Text.byteAt line index &&& 0xC0 != 0x80 then
          expect s!"both parts of {line} at {index}" (WordCount.ofLine line state 0 index + WordCount.ofLine line state index)
            (WordCount.ofLine line state)
      state := Highlight.after .tex line state

end WebTests
