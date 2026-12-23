import Latex.Common

/-!
# Characters for LaTeX

What LaTeX has for a character, which can be nothing at all.
-/

namespace Svg.Latex

/-- What pdfLaTeX only has in formulas, and how it is written there: Greek letters, small digits and many signs. -/
def signs : Std.HashMap Char String :=
  let named := Latex.common.toList.filterMap fun { name, arguments, prints } => do
    let [char] := prints.toList | none
    /- It has dashes and quotation marks, too. -/
    guard (arguments.isEmpty && char.toNat ≥ 0x370 && !(0x2000 ≤ char.toNat && char.toNat < 0x2030))
    return (char, name)
  let small (chars usual sign : String) : List (Char × String) := chars.toList.zip (usual.toList.map (s!"{sign}{·}"))
  .ofList (named.reverse ++ small "₀₁₂₃₄₅₆₇₈₉₊₋" "0123456789+-" "_" ++ small "⁰⁴⁵⁶⁷⁸⁹⁺⁻ⁿ" "0456789+-n" "^" ++ [('√', "\\surd")])

/-- The commands among them that only packages have. -/
private def packaged : List String := [
  "\\blacksquare", "\\checkmark", "\\geqslant", "\\gtrsim", "\\iiint", "\\iint", "\\implies", "\\leqslant", "\\lesssim",
  "\\nexists", "\\nmid", "\\square", "\\subsetneq", "\\varnothing"]

/-- Whether a character can't be seen. Such ones come along with texts from web pages, and choose between two looks of an emoji. -/
def isUnseen (char : Char) : Bool := "\u200b\u200d\u2060\ufe0e\ufe0f\ufeff".contains char

/-- Whether a document can be without a font for a character. Those for most languages of Europe are always there. -/
def isRare (char : Char) : Bool :=
  char.toNat ≥ 0x180 && !"–—‘’‚“”„†‡•…‰‹›€™−".contains char && !isUnseen char && !signs[char]?.any (!packaged.contains ·)

/-- Whether there are packages that choose a font for a character, of which nothing else in a document knows. -/
private def isAsian (char : Char) : Bool :=
  let code := char.toNat
  0x2E80 ≤ code && code < 0xE000 || 0xF900 ≤ code && code < 0xFB00 || 0xFE30 ≤ code && code < 0xFFF0 || 0x20000 ≤ code

/-- Asks whether the document can set a character, with the commands in `asking`. -/
def question (char : Char) : String :=
  let ask := s!"\\drawnask{if isAsian char then "asian" else ""}\{{char}}"
  signs[char]?.elim ask fun sign => s!"\\ifdefined{sign}\\else{ask}\\fi"

/-- What `question` needs. TeX's own fonts have no name for a character unless some package has given it one. -/
def asking : String :=
  r"  \def\drawnask#1{\ifdefined\UnicodeEncodingName\ifnum\catcode`#1=13 \else\iffontchar\font`#1 \else\def\drawnlacks{#1}\fi\fi
    \else\ifcsname u8:\detokenize{#1}\endcsname\else\def\drawnlacks{#1}\fi\fi}%
  \def\drawnaskasian#1{\ifcsname ver@xeCJK.sty\endcsname\else\ifcsname ver@luatexja.sty\endcsname\else
    \ifcsname ver@CJK.sty\endcsname\else\drawnask{#1}\fi\fi\fi}%"

/-- Parts a text where rare characters begin or end, and says of each part whether it has them. Those in several words stay
together, since they may be written from right to left. -/
partial def partedByRare : List Char → List (List Char × Bool)
  | [] => []
  | chars =>
    let (common, rest) := chars.span (!isRare ·)
    let isAmong (char : Char) : Bool := isRare char || isUnseen char || char == ' '
    let rare := ((rest.takeWhile isAmong).reverse.dropWhile (!isRare ·)).reverse
    [(common, false), (rare, true)].filter (!·.1.isEmpty) ++ partedByRare (rest.drop rare.length)

end Svg.Latex
