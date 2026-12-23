import Pdf.Embed
import Svg.Signs
import Svg.Scope

/-!
# Texts for LaTeX

The file beside a PDF that puts its pages over each other, with the texts of the drawing between them. LaTeX sets these texts in the
font of the document, so they can have formulas and references in them. Documents and the package `svg` know such a file from
Inkscape: it goes by `\svgwidth` and `\svgscale`, and is one `picture` whose unit is its width.
-/

namespace Svg.Latex

open Pdf (Color Rectangle)

private def decimal (value : Float) (places : Nat) : String :=
  String.fromUTF8! (Pdf.Serialize.decimal (.ofFloat value places) .empty)

/-- What LaTeX needs for characters that it would take for something else, or that its first fonts don't have. -/
private def commands : List (Char × String) := [
  ('_', "\\_"), ('#', "\\#"), ('{', "\\{"), ('}', "\\}"), ('^', "\\^{}"), ('~', "\\textasciitilde{}"), ('<', "\\textless{}"),
  ('>', "\\textgreater{}"), ('|', "\\textbar{}"), ('\\', "\\textbackslash{}")]

/-- Writes a character that means nothing special to LaTeX. The minus sign is in the numbers along the axes of matplotlib. -/
private def plain (char : Char) : String :=
  if char == '−' then "\\ensuremath{-}" else if isUnseen char then "" else
    signs[char]?.elim char.toString fun sign => s!"\\drawnsign\{{char}}\{{sign}}"

/-- Writes a character so that LaTeX shows it as it is. -/
private def escaped (char : Char) : String :=
  match char with
  | '%' | '&' | '$' => s!"\\{char}"
  | _ => (commands.lookup char).getD (plain char)

/-- Writes a text that is for LaTeX already, after some that has been written, and says whether a formula goes on after it, and how
many braces are open. Most characters can mean something there. `_`, `^` and `#` only do in formulas and in what is in braces, such
as the name of a label. A formula between two dollar signs each, as in draw.io, would have a line of its own. In a box that can't
be, so it only gets the size. A backslash can be just that, as in `C:\Users`. So outside of formulas, the document has to know a
command, unless it has an argument. There is nothing for a text in which a brace has no partner. -/
private partial def kept (written : String) (isFormula : Bool) (depth : Nat) : List Char → Option (String × Bool × Nat)
  | '$' :: '$' :: rest | '\\' :: '[' :: rest =>
    kept (written ++ if isFormula then "$" else "$\\displaystyle ") (!isFormula) depth rest
  | '\\' :: ']' :: rest => kept (written.push '$') false depth rest
  | ['\\'] => some (written ++ escaped '\\', isFormula, depth)
  | '\\' :: next :: rest =>
    let (word, after) := (next :: rest).span Char.isAlpha
    if isFormula || word.isEmpty || after.head?.any ("{[*".contains ·) then
      kept ((written.push '\\').push next) (if next == '(' then true else isFormula && next != ')') depth rest
    else
      let (blanks, rest) := after.span (· == ' ')
      kept (written ++ s!"\\drawnword\{{String.ofList word}}\{{String.ofList blanks}}") isFormula depth rest
  | '$' :: rest => kept (written.push '$') (!isFormula) depth rest
  | '{' :: rest => kept (written.push '{') isFormula (depth + 1) rest
  | '}' :: rest => if depth == 0 then none else kept (written.push '}') isFormula (depth - 1) rest
  | char :: rest =>
    let meansNothing := char == '%' || char == '&' && !isFormula || "_^#".contains char && !isFormula && depth == 0
    kept (written ++ if meansNothing then escaped char else plain char) isFormula depth rest
  | [] => some (written, isFormula, depth)

/-! ## Labels -/

/-- What to write for the pictures of characters that a document may have no font for. -/
private abbrev Looks := List (String × String)

/-- Writes such characters. The document only shows the picture if it needs to. -/
private def rare (looks : Looks) (chars : List Char) : String :=
  let text := String.join (chars.map plain)
  let questions := String.join ((chars.eraseDups.filter isRare).map question)
  (looks.lookup (String.ofList chars)).elim text (s!"\{\\drawnpart\{{questions}}\{{text}}{·}}")

/-- Writes a part of a line as the drawing has it. -/
private def plainly (looks : Looks) (span : Span) : String :=
  String.join <| (partedByRare span.text.toList).map fun (chars, isRare) =>
    if isRare then rare looks chars else String.join (chars.map escaped)

/-- Writes a part of a line with LaTeX in it, and says whether a formula goes on after it. -/
private def latexIn? (looks : Looks) (span : Span) (isFormula : Bool) : Option (String × Bool) := do
  let (written, isFormula, depth) ← (partedByRare span.text.toList).foldlM (init := ("", isFormula, 0))
    fun (written, isFormula, depth) (chars, isRare) =>
      if isRare then some (written ++ rare looks chars, isFormula, depth) else kept written isFormula depth chars
  guard (depth == 0)
  return (written, isFormula)

private def colored (color : Color) : String :=
  s!"\\color[rgb]\{{decimal color.red 4},{decimal color.green 4},{decimal color.blue 4}}"

/-- Gives a part of a line its style. -/
private def styled (label : Label) (span : Span) (text : String) : String :=
  let within (isMeant : Bool) (command text : String) : String := if isMeant then s!"\\{command}\{{text}}" else text
  /- The command for colours takes away blanks after it. -/
  let blanks := (text.takeWhile (· == ' ')).copy
  let text := (text.dropWhile (· == ' ')).copy
  let text := within span.isItalic "textit" (within span.isSlanted "textsl" text)
  let text := within span.isBold "textbf" text
  let text := within (span.shift == .above) "textsuperscript" (within (span.shift == .below) "textsubscript" text)
  blanks ++ if span.color? == label.color? then text else span.color?.elim text fun color => s!"\{{colored color}{text}}"

/-- Writes the lines of a label with LaTeX in it. One in which a formula begins goes on until that ends. -/
private def latexLines? (looks : Looks) (label : Label) : Option (Array String) := do
  let (lines, isOpen) ← label.lines.foldlM (init := (#[], false)) fun (lines, isFormula) line => do
    let (text, goesOn) ← line.foldlM (init := ("", isFormula)) fun (text, isFormula) span => do
      let (next, isFormula) ← latexIn? looks span isFormula
      return (text ++ styled label span next, isFormula)
    return (if isFormula then lines.modify (lines.size - 1) (s!"{·} {text}") else lines.push text, goesOn)
  guard !isOpen
  return lines

/-- Writes the lines of a label. If a formula in it never ends, a dollar sign was about money. -/
private def linesOf (looks : Looks) (label : Label) : Array String :=
  (if label.isLatex then latexLines? looks label else none).getD <| label.lines.map fun line =>
    String.join (line.toList.map fun span => styled label span (plainly looks span))

/-- Puts a text at its point of the `picture`, so that a line or the middle between two of them is there. -/
private def ofLabel (area : Rectangle) (looks : Looks) (label : Label) : String :=
  let (column, side) := match label.anchor with | .start => ("l", "lb") | .middle => ("c", "b") | .end_ => ("r", "rb")
  let text := match (linesOf looks label).toList with
    | [line] => line
    | lines =>
      let table := s!"\\begin\{tabular}[t]\{@\{}{column}@\{}}{"\\\\{}".intercalate lines}\\end\{tabular}"
      let lift := label.hold * (lines.length - 1).toFloat
      if lift == 0 then table else s!"\\raisebox\{{decimal lift 3}\\baselineskip}\{{table}}"
  let box := s!"\\makebox(0,0)[{side}]\{\\smash\{{text}}}"
  let box := if label.angle.abs < 0.01 then box else s!"\\rotatebox\{{decimal label.angle 3}}\{{box}}"
  let look := label.color?.elim "" colored ++ if label.opacity < 1 then s!"\\transparent\{{decimal label.opacity 3}}" else ""
  let place (length : Float) : String := decimal (length / area.width) 6
  s!"    \\put({place (label.x - area.left)},{place (label.y - area.low)})\{{look}{box}}%"

/-! ## The file -/

/-- What stands in for a command of a package that the document may lack. -/
private def fallback (command arguments package : String) (isMissed : Bool) : String :=
  let warning := s!"\\GenericWarning\{}\{LaTeX Warning: Texts in a drawing need the package `{package}'}"
  let once := if isMissed then s!"{warning}\\renewcommand\\{command}{arguments}\{}" else ""
  s!"  \\providecommand\\{command}{arguments}\{{once}}%"

/-- A command that shows a character. If the font of the document lacks it, it takes what stands for it in a formula. -/
private def signCommand : String :=
  r"  \def\drawnsign#1#2{\ifmmode#2\else\ifdefined\UnicodeEncodingName\iffontchar\font`#1 #1\else$#2$\fi
    \else\ifcsname u8:\detokenize{#1}\endcsname#1\else$#2$\fi\fi\fi}%"

/-- A command for another one that the document may not have, and for the blanks after that. LaTeX takes these away, but not from
what only looks like a command. -/
private def wordCommand : String :=
  r"  \def\drawnword#1#2{\ifcsname#1\endcsname\csname#1\expandafter\endcsname\else\textbackslash#1#2\fi}%"

/-- A command that asks for characters and shows them. If the document has no font for all of them, it takes a picture, given how
far that reaches down, how wide it is, and its page. In the package `svg`, `\includegraphics` has no other options here. -/
private def partCommand (pdf : String) : String :=
  asking ++ r"
  \def\drawnpart#1#2#3#4#5{\let\drawnlacks\undefined#1\ifdefined\drawnlacks
    \raisebox{-#3em}{\includegraphics[width=#4em,page=#5]{" ++ pdf ++ r"}}\else#2\fi}%"

/-- The file for a drawing whose pictures are the first pages of `pdf`, in order. After them come the pictures of some letters. -/
def file (layers : Array Layer) (area : Rectangle) (parts : Array Lettering) (pdf : String) : String :=
  let pictures := (layers.filter (· matches .picture _)).size
  let looks (label : Label) : Looks := label.parts.filterMap fun (text, number) => do
    let { area, .. } ← parts[number]?
    let sizes (length : Float) : String := decimal (length / 10) 3
    return (text, s!"\{{sizes (-area.low)}}\{{sizes area.width}}\{{max pictures 1 + number + 1}}")
  let (steps, _) := layers.foldl (init := (#[], 1)) fun (steps, page) layer => match layer with
    | .picture _ => (steps.push s!"    \\put(0,0)\{\\includegraphics[width=\\unitlength,page={page}]\{{pdf}}}%", page + 1)
    | .text label => (steps.push (ofLabel area (looks label) label), page)
  let labels := layers.filterMap fun | .text label => some label | .picture _ => none
  let isColored (color? : Option Color) : Bool := color?.any fun color => color.red + color.green + color.blue > 0
  let needsColor := labels.any fun label => isColored label.color? || label.lines.any (·.any (isColored ·.color?))
  let own := #[("sign", signCommand), ("word", wordCommand), ("part", partCommand pdf)].filterMap fun (name, command) =>
    if steps.any fun step => (step.splitOn s!"\\drawn{name}\{").length > 1 then some command else none
  let lines := #[
    s!"% The texts of a drawing, for LaTeX to set them over the pages of {pdf}.",
    r"% \def\svgwidth{5cm} before \input makes the drawing as wide as that, and \def\svgscale{0.5} half as large.",
    r"\begingroup",
    fallback "color" "[2][]" "xcolor" needsColor,
    fallback "transparent" "[1]" "transparent" true] ++ own ++ #[
    s!"  \\setlength\\unitlength\{{decimal area.width 4}bp}%",
    r"  \ifdefined\svgscale\setlength\unitlength{\svgscale\unitlength}\fi",
    r"  \ifdefined\svgwidth\setlength\unitlength{\svgwidth}\fi",
    r"  \global\let\svgscale\undefined",
    r"  \global\let\svgwidth\undefined",
    r"  \def\arraystretch{1}%",
    s!"  \\begin\{picture}(1,{decimal (area.height / area.width) 6})%"] ++ steps ++ #[
    r"  \end{picture}%",
    r"\endgroup"]
  "\n".intercalate lines.toList ++ "\n"

end Svg.Latex
