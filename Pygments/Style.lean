import Pygments.Latex

/-! # Styles: how each type of token looks -/

namespace Pygments

/-- A color for LaTeX: how much red, green and blue there is, from 0 to 1. -/
private def colorText (digits : String) : String :=
  let value (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let rec parts : List Char → List String
    | high :: low :: rest =>
      let hundredths := (200 * (16 * value high + value low) + 255) / 510
      s!"{hundredths / 100}.{hundredths / 10 % 10}{hundredths % 10}" :: parts rest
    | _ => []
  ",".intercalate (parts digits.toList)

/-- What LaTeX has to do for a type of tokens, from its line in the table of styles. Commands start with a prefix. -/
private def lookText (commandPrefix : String) (words : List String) : String :=
  let command (name body : String) := s!"\\let\\{commandPrefix}@{name}=\\{body}"
  let commands := [("bold", command "bf" "textbf"), ("italic", command "it" "textit"), ("underline", command "ul" "underline"),
    ("roman", command "ff" "textrm"), ("sans", command "ff" "textsf"), ("mono", command "ff" "textsf")]
  let fonts := String.join <| commands.filterMap fun (word, command) => if words.contains word then some command else none
  let find (label : String) := words.findSome? fun word => (word.dropPrefix? label).map (colorText ·.copy)
  let color := (words.find? fun word => (commands.lookup word).isNone && !word.contains ':').elim "" fun color =>
    s!"\\def\\{commandPrefix}@tc##1\{\\textcolor[rgb]\{{colorText color}}\{##1}}"
  let background := match find "border:", find "bg:" with
    | some border, background? =>
      s!"\\def\\{commandPrefix}@bc##1\{\{\\setlength\{\\fboxsep}\{\\string -\\fboxrule}\\fcolorbox[rgb]\{{border}}\{{background?.getD "1,1,1"}}\{\\strut ##1}}}"
    | none, some background =>
      s!"\\def\\{commandPrefix}@bc##1\{\{\\setlength\{\\fboxsep}\{0pt}\\colorbox[rgb]\{{background}}\{\\strut ##1}}}"
    | none, none => ""
  fonts ++ color ++ background

/-- The lines of the table for a style, if there is one with this name. -/
private def styleLines? (name : String) : Option (List String) :=
  let lines := (include_str "Tables/styles.txt").splitOn "\n"
  match lines.dropWhile (· != s!"style {name}") with
  | [] => none
  | _ :: lines => some (lines.takeWhile fun line => !line.isEmpty && !line.startsWith "style ")

/-- The names of all styles. -/
def styleNames : List String :=
  ((include_str "Tables/styles.txt").splitOn "\n").filterMap fun line => (line.dropPrefix? "style ").map (·.copy)

/-- The commands in LaTeX for a style: one that sets a piece of code with the looks of some types, one for each of these, and
those for characters. -/
def styleCommands? (name commandPrefix : String) : Option String := do
  let lines ← styleLines? name
  let general := r#"\makeatletter
\def\PY@reset{\let\PY@it=\relax \let\PY@bf=\relax%
    \let\PY@ul=\relax \let\PY@tc=\relax%
    \let\PY@bc=\relax \let\PY@ff=\relax}
\def\PY@tok#1{\csname PY@tok@#1\endcsname}
\def\PY@toks#1+{\ifx\relax#1\empty\else%
    \PY@tok{#1}\expandafter\PY@toks\fi}
\def\PY@do#1{\PY@bc{\PY@tc{\PY@ul{%
    \PY@it{\PY@bf{\PY@ff{#1}}}}}}}
\def\PY#1#2{\PY@reset\PY@toks#1+\relax+\PY@do{#2}}
"#
  let looks := lines.map fun line =>
    match line.splitOn " " with
    | short :: words => s!"\\@namedef\{{commandPrefix}@tok@{short}}\{{lookText commandPrefix words}}"
    | [] => ""
  let characters := specialCharacters.map fun (c, name) => s!"\\def\\{commandPrefix}Z{name}\{\\char`\\{c}}"
  -- These are for files that older versions of Pygments have written.
  let earlier := [("at", "@"), ("lb", "["), ("rb", "]")].map fun (name, text) => s!"\\def\\{commandPrefix}Z{name}\{{text}}"
  return "\n".intercalate <| [general.replace "PY" commandPrefix] ++ looks ++ [""] ++ characters
    ++ ["% for compatibility with earlier versions"] ++ earlier ++ ["\\makeatother\n"]

end Pygments
