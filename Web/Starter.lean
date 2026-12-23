/-! The short article that a project can start with. -/

namespace Web.Starter

/-- Writes words so that LaTeX sets them as they are. -/
def plain (words : String) : String :=
  words.foldl (init := "") fun out c =>
    match c with
    | '\\' => out ++ "\\textbackslash{}"
    | '~' => out ++ "\\textasciitilde{}"
    | '^' => out ++ "\\textasciicircum{}"
    | '&' | '%' | '$' | '#' | '_' | '{' | '}' => (out.push '\\').push c
    | _ => out.push c

/-- Whether LaTeX has a character in the fonts that it starts with. For any other one, it reports an error. -/
private def isUsual (c : Char) : Bool :=
  let code := c.toNat
  code < 0x80 || "‘’“”–—".contains c || 0xc0 ≤ code && code < 0x17f && !"ÐÞðþĄąĐđĘęĦħĮįĸĿŀŉŊŋŦŧŲų".contains c

/-- Whether a character is Chinese, Japanese or Korean, or a sign that stands only among those. -/
private def isEastAsian (c : Char) : Bool :=
  let code := c.toNat
  0x3000 ≤ code && code < 0xa000 || 0xac00 ≤ code && code < 0xd7a4 || 0xff00 ≤ code && code < 0xfff0

/-- The title of the first document in a project with this name. For names in Greek or Chinese, LaTeX needs more than the usual
packages. A document that is `eastAsian` has what the second ones need. -/
def titleFor (project : String) (eastAsian : Bool := false) : String :=
  if project.all fun c => isUsual c || eastAsian && isEastAsian c then plain project else "Title"

def document (project author : String) : String :=
  "\\documentclass{article}\n\n" ++
  s!"\\title\{{titleFor project}}\n\\author\{{plain author}}\n\n" ++
  "\\begin{document}\n\\maketitle\n\n" ++
  "\\section{Introduction}\n\n" ++
  "Write here, and compile to see the page beside this text.\n" ++
  "A formula such as $e^{i\\pi} + 1 = 0$ goes between dollar\n" ++
  "signs, and one on a line of its own like this:\n" ++
  "\\[\n  \\int_0^\\infty e^{-x^2} \\, dx = \\frac{\\sqrt{\\pi}}{2}.\n\\]\n\n" ++
  "\\end{document}\n"

end Web.Starter
