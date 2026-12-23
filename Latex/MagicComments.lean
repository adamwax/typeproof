/-! Comments at the top of a file that tell editors something about it, such as `% !TeX program = xelatex`. -/

namespace Latex

/-- How many lines at the top of a file can have something to say to editors. -/
def linesForEditors : Nat := 20

/-- What the first of these comments says that has one of `keys`, which are in lower case. Editors differ in the keys that they know,
and the one for Visual Studio Code also has comments of its own, such as `% !LW recipe = latexmk`. -/
def magicComment? (text : String) (keys : List String) : Option String :=
  ((text.split '\n').take linesForEditors).toList.findSome? fun line => do
    let line := line.trimAscii.copy
    guard (line.startsWith "%")
    let words := ((line.dropWhile (· == '%')).copy.replace "=" " ").splitToList (·.isWhitespace) |>.filter (!·.isEmpty)
    let words := if let "!" :: mark :: rest := words then s!"!{mark}" :: rest else words
    let mark :: key :: value := words | none
    guard (["!tex", "!lw"].contains mark.toLower && keys.contains key.toLower && !value.isEmpty)
    return " ".intercalate value

end Latex
