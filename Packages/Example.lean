import Latex.Engine
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The examples that come with packages

The documentation of a package often has a document that shows how to write one. In the same folder are others, what they look like
as a PDF, and manuals. A project gets only the files that its own document names, or a file that it names.
-/

namespace Packages.Example

/-- A text without its comments. -/
private def uncommented (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map fun line => .ofList (go line.toList))
where
  go : List Char → List Char
    | '\\' :: c :: rest => '\\' :: c :: go rest
    | '%' :: _ => []
    | c :: rest => c :: go rest
    | [] => []

/-- The parts of a text between commas and equals signs, such as the files in `\bibliography{books,papers}`. -/
private def parts (text : String) : List String :=
  (text.splitToList fun c => c == ',' || c == '=').map (·.trimAscii.copy)

/-- The names that some commands have as their arguments, after the options. -/
private def arguments (commands : List String) (text : String) : List String :=
  commands.flatMap fun command => ((text.splitOn command).drop 1).flatMap fun rest =>
    let rest := rest.trimAsciiStart
    let rest := if rest.startsWith "[" then ((rest.dropWhile (· != ']')).drop 1).trimAsciiStart else rest
    if rest.startsWith "{" then parts ((rest.drop 1).takeWhile (· != '}')).copy else []

/-- The classes and packages that a document loads. -/
def loaded (text : String) : List String :=
  arguments ["\\documentclass", "\\usepackage", "\\RequirePackage"] (uncommented text)

/-- Everything in a text that can be the name of a file: what is in braces or in brackets. -/
private def names (text : String) : List String :=
  let inside (opening closing : String) : List String := ((text.splitOn opening).drop 1).filterMap fun rest =>
    match rest.splitOn closing with
    | first :: _ :: _ => some first
    | _ => none
  let options := (inside "[" "]").filter (!·.any fun c => c == '{' || c == '}')
  let names := ((inside "{" "}" ++ options).flatMap parts).map fun name => (name.dropPrefix "./").copy
  (Std.HashSet.ofList names).toList.filter (!·.isEmpty)

private def pictures : List String := [".pdf", ".png", ".jpg", ".jpeg", ".eps"]

/-- The files that a name can stand for. It need not say how they end, and a picture can be in a folder that is set elsewhere. The
manual of a package has the name of that package, but is no picture. -/
private def filesCalled (files packages : List String) (name : String) : List String :=
  if files.contains name then [name]
  else
    let here (endings : List String) : List String := (endings.map (name ++ ·)).filter files.contains
    let elsewhere := ("" :: pictures).flatMap fun ending => files.filter fun file =>
      file.endsWith s!"/{name}{ending}" && pictures.any (file.endsWith ·)
    here [".tex", ".bib", ".bst", ".cls", ".sty"] ++
      ((if packages.contains name then [] else here pictures) ++ elsewhere).take 1

/-- The files that the document `main` is made of, among those in its folder, each with its path and what is in it. -/
def needs (files : List (String × ByteArray)) (main : String) : List (String × ByteArray) := Id.run do
  let texts := files.filterMap fun (path, content) =>
    if [".tex", ".cls", ".sty"].any (path.endsWith ·) then some (path, uncommented (String.fromUTF8Lossy content)) else none
  let documents := (texts.filter (·.2.contains "\\documentclass")).map (·.1)
  let others := documents.erase main ++ documents.map fun path => s!"{path.dropSuffix ".tex"}.pdf"
  let all := files.map (·.1)
  let usable := all.filter (!others.contains ·)
  let mut found := #[main]
  let mut next := 0
  while next < found.size do
    if let some text := texts.lookup found[next]! then
      let packages := loaded text
      -- A chapter can show a document in a listing.
      let read := arguments ["\\input", "\\include"] text
      for file in (names text).flatMap fun name => filesCalled (if read.contains name then all else usable) packages name do
        unless found.contains file do found := found.push file
    next := next + 1
  return files.filter (found.contains ·.1)

/-! ## What is broken in some of them -/

/-- A document without the command in front of it that turns on tags in the PDF, or `none` if it has no such command. Only
LuaLaTeX can make those. With other engines, the first page is empty, and all of it takes many times as long. -/
private def untagged? (text : String) : Option String := do
  let command := "\n\\DocumentMetadata{"
  let before :: after := s!"\n{text}".splitOn command | none
  let after := command.intercalate after
  let rest := String.ofList (skip 1 after.toList)
  let options := (uncommented (after.dropEnd rest.length).copy).toList.filter (!·.isWhitespace)
  guard ((String.ofList options).contains "tagging=on")
  return (before.drop 1).copy ++ (rest.dropWhile (· != '\n')).copy
where
  /-- What comes after the brace that closes the ones that are open. -/
  skip : (depth : Nat) → List Char → List Char
    | 0, rest => rest
    | _, [] => []
    | depth + 1, '}' :: rest => skip depth rest
    | depth, '{' :: rest => skip (depth + 1) rest
    | depth, _ :: rest => skip depth rest

/-- A document without the comment at its top that asks for LuaLaTeX, or `none` if it has none. What takes the place of LuaLaTeX
here can lack something that the document needs, although pdfLaTeX has it. -/
private def unasked? (text : String) : Option String := do
  let asksForLua (text : String) : Bool := Latex.Engine.asked? text == some .lualatex
  guard (asksForLua text)
  return "\n".intercalate ((text.splitOn "\n").filter (!asksForLua ·))

/-- A document that asks for XeLaTeX if it has a theme for slides whose fonts pdfLaTeX does not take. -/
private def withItsFonts? (text : String) : Option String := do
  guard (text.contains "\\usetheme{metropolis}" && (Latex.Engine.asked? text).isNone)
  return s!"% !TeX program = xelatex\n{text}"

/-- A document that names its bibliography right. The example for the class `jmlr` has another name for it than the file. -/
private def withItsBibliography? (text : String) : Option String := do
  let wrong := "\\bibliography{jmlr-sample}"
  guard (text.contains wrong)
  return text.replace wrong "\\bibliography{pmlr-sample}"

/-- Mends a document that would start with something broken or missing here. Returns it with what is different now, in a few words. -/
def mended (text : String) : String × List String :=
  [("without the lines for tagged PDF, which need LuaLaTeX", untagged?), ("without the line that asks for LuaLaTeX", unasked?),
    ("with a line that asks for XeLaTeX, which its fonts need", withItsFonts?),
    ("with the right name of its bibliography", withItsBibliography?)].foldl (init := (text, []))
    fun (text, differences) (difference, mend?) => (mend? text).elim (text, differences) (·, differences ++ [difference])

end Packages.Example
