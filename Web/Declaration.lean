import Latex.Engine
import Web.Change

/-! What someone has a file say to editors, in a comment at its top such as `% !TeX program = xelatex`. -/

namespace Web

open Latex (Engine)

inductive Declaration where
  /-- The dictionary for the words in the document. -/
  | language (dictionary : String)
  /-- What compiles the document. Without an engine, that follows from what the document loads. -/
  | engine (engine : Option Engine)
deriving Repr, Inhabited

namespace Declaration

/-- Whether a line says something about the same. -/
private def isAbout (declaration : Declaration) (line : String) : Bool :=
  match declaration with
  | .language _ => (Latex.spellcheck? line).isSome
  | .engine _ => (Engine.asked? line).isSome

private def line? : Declaration → Option String
  | .language dictionary => some s!"% !TeX spellcheck = {dictionary}"
  | .engine chosen => chosen.map fun engine => s!"% !TeX program = {engine.name}"

/-- What to change at the top of a source, so that it says this in place of what it has said about it so far. -/
def changes (declaration : Declaration) (buffer : Buffer) : Array Change :=
  let old := (List.range (min buffer.lineCount Latex.linesForEditors)).filter fun index => declaration.isAbout (buffer.line index)
  let dropped : List Change := old.map fun index =>
    { start := buffer.lineStart index, text := ""
      stop := if index + 1 < buffer.lineCount then buffer.lineStart (index + 1) else buffer.lineEnd index }
  match declaration.line?, dropped with
  | none, dropped => dropped.toArray
  | some text, first :: others => ({ first with text := text ++ "\n" } :: others).toArray
  | some text, [] =>
    -- TeX looks for the name of a format in the first line only.
    let position := if (buffer.line 0).startsWith "%&" && 1 < buffer.lineCount then buffer.lineStart 1 else 0
    #[{ start := position, stop := position, text := text ++ "\n" }]

/-- What comes of it, once the file with this name says so. -/
def notice (declaration : Declaration) (name : String) : String :=
  match declaration with
  | .language dictionary => s!"The spelling is that of {Latex.nameOf dictionary} now. A comment at the top of {name} says so."
  | .engine (some chosen) => s!"{chosen.title} compiles this project now. A comment at the top of {name} says so."
  | .engine none => "The compiler follows from what the document loads now."

end Declaration

end Web
