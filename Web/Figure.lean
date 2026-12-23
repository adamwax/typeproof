import Collab.FileTree
import Latex.Argument
import Web.Completion

/-! Shows pictures that someone puts into a source. -/

namespace Web

open Collab (DocId FileTree Submission)
open Latex.Argument (braces? skipBrackets)
open Text (byteAt scan between)

namespace Figure

/-- Whether it takes the package `svg` to show a file with this name. -/
def isDrawing (name : String) : Bool := name.endsWith ".svg"

/-- Whether LaTeX can show a file with this name. -/
def canShow (name : String) : Bool := isDrawing name || Slot.images.any fun extension => name.toLower.endsWith s!".{extension}"

/-- The command that shows a picture, and the package that has it. -/
def commandFor (path : String) : String × String :=
  if isDrawing path then ("\\includesvg", "svg") else ("\\includegraphics", "graphicx")

/-- The packages that pictures need, if a document lacks their commands. -/
def packagesFor (paths : List String) (lacks : String → Bool) : List String :=
  ((paths.map commandFor).filter (lacks ·.1)).map (·.2) |>.eraseDups

/-- The path of a picture as its command wants it. -/
private def written (path : String) : String := (path.dropSuffix ".svg").copy

private def show_ (path width : String) : String := s!"{(commandFor path).1}[width={width}]\{{written path}}"

/-- Splits the name of a file before its extension. -/
private def split (name : String) : String × String :=
  match (name.splitOn ".").reverse with
  | extension :: before@(_ :: _) => (".".intercalate before.reverse, s!".{extension}")
  | _ => (name, "")

/-- The first of `stem`, `stem-2`, `stem-3` and so on that is free, with `ending` behind it. -/
private partial def firstFree (isTaken : String → Bool) (stem ending : String) (number : Nat := 1) : String :=
  let name := (if number = 1 then stem else s!"{stem}-{number}") ++ ending
  if isTaken name then firstFree isTaken stem ending (number + 1) else name

/-- A name for another picture, without characters that mean something else to TeX. -/
def nameFor (name : String) (isTaken : String → Bool) : String :=
  let (stem, ending) := split (name.map fun c => if "\\{}%#$^&~\"".contains c then '-' else c)
  firstFree isTaken stem ending

private def labelFor (path : String) (isTaken : String → Bool) : String :=
  let (stem, _) := split ((path.splitOn "/").getLastD "")
  firstFree isTaken s!"fig:{stem.map fun c => if c == ' ' || c == ',' then '-' else c}" ""

/-- What people call the folder for their pictures. -/
private def folderNames : List String := ["figures", "figs", "fig", "images", "img", "pictures", "graphics"]

/-- Where another picture belongs: with most of the others, or in a folder that is there for the first one. -/
def folder (tree : FileTree) : Option DocId :=
  let nodes := tree.nodes.toList
  let homes : List (Option DocId) := nodes.filterMap fun (_, node) => if node.kind == .file && canShow node.name then some node.parent else none
  if homes.isEmpty then
    nodes.findSome? fun (doc, node) =>
      if node.kind == .folder && node.parent.isNone && folderNames.contains node.name.toLower then some doc else none
  else homes.foldl (fun best home => if homes.count best < homes.count home then home else best) (homes.headD none)

/-- Environments that a picture can stand in as it is. -/
private def isAround (environment : String) : Bool :=
  let name := (environment.dropSuffix "*").copy
  name.endsWith "figure" || ["center", "minipage", "tabular", "frame", "column", "block"].contains name

/-- The source of a figure in pieces. The caption and the label can be typed between them. -/
private def around (indent path label : String) : List String :=
  let inner := indent ++ "".pushn ' ' Editor.indentUnit
  [s!"{indent}\\begin\{figure}[htbp]\n{inner}\\centering\n{inner}{show_ path "0.8\\linewidth"}\n{inner}\\caption\{",
    s!"}\n{inner}\\label\{{label}", s!"}\n{indent}\\end\{figure}"]

/-- Puts one source below another. Both are in pieces. -/
private def below : List String → List String → List String
  | [last], first :: rest => s!"{last}\n{first}" :: rest
  | piece :: rest, other => piece :: below rest other
  | [], other => other

/-- Where the last command ends with which a document loads packages, or else its class, as a byte offset, and all these packages. -/
private partial def packages? (source : String) (index : Nat := 0) (names : List String := []) (last : Option Nat := none) :
    Option (Nat × List String) :=
  let start := scan source (fun byte => byte == 0x5C || byte == 0x25) index
  if source.utf8ByteSize ≤ start then none
  else if byteAt source start == 0x25 then packages? source (scan source (· == 0x0A) start) names last
  else
    let stop := scan source (!Highlight.isLetter ·) (start + 1)
    match between source (start + 1) stop, braces? source (skipBrackets source stop) with
    | "documentclass", some { stop, next, .. } => packages? source next names (some stop)
    | "usepackage", some argument =>
      let more := ((argument.of source).splitOn ",").map (·.trimAscii.toString)
      packages? source argument.next (names ++ more) (some argument.stop)
    | "begin", some environment =>
      if environment.of source == "document" then last.map (·, names) else packages? source stop names last
    | _, _ => packages? source (max stop (start + 2)) names last

end Figure

namespace Editor

open Figure

/-- Loads packages below the others. A file that is only a part of a document cannot do that. -/
def loadPackages (editor : Editor) (packages : List String) : Editor × Submission :=
  let { buffer, .. } := editor.sheet
  let source := buffer.toString
  match packages? source with
  | some (index, names) =>
    let place := buffer.lineEnd (buffer.lineAt (between source 0 index).length)
    let text := String.join <| (packages.filter (!names.contains ·)).map (s!"\n\\usepackage\{{·}}")
    if text.isEmpty then (editor, default)
    else editor.edit #[{ start := place, stop := place, text }] .whole
      fun op => editor.selections.map fun { anchor, head, .. } => { anchor := shift op anchor .after, head := shift op head .after }
  | none => (editor, default)

/--
Shows pictures below the line at `position`, each in a figure of its own, and goes to the caption of the first. Inside of a figure
there is no other one, and the braces of a command that shows pictures only need the path.
-/
def showPictures (editor : Editor) (position : Nat) (paths : List String) (isTaken : String → Bool) : Editor × Submission :=
  let { buffer, .. } := editor.sheet
  let slot? := (Slot.at? editor.sheet position).filter fun slot =>
    paths.any fun path => some slot.subject == Slot.subject? ((commandFor path).1.drop 1).copy 0
  match slot?, paths with
  | some slot, [path] => (editor.select (.single (.caret position))).complete slot (.named (written path))
  | _, _ =>
    let line := buffer.lineAt position
    let text := buffer.line line
    let (indent, rest) := splitIndent text
    let isBlank := rest.isEmpty
    let (start, stop) := (if isBlank then buffer.lineStart line else buffer.lineEnd line, buffer.lineEnd line)
    let isInside := (Environments.innermost? buffer start).any isAround
    let indent := if isInside && (openedAtEnd text).isSome then indent.pushn ' ' indentUnit else indent
    let (pieces, _) := paths.foldl (init := (([] : List String), ([] : List String))) fun (pieces, labels) path =>
      if isInside then (below pieces [indent ++ show_ path "\\linewidth"], labels)
      else
        let label := labelFor path fun label => isTaken label || labels.contains label
        (below pieces (around indent path label), label :: labels)
    -- An empty line between two paragraphs has to go on doing its work.
    let isText (line : Nat) : Bool := line < buffer.lineCount && !(splitIndent (buffer.line line)).2.isEmpty
    let before := if !isBlank || !isInside && line > 0 && isText (line - 1) then "\n" else ""
    let after := if isBlank && !isInside && isText (line + 1) then "\n" else ""
    let (text, places) := pieces.foldl (init := (before, ([] : List Nat))) fun (text, places) piece =>
      let text := text ++ piece
      (text, text.length :: places)
    editor.putIn start stop (text ++ after) (places.drop 1).reverse (places.take 1)

end Editor

end Web
