import Net.Labels
import Packages.Templates
import Pdf.Reader
import Tests.TexLive
import Tex.Live
import Web.Projects
import Web.Report

/-!
Compiles a project from each template here and in TeX Live:

    lake exe test-templates [ID...]

Both must have as many pages and the same warnings, and no errors. This needs the complete TeX Live, and the formats that
`lake exe latex-format` makes. If TeX Live has no documentation, that of the packages is downloaded to `.lake/build/documentation`, where
it stays. TeX Live needs Ghostscript for pictures in EPS. Without that, templates with such pictures are left out, but not on GitHub.
-/

open Net Tests
open System (FilePath)

def build : FilePath := ".lake" / "build"

/-- What came of a document. -/
structure Outcome where
  pages : Nat
  log : String

def pagesOf (pdf : FilePath) : IO Nat := do
  let .ok reader := Pdf.Reader.ofBytes (← IO.FS.readBinFile pdf) | return 0
  return reader.pages.size

/-- Compiles a project as the server does. -/
def compile (compiler : Compiler) (files : List (String × ByteArray)) (main : String) (folder : FilePath) : IO Outcome := do
  let sources ← files.toArray.mapM fun (path, content) => do
    if let some text := String.fromUTF8? content then return { path, content := .text text }
    let file := folder / "uploads" / toString (hash path)
    IO.FS.createDirAll (folder / "uploads")
    IO.FS.writeBinFile file content
    return { path, content := .file file }
  let keep (made : FilePath) (_ : Option ByteArray) : IO FilePath := do
    IO.FS.rename made (folder / "main.pdf")
    return folder / "main.pdf"
  let { pdf, log, .. } ← compiler.compile (folder / "compile") sources main keep
  return { pages := ← pdf.elim (pure 0) pagesOf, log }

/-- Compiles a project with TeX Live's own programs. -/
def compileInTexLive (engine : Latex.Engine) (files : List (String × ByteArray)) (main : String) (folder : FilePath) : IO Outcome := do
  for (path, content) in files do
    if let some parent := (folder / path).parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile (folder / path) content
  let option := match engine with
    | .pdflatex => "-pdf"
    | .latex => "-pdfps"
    | .xelatex | .lualatex => s!"-{engine.name}"
  discard <| IO.Process.output { cmd := "latexmk", args := #[option, "-interaction=batchmode", main], cwd := folder }
  let read (extension : String) : FilePath := folder / ((FilePath.mk main).withExtension extension)
  return { pages := ← pagesOf (read "pdf"), log := String.fromUTF8Lossy (← IO.FS.readBinFile (read "log")) }

/-- The warnings of LaTeX and the lines that do not fit, which its log lists. One package misses the list of all files that LaTeX has
read. Our engine leaves none. -/
def warningsIn (log : String) : List String :=
  -- The server adds where the lines of a bibliography come from, and problems with those get other words then.
  let log := (log.splitOn Web.TexLog.originsStart).headD ""
  let messages := (Web.TexLog.problems (Web.BibLog.divide log).1).toList.map (·.message)
  (messages.filter (!·.startsWith "currfile-abspath: The required recorder file")).mergeSort

def errorsIn (log : String) : List String :=
  ((({} : Web.Report).next true log false).problems.toList.filter (·.severity == .error)).map (·.message)

/-- What is wrong with a template, or how many pages it has. There is no answer if it has pictures in EPS and those are left out. -/
def tryOut (compiler : Compiler) (templates : Packages.Templates) (leavesOutEps : Bool) (id : String) : IO (Except String (Option Nat)) :=
  IO.FS.withTempDir fun folder => do
    let folder ← IO.FS.realPath folder
    let .ok (files, main) ← (templates.files id "A paper" "ada").run | return .error "it has no files"
    if leavesOutEps && files.any (·.1.endsWith ".eps") then return .ok none
    let { engine, .. } := Latex.Engine.choose (fun path => (files.lookup path).bind String.fromUTF8?) main
    let ours ← compile compiler files main (folder / "ours")
    let theirs ← compileInTexLive engine files main (folder / "theirs")
    let errors := errorsIn ours.log
    unless errors.isEmpty do return .error s!"{errors}"
    if ours.pages != theirs.pages then return .error s!"{ours.pages} pages, and in TeX Live {theirs.pages}"
    let (own, other) := (warningsIn ours.log, warningsIn theirs.log)
    -- Which fonts TeX Live's XeLaTeX finds by their names depends on the computer, and so do its warnings.
    if engine == .pdflatex && own != other then
      let except (some others : List String) : List String := some.filter (!others.contains ·)
      return .error s!"only here: {except own other}, only in TeX Live: {except other own}"
    return .ok (some ours.pages)

def main (arguments : List String) : IO UInt32 := do
  let trees ← Tex.findTexLive
  let own := build / "documentation"
  let programs := (← IO.appPath).parent.getD "."
  let compiler : Compiler := {
    sandbox := ← Sandbox.Tool.find?
    leantex := programs / "leantex", leanbib := programs / "leanbib", leanbiber := programs / "leanbiber"
    leanindex := programs / "leanindex", texmf := trees, format := build / "latex.fmt", xelatexFormat := build / "xelatex.fmt" }
  let templates : Packages.Templates := {
    trees := trees.push own, installer := some (← Packages.Installer.openAt own Packages.ctan (← trees.findSomeM? Tex.releaseOf)) }
  let offered ← templates.offered
  let ids := offered.map (·.id)
  let ids := if arguments.isEmpty then ids else ids.filter arguments.contains
  let hasGhostscript := (← (run "gs" #["--version"]).toBaseIO) matches .ok _
  let leavesOutEps := !hasGhostscript && (← IO.getEnv "CI").isNone
  let tasks ← ids.mapM fun id => return (id, ← IO.asTask (tryOut compiler templates leavesOutEps id))
  runTests do
    for (name, words) in [("Chinese", ["中文", "论文"]), ("Japanese", ["日本語", "論文"]), ("Korean", ["한국어", "논문"])] do
      for word in name :: words do
        let found := (({ templates := offered } : Web.Projects).choices word).map (·.name)
        check s!"what {word} finds" (found == #[s!"Article in {name}"]) s!"{found}"
    let mut leftOut := #[]
    for (id, task) in tasks do
      match ← IO.ofExcept task.get with
      | .ok none => leftOut := leftOut.push id
      | .ok (some pages) => check id (0 < pages) "it has no pages"; IO.println s!"{id}: {pages} pages"
      | .error reason => check id false reason
    unless leftOut.isEmpty do
      IO.println s!"Left out, because Ghostscript (gs) is not here, which TeX Live needs for pictures in EPS: {", ".intercalate leftOut.toList}"
