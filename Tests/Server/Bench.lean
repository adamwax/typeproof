import Net.Labels
import Pdf.Sources
import Tests.Server.Check

namespace Tests.Server

open Net
open System (FilePath)

/-- Folders and files for the compile service, and the programs it runs in these tests. -/
structure Bench where
  folder : FilePath
  compiler : Compiler
  /-- The engine as this repository builds it. -/
  leantex : FilePath
  /-- More files of the project. -/
  others : Array Compiler.Source := #[]
  /-- How passes are made, in front of what is checked. -/
  way : String := ""

def Bench.withLimits (bench : Bench) (limits : Sandbox.Limits) : Bench :=
  { bench with compiler := { bench.compiler with limits } }

/-- With the engine as this repository builds it, for documents that have nothing but rules on their pages. They need no fonts. The
engine is XeTeX if that is the name of the `format`. The asterisk stands for the extended mode, which all formats of LaTeX have. -/
def Bench.withLeantex (bench : Bench) (format : String := "rules") : IO Bench := do
  let folder := bench.folder.toString
  IO.FS.writeFile (bench.folder / s!"{format}.tex") "\\catcode`\\{=1 \\catcode`\\}=2 \\output={\\shipout\\box255 } \\dump"
  let args := #["--initex", "--input", folder, "--output", folder, s!"*{format}.tex"]
  discard <| IO.Process.run { cmd := bench.leantex.toString, args }
  return { bench with compiler := { bench.compiler with leantex := bench.leantex, format := bench.folder / s!"{format}.fmt" } }

/-- Keeps a PDF, and beside it where everything in it was read. -/
def Bench.keep (bench : Bench) (made : FilePath) (sources : Option ByteArray) : IO FilePath := do
  let pdf := bench.folder / "result.pdf"
  IO.FS.rename made pdf
  IO.FS.writeBinFile (pdf.withExtension "sources") (sources.getD .empty)
  return pdf

/-- The files that the last PDF was made from, if that is known. -/
def Bench.sources (bench : Bench) : IO (Option (Array String)) := do
  let sources := Pdf.Sources.decode? (← IO.FS.readBinFile (bench.folder / "result.sources"))
  return sources.map (·.files.map (·.name))

/-- Compiles a project whose root file is `lines`, always in the same folder. It may be stopped after some milliseconds. -/
def Bench.compile (bench : Bench) (lines : List String) (stop : Option Nat := none) (startsOver : Bool := false)
    (need : BaseIO Compiler.Need := return .everything) (see : Engine.Page → BaseIO Unit := fun _ => return) :
    IO (Compiler.Result × Nat) := do
  let started ← IO.monoMsNow
  let sources : Array Compiler.Source := #[
    { path := "thesis/main.tex", content := .text ("\n".intercalate lines) },
    { path := "figures/drawn/plot.png", content := .file (bench.folder / "upload") }]
  let need : BaseIO Compiler.Need := do
    let isStopped := stop.any (started + · < (← IO.monoMsNow))
    if isStopped then return .nothing else need
  let result ← bench.compiler.compile (bench.folder / "compile") (sources ++ bench.others)
    "thesis/main.tex" bench.keep (see := see) (need := need) (startsOver := startsOver)
  return (result, (← IO.monoMsNow) - started)

/-- Forgets what earlier compiles have left behind. -/
def Bench.startOver (bench : Bench) : IO Unit := discard <| bench.compile [] (startsOver := true)

def Bench.passes (bench : Bench) : IO String := do
  let count := bench.folder / "compile" / "output" / "main.aux"
  if ← count.pathExists then IO.FS.readFile count else return "none"

/-- Checks something that has to hold for both ways to make a pass. -/
def Bench.checkEq {α : Type} [BEq α] [Repr α] (bench : Bench) (name : String) (actual expected : α) : Checks Unit :=
  Server.checkEq (bench.way ++ name) actual expected

def Bench.check (bench : Bench) (name : String) (passed : Bool) : Checks Unit := Server.check (bench.way ++ name) passed

/-- A style for `leanbib` that says of each article what its title is, and never ends with an entry `@endless`. -/
private def style : String := "
ENTRY { title journal } {} {}
INTEGERS { more }
FUNCTION { article } {
  cite$ \" in \" * title * write$ newline$
  journal empty$ { \"empty journal in \" cite$ * warning$ } 'skip$ if$
}
FUNCTION { endless } { #1 'more := { more } 'skip$ while$ }
READ
ITERATE { call.type$ }
"

/-- Makes the folders and files for some checks. -/
def Bench.using (checks : Bench → Checks Unit) : Checks Unit := do
  let programs := (← IO.appPath).parent.getD "."
  let folder ← IO.FS.realPath (← IO.FS.createTempDir)
  try
    IO.FS.writeFile (folder / "secret") "secret"
    IO.FS.writeFile (folder / "upload") "upload"
    for format in ["latex.fmt", "xelatex.fmt"] do IO.FS.writeFile (folder / format) "format"
    IO.FS.createDir (folder / "outside")
    IO.FS.writeFile (folder / "outside" / "private") "private"
    IO.FS.createDir (folder / "texmf")
    IO.FS.writeFile (folder / "texmf" / "article.cls") "class"
    IO.FS.createDirAll (folder / "texmf" / "bibtex" / "bst")
    IO.FS.writeFile (folder / "texmf" / "bibtex" / "bst" / "short.bst") style
    IO.FS.createDir (folder / "more")
    IO.FS.writeFile (folder / "more" / "font.pfb") "font"
    checks {
      folder
      leantex := programs / "leantex"
      compiler := {
        sandbox := ← Sandbox.Tool.find?
        leantex := programs / "test-leantex"
        leanbib := programs / "leanbib"
        leanbiber := programs / "leanbiber"
        leanindex := programs / "leanindex"
        texmf := #[folder / "texmf", folder / "more"]
        format := folder / "latex.fmt"
        xelatexFormat := folder / "xelatex.fmt" } }
  finally IO.FS.removeDirAll folder

end Tests.Server
