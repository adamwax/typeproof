import Setup.Latex
import Tex.Live

/-!
`lake exe latex-format` builds LaTeX into the format `.lake/build/latex.fmt`, where the server looks for it, and beside it into
`xelatex.fmt` for documents that need XeLaTeX. The server does that by itself when it starts, so this is for tests that do without one. The
options `--texmf FOLDER` name TeX trees to take LaTeX from, in place of the TeX Live that is installed here.
-/

open System (FilePath)

/-- The folders that the options name as TeX trees, or `none` if an option is wrong. -/
def namedTrees : List String → Option (List String)
  | "--texmf" :: folder :: rest => (folder :: ·) <$> namedTrees rest
  | [] => some []
  | _ => none

def build : FilePath := ".lake" / "build"

def main (arguments : List String) : IO UInt32 := do
  let some named := namedTrees arguments
    | IO.eprintln "Usage: latex-format [--texmf FOLDER]..."; return 2
  let trees ← if named.isEmpty then Tex.findTexLive else pure (named.map FilePath.mk).toArray
  if trees.isEmpty then
    IO.eprintln "There is no TeX Live here. `lake exe fetch-latex` downloads what LaTeX needs of it."
    return 1
  let leantex := build / "bin" / "leantex"
  let formats := [(Latex.Engine.pdflatex, build / "latex.fmt"), (.xelatex, build / "xelatex.fmt")]
  let tasks ← formats.mapM fun (engine, format) => IO.asTask (prio := .dedicated) do
    unless ← Setup.isBuilt leantex trees format do Setup.buildFormat leantex trees engine format
  let mut code := 0
  for ((engine, format), task) in formats.zip tasks do
    match task.get with
    | .ok () => IO.println s!"{engine.title} is in {format}."
    | .error error =>
      IO.eprintln s!"{engine.title} cannot be built. {error}"
      /- Without XeLaTeX, most documents still work. -/
      if engine == .pdflatex then code := 1
  return code
