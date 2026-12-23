import Tex.Engine.Run

/-!
# The program `pdflatex`

With the library `external` of TikZ, each picture of a document becomes a PDF of its own. For that, the document runs LaTeX on
itself, and that run typesets only this picture. Here it is no other program, but this engine as a function, with the same
format and the same files. It cannot start a run of its own.
-/

namespace Tex.Engine

/-- Whether a file is part of a package that runs LaTeX. -/
def runsLatex (name : String) : Bool :=
  ["tikzexternalshared.code.tex", "tcbexternal.code.tex", "standalone.sty"].contains ((name.splitOn "/").getLastD name)

/-- Joins the options that count here with their values, which can be the next argument. -/
private def joinOptions : List String → List String
  | option :: value :: rest =>
    let option := if option.startsWith "--" then (option.drop 1).copy else option
    if ["-jobname", "-interaction", "-output-format"].contains option then s!"{option}={value}" :: joinOptions rest
    else option :: joinOptions (value :: rest)
  | rest => rest

private def modes : List (String × Int32) :=
  [("batchmode", batchMode), ("nonstopmode", nonstopMode), ("scrollmode", scrollMode), ("errorstopmode", errorStopMode)]

/-- Lets a quick pass do without a picture, because it would take too long to make that. Without a PDF, TikZ typesets the picture in the
document. Before it would complain, it reads the file with the depth of the picture. All others get the PDF that is there. -/
private def doWithout (knowledge : Knowledge) (files : FileAccess) (name : String) (isFromTikz : Bool) : IO Unit := do
  knowledge.notePlace s!"{name}.pdf" (.missing false)
  if isFromTikz then
    files.remove s!"{name}.pdf"
    let complaint := "\\tikzexternal@externalizefig@systemcall@handleexception@msg"
    files.write s!"{name}.dpth" s!"\\pgfexternal@restore\{\\let{complaint}\\@gobble}".toUTF8

/-- What TeX Live calls its programs for LaTeX. Each runs a job like this one, with what the arguments say in place of the first
line and the name. The other options make no difference here. -/
def Job.latexPrograms (job : Job) (configNow : IO Config) (knowledge : Knowledge) : List (String × Program) :=
  let run (needsFormat : Bool) : Program := fun files arguments => do
    let (options, words) := (joinOptions arguments).span (·.startsWith "-")
    let value? (name : String) : Option String := options.findSome? fun option => (option.dropPrefix? s!"-{name}=").map (·.copy)
    if needsFormat && value? "output-format" != some "pdf" then
      return some "leantex Warning: latex can only make a PDF here, with the option -output-format=pdf."
    let firstLine := " ".intercalate words
    let jobName? := value? "jobname"
    if ← knowledge.isQuick.get then
      jobName?.forM (doWithout knowledge files · (firstLine.contains "\\tikzexternalrealjob"))
      return none
    -- If this run fails, the PDF of an earlier one must not pass for its own.
    if let some name := jobName? then files.remove s!"{name}.pdf"
    let isClean ← knowledge.apart { job with
      files
      config := { ← configNow with jobName?, haltsOnError := options.contains "-halt-on-error" }
      terminal := { write := fun _ => return, readLine := return none }
      firstLine? := some firstLine.toUTF8
      interaction? := (value? "interaction").bind (modes.lookup ·)
      atEnd := proc do return
      writesSynctex := false
      marksSources := false }.run
    return if isClean then none else some s!"LaTeX found errors{jobName?.elim "" (s!". They are in {·}.log")}."
  ("latex", run true) :: ["pdflatex", "xelatex", "lualatex"].map (·, run false)

end Tex.Engine
