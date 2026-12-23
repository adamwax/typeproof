import Biber.Run
import Tex.Project

/-! The `leanbiber` command, which makes the reference list for a document that uses biblatex. -/

open Tex

def usage : String :=
  "Usage: leanbiber --input DIR --output DIR --texmf DIR... JOB\n\
   Make the reference list of JOB, a root file in the input folder without its extension. What biblatex has written is\n\
   read from the output folder, and the results are written there.\n\
   \n\
   With --search FOLDER, databases can be in that folder of the project, too, and with FOLDER// in all folders in it.\n\
   With --sortlocale NAME, everything is in the order of that locale, whatever the document says.\n\
   With --ask, the name of each missing file goes to the standard error, as `missing: NAME`. A line on the standard\n\
   input has to answer it, with `installed` if the file is in a TeX tree now."

structure Options where
  input : String := ""
  output : String := ""
  trees : List String := []
  search : List String := []
  sortLocale? : Option String := none
  asks : Bool := false
  job : String := ""

def parseOptions (options : Options) : List String → Option Options
  | "--input" :: folder :: rest => parseOptions { options with input := folder } rest
  | "--output" :: folder :: rest => parseOptions { options with output := folder } rest
  | "--texmf" :: folder :: rest => parseOptions { options with trees := options.trees ++ [folder] } rest
  | "--search" :: folder :: rest => parseOptions { options with search := options.search ++ [folder] } rest
  | "--sortlocale" :: locale :: rest => parseOptions { options with sortLocale? := some locale } rest
  | "--ask" :: rest => parseOptions { options with asks := true } rest
  | [job] => do
    guard (!job.startsWith "-" && !options.input.isEmpty && !options.output.isEmpty)
    return { options with job }
  | _ => none

def main (arguments : List String) : IO UInt32 := do
  let some options := parseOptions {} arguments
    | IO.eprintln usage; return 2
  let { input, output, search, sortLocale?, job, .. } := options
  let load := Trees.loadParts options.trees ["bibtex/bib/", "biber/bibtex/bib/"]
  let project : Project := { input, output, search, trees := ← load, root := job }
  let name := (System.FilePath.mk job).fileName.getD job
  let control? ← match Project.inside? output s!"{name}.bcf" with
    | some path => Project.readFile? path
    | none => pure none
  let stdout ← IO.getStdout
  let display (line : String) : BaseIO Unit :=
    discard (do stdout.putStrLn line; stdout.flush : IO Unit).toBaseIO
  let files ← if options.asks then project.accessAsking load else project.access
  let folder := (job.dropEnd name.length).copy
  let { log, referenceList, hasFailed } ← Biber.run { job := name, folder, files, display, sortLocale? } control?
  files.write s!"{name}.bbl" referenceList
  files.write s!"{name}.blg" log.toUTF8
  return if hasFailed then 2 else 0
