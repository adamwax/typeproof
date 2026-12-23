import Bib.Run
import Tex.Project

/-! The `leanbib` command, which makes the reference list for a project that LaTeX has been run on. -/

open Tex

def usage : String :=
  "Usage: leanbib --input DIR --output DIR --texmf DIR... JOB\n\
   Make the reference list of JOB, a root file in the input folder without its extension. What LaTeX has written is\n\
   read from the output folder, and the results are written there.\n\
   \n\
   With --search FOLDER, databases and styles can be in that folder of the project, too, and with FOLDER// in all\n\
   folders in it. With --min-crossrefs NUMBER, an entry is included if that many of the others refer to it, and not 2.\n\
   With --aux NAME, the list is the one that NAME.aux asks for in the output folder, such as that of a chapter.\n\
   With --ask, the name of each missing file goes to the standard error, as `missing: NAME`. A line on the standard\n\
   input has to answer it, with `installed` if the file is in a TeX tree now."

structure Options where
  input : String := ""
  output : String := ""
  trees : List String := []
  search : List String := []
  minCrossrefs : Nat := 2
  auxiliary? : Option String := none
  asks : Bool := false
  job : String := ""

def parseOptions (options : Options) : List String → Option Options
  | "--input" :: folder :: rest => parseOptions { options with input := folder } rest
  | "--output" :: folder :: rest => parseOptions { options with output := folder } rest
  | "--texmf" :: folder :: rest => parseOptions { options with trees := options.trees ++ [folder] } rest
  | "--search" :: folder :: rest => parseOptions { options with search := options.search ++ [folder] } rest
  | "--min-crossrefs" :: number :: rest => do parseOptions { options with minCrossrefs := ← number.toNat? } rest
  | "--aux" :: name :: rest => parseOptions { options with auxiliary? := name } rest
  | "--ask" :: rest => parseOptions { options with asks := true } rest
  | [job] => do
    guard (!job.startsWith "-" && !options.input.isEmpty && !options.output.isEmpty)
    return { options with job }
  | _ => none

def main (arguments : List String) : IO UInt32 := do
  let some options := parseOptions {} arguments
    | IO.eprintln usage; return 2
  let { input, output, search, minCrossrefs, job, .. } := options
  let load := Trees.loadParts options.trees ["bibtex/bst/", "bibtex/csf/", "bibtex/bib/"]
  let project : Project := { input, output, search, trees := ← load, root := job }
  let name := options.auxiliary?.getD ((System.FilePath.mk job).fileName.getD job)
  let readWritten (name : String) : IO (Option ByteArray) := do
    let some path := Project.inside? output name | return none
    Project.readFile? path
  let some auxiliary ← readWritten s!"{name}.aux"
    | IO.println s!"I couldn't open file name `{name}.aux'"; return 1
  let stdout ← IO.getStdout
  let files ← if options.asks then project.accessAsking load else project.access
  let display (text : ByteArray) : BaseIO Unit :=
    discard (do stdout.write text; stdout.flush : IO Unit).toBaseIO
  let { log, referenceList, history } ← Bib.run { files, readWritten, display, minCrossrefs } name.toUTF8 auxiliary
  files.write s!"{name}.bbl" referenceList
  files.write s!"{name}.blg" log
  return match history with
    | .spotless | .warning => 0
    | .error => 2
    | .fatal => 3
