import Index.Run
import Tex.Project

/-! The `leanindex` command, which makes the index for a project that LaTeX has been run on. -/

open Tex

def usage : String :=
  "Usage: leanindex --input DIR --output DIR --texmf DIR... ARGUMENTS\n\
   Do what `makeindex ARGUMENTS` does. Files are looked for in the output folder, where LaTeX has written the raw index,\n\
   and then in the input folder and the trees. The results are written to the output folder.\n\
   With --ask, the name of each missing file goes to the standard error, as `missing: NAME`. A line on the standard\n\
   input has to answer it, with `installed` if the file is in a TeX tree now."

structure Options where
  input : String := ""
  output : String := ""
  trees : List String := []
  asks : Bool := false
  arguments : List String := []

def parseOptions (options : Options) : List String → Option Options
  | "--input" :: folder :: rest => parseOptions { options with input := folder } rest
  | "--output" :: folder :: rest => parseOptions { options with output := folder } rest
  | "--texmf" :: folder :: rest => parseOptions { options with trees := options.trees ++ [folder] } rest
  | "--ask" :: rest => parseOptions { options with asks := true } rest
  | arguments => do
    guard (!options.input.isEmpty && !options.output.isEmpty)
    return { options with arguments }

def main (arguments : List String) : IO UInt32 := do
  let some { input, output, trees, asks, arguments } := parseOptions {} arguments
    | IO.eprintln usage; return 2
  let load := Trees.loadParts trees ["makeindex/"]
  let project : Project := { input, output, trees := ← load, root := "" }
  let files ← if asks then project.accessAsking load else project.access
  let outcome ← Index.run files arguments (stdin := (← IO.getStdin).readBinToEnd)
  (← IO.getStdout).write outcome.output
  (← IO.getStderr).write outcome.terminal
  return if outcome.problem?.isSome then 1 else 0
