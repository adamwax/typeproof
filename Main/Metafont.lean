import Mf.Run
import Tex.Clock
import Tex.Project

/-! The `leanmf` command, which runs Metafont. -/

open Tex

def usage : String :=
  "Usage: leanmf [--ini] --input DIR --output DIR --texmf DIR... LINE\n\
   Run Metafont with LINE as its first line of input. Files are looked for in the output folder and in the input folder,\n\
   and then in the trees. The results are written to the output folder. With --ini, start without a base."

structure Options where
  isInimf : Bool := false
  input : String := ""
  output : String := ""
  trees : List String := []
  line : String := ""

def parseOptions (options : Options) : List String → Option Options
  | "--ini" :: rest => parseOptions { options with isInimf := true } rest
  | "--input" :: folder :: rest => parseOptions { options with input := folder } rest
  | "--output" :: folder :: rest => parseOptions { options with output := folder } rest
  | "--texmf" :: folder :: rest => parseOptions { options with trees := options.trees ++ [folder] } rest
  | words => do
    guard (!options.input.isEmpty && !options.output.isEmpty)
    return { options with line := " ".intercalate words }

def main (arguments : List String) : IO UInt32 := do
  let some { isInimf, input, output, trees, line } := parseOptions {} arguments
    | IO.eprintln usage; return 2
  let trees ← Trees.loadParts trees ["metafont/", "fonts/source/"]
  let project : Project := { input, output, trees, root := "" }
  let (moment, _) ← startTime
  let now := localTime moment 0
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let job : Mf.Job := {
    config := {
      isInimf
      time := Int32.ofInt (60 * now.hour.val + now.minute.val)
      day := Int32.ofInt now.day.val
      month := Int32.ofInt now.month.val
      year := Int32.ofInt now.year }
    files := ← project.access
    terminal := {
      write := fun bytes => discard (do stdout.write bytes; stdout.flush : IO Unit).toBaseIO
      readLine := do
        match ← stdin.getLine.toBaseIO with
        | .ok line => return if line.isEmpty then none else some (line.dropEndWhile (· == '\n')).toString.toUTF8
        | .error _ => return none }
    firstLine? := if line.isEmpty then none else some line.toUTF8 }
  return if ← job.run then 0 else 1
