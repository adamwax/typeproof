import Font.Tfm.TfToPl

def usage : String :=
  "Usage: tftopl [-verbose] TFMFILE[.tfm] [PLFILE[.pl]]\n\
   Convert a TeX font metric file to a property list, by default on standard output."

def main (args : List String) : IO UInt32 := do
  let (options, files) := args.partition (·.startsWith "-")
  let (tfm, pl?) ← match files with
    | [tfm] => pure (tfm, none)
    | [tfm, pl] => pure (tfm, some pl)
    | _ => IO.eprintln usage; return 2
  unless options.all (· == "-verbose") do
    IO.eprintln usage
    return 2
  let tfm ← IO.FS.readBinFile (System.FilePath.withExtension tfm "tfm")
  let result := Font.tfToPl tfm (isVerbose := options.contains "-verbose")
  IO.eprint result.transcript
  match pl? with
  | some pl => IO.FS.writeFile (System.FilePath.withExtension pl "pl") result.pl
  | none => IO.print result.pl
  return if result.isComplete then 0 else 1
