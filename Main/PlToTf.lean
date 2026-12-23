import Font.Tfm.PlToTf

def usage : String :=
  "Usage: pltotf [-verbose] PLFILE[.pl] [TFMFILE[.tfm]]\n\
   Convert a property list to a TeX font metric file, by default PLFILE.tfm in the current directory."

def main (args : List String) : IO UInt32 := do
  let (options, files) := args.partition (·.startsWith "-")
  let (pl, tfm) ← match files with
    | [pl] => pure (pl, (System.FilePath.fileStem pl).getD pl)
    | [pl, tfm] => pure (pl, tfm)
    | _ => IO.eprintln usage; return 2
  unless options.all (· == "-verbose") do
    IO.eprintln usage
    return 2
  let pl ← IO.FS.readBinFile (System.FilePath.withExtension pl "pl")
  let result := Font.plToTf pl (isVerbose := options.contains "-verbose")
  IO.eprint result.transcript
  IO.FS.writeBinFile (System.FilePath.withExtension tfm "tfm") result.tfm
  return if result.hasErrors then 1 else 0
