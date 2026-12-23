import Font.DviType

open Font.DviType

def usage : String :=
  "Usage: dvitype [OPTION]... DVIFILE[.dvi]\n\
   Check a DVI file and show what is in it.\n\
   \n\
   -output-level=NUMBER   how much to show, from 0 to 4; default 4\n\
   -page-start=PAGE-SPEC  start at the first page that matches, such as 2 or 5.*.-2; default *\n\
   -max-pages=NUMBER      show at most this many pages; default 1000000\n\
   -dpi=REAL              pixels per inch of the assumed output device; default 300\n\
   -magnification=NUMBER  replace the magnification of the file\n\
   \n\
   Font metrics come from the directories in TFMFONTS, separated by colons. A directory that ends\n\
   in // is searched along with everything below it. The default is the current directory."

/-- The value of a number such as `300` or `72.27`. -/
def parseReal? (text : String) : Option Float := do
  let (whole, fraction) ← match text.splitOn "." with
    | [whole] => some (whole, "")
    | [whole, fraction] => some (whole, fraction)
    | _ => none
  let digits ← (whole ++ fraction).toNat?
  return Float.ofScientific digits true fraction.length

def parsePageSpec? (text : String) : Option (Array (Option Int)) := do
  let counts ← (text.splitOn ".").mapM fun count =>
    if count == "*" then some none else some <$> count.toInt?
  guard (counts.length ≤ 10)
  return counts.toArray

def parseOption? (options : Options) (arg : String) : Option Options := do
  let [name, value] := arg.splitOn "=" | none
  match name with
  | "-output-level" => return { options with level := ← Level.ofNat? (← value.toNat?) }
  | "-page-start" => return { options with startPage := ← parsePageSpec? value }
  | "-max-pages" => return { options with maxPages := ← value.toNat? }
  | "-dpi" => return { options with resolution := ← parseReal? value }
  | "-magnification" => return { options with magnification := ← value.toNat? }
  | _ => none

def main (args : List String) : IO UInt32 := do
  let (optionArgs, files) := args.partition (·.startsWith "-")
  let some options := optionArgs.foldlM parseOption? {}
    | IO.eprintln usage; return 2
  let [file] := files
    | IO.eprintln usage; return 2
  let directories := ((← IO.getEnv "TFMFONTS").getD ".").splitOn ":"
  let readTfm (name : String) : IO (Option ByteArray) := do
    for directory in directories do
      let candidates ←
        if directory.endsWith "//" then
          (← System.FilePath.walkDir directory).filterM fun path => return path.fileName == some s!"{name}.tfm"
        else
          pure #[System.FilePath.mk directory / s!"{name}.tfm"]
      for path in candidates do
        if ← path.pathExists then
          return some (← IO.FS.readBinFile path)
    return none
  let dvi ← IO.FS.readBinFile (System.FilePath.withExtension file "dvi")
  let isComplete ← Font.dviType options readTfm dvi IO.print
  return if isComplete then 0 else 1
