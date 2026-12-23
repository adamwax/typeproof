import Tests.TexLive

/-! Documents typeset with `leantex` and with TeX Live's `pdflatex`, which have to leave the same files. -/

namespace Tests

open System (FilePath)

/-- What it takes to typeset a document in both ways. -/
structure Bench where
  /-- The folder with the trees of TeX Live. -/
  texLive : FilePath
  engine : FilePath
  format : FilePath
  /-- A folder for programs that TeX Live lacks. -/
  programs : FilePath

/-- Runs tests that need both. -/
def Bench.using (tests : Bench → TestM Unit) : TestM Unit := IO.FS.withTempDir fun programs => do
  let .ok tree ← Tests.texLive.toBaseIO | IO.println "TeX Live is not installed, so there is nothing to compare with."
  let texLive := tree.parent.getD tree
  let build : FilePath := ".lake" / "build"
  discard <| run (build / "bin" / "latex-format").toString #["--texmf", texLive.toString]
  let (engine, format) := (build / "bin" / "leantex", build / "latex.fmt")
  tests { texLive, engine := ← IO.FS.realPath engine, format := ← IO.FS.realPath format, programs }

/-- What a program leaves for a document. -/
structure Result where
  /-- The files, by their names. PDFs, and what a program prints, are not among them. -/
  files : List (String × ByteArray)
  pdfs : List (String × ByteArray)
  log : String

/-- The errors, and what the package `minted` says about them. -/
def Result.problems (result : Result) : List String :=
  (result.log.splitOn "\n").filter fun line => [" => ", "! "].any (line.startsWith ·)

/-- Runs a program several times in a folder with some files, on the first of them. The time is always the same, because indexes
of listings have it. -/
def Bench.typeset (bench : Bench) (folder : FilePath) (command : String) (arguments : List String)
    (files : List (String × String)) (passes : Nat) : IO Result := do
  for (name, content) in files do
    IO.FS.createDirAll ((folder / name).parent.getD folder)
    IO.FS.writeFile (folder / name) content
    -- Packages make a picture again if its source is just as old, and they only count whole seconds.
    discard <| run "touch" #["-t", "202512210000", (folder / name).toString]
  let root := (files.map (·.1)).headD ""
  let path := s!"{bench.programs}:{(← IO.getEnv "PATH").getD ""}"
  for _ in [0:passes] do
    discard <| IO.Process.output {
      cmd := command, args := (arguments ++ [root]).toArray, cwd := folder
      env := #[("SOURCE_DATE_EPOCH", "1766400000"), ("PATH", path)] }
  let paths ← (← folder.walkDir).filterM fun path =>
    return !(← path.isDir) && !["log", "commands", "sought"].any (path.extension == some ·)
  let left ← (paths.qsort (·.toString < ·.toString)).toList.mapM fun path =>
    return ((path.toString.drop (folder.toString.length + 1)).copy, ← IO.FS.readBinFile path)
  let (pdfs, files) := left.partition fun (name, _) => name.endsWith ".pdf"
  return { files, pdfs, log := .fromUTF8Lossy (← IO.FS.readBinFile (folder / root |>.withExtension "log")) }

def Bench.ours (bench : Bench) (folder : FilePath) (files : List (String × String)) (passes : Nat) : IO Result :=
  bench.typeset (folder / "leantex") bench.engine.toString (files := files) (passes := passes) [
    "--input", ".", "--output", ".", "--texmf", bench.texLive.toString, "--format", bench.format.toString]

def Bench.theirs (bench : Bench) (folder : FilePath) (files : List (String × String)) (passes : Nat) (needsShell : Bool) :
    IO Result :=
  bench.typeset (folder / "pdflatex") "pdflatex" (files := files) (passes := passes)
    ["-interaction=batchmode", if needsShell then "-shell-escape" else "-shell-restricted"]

/-- The first line of a listing, and the first one that differs in two files. -/
def difference (ours theirs : ByteArray) : String :=
  let lines (bytes : ByteArray) := (String.fromUTF8Lossy bytes).splitOn "\n"
  let start := (lines theirs)[1]?.getD ""
  match ((lines ours).zip (lines theirs)).find? fun (our, their) => our != their with
  | some (our, their) => s!"after {start} there is\n  {our}\n  not\n  {their}"
  | none => s!"after {start} one of them goes on"

/-- Checks that two runs leave the same files, and the same problems. -/
def checkResults (name : String) (ours theirs : Result) : TestM Unit := do
  let names (result : Result) := (result.files ++ result.pdfs).map (·.1)
  let (more, missing) := ((names ours).removeAll (names theirs), (names theirs).removeAll (names ours))
  check s!"{name}: the files" (more.isEmpty && missing.isEmpty) s!"there is {more}, but no {missing}"
  for (file, content) in ours.files do
    let some expected := theirs.files.lookup file | continue
    check s!"{name}: {file}" (content == expected) (difference content expected)
  check s!"{name}: the problems" (ours.problems == theirs.problems) s!"{ours.problems} should be {theirs.problems}"

end Tests
