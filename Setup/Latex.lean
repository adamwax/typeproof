import Latex.Engine
import Packages.Installer
import Setup.Folders
import Setup.Mends
import Setup.Progress
import Store.Disk
import Tex.Live

/-!
# LaTeX, before anything is compiled

LaTeX comes from the TeX Live of this computer. If there is none, what LaTeX needs of it is downloaded. The engine then reads all of LaTeX
once and writes what it knows into a format, from which each compile starts.
-/

namespace Setup

open System (FilePath)

/-- Downloads what LaTeX needs of TeX Live. The fonts for bullet lists and the T1 encoding are not in there, because they are three times as
large as all the rest. -/
def downloadLatex (folders : Folders) (repository : String) (progress : Progress) : IO Unit := do
  let megabytes (bytes : Nat) := (bytes + 500000) / 1000000
  let installer ← Packages.Installer.openAt folders.packages repository (some Packages.usualRelease)
  discard <| installer.provideBasic folders.texLive fun
    | .list => progress.tell "Downloading TeX Live's list of packages"
    | .packages release size done =>
      progress.tell s!"Downloading LaTeX from TeX Live {release}" s!"{megabytes done} of {megabytes size} MB"
    | .unpacking count done => progress.tell "Unpacking LaTeX" s!"{done} of {count} packages"

/-- Installs the fonts for bullet lists and the T1 encoding, unless they are there. If that fails, a document that needs them tries it
again, and says so. -/
def provideOutlines (installer : Packages.Installer) (trees : Array FilePath) : IO Unit := do
  unless ← trees.anyM Tex.hasOutlines do
    discard <| installer.provide "cm-super-t1.enc" (← IO.monoMsNow) fun _ => pure ()

/-- What LaTeX is built from: what we mend in it, and with the time of each last change the engine and the TeX trees with their lists of
files, which every update writes again. -/
private def sourcesOf (leantex : FilePath) (trees : Array FilePath) : IO String := do
  let lists ← trees.flatMapM fun tree => do
    let inner := (← tree.readDir).map (·.path / "ls-R")
    return #[tree, tree / "ls-R"] ++ inner.qsort (·.toString < ·.toString)
  let files ← (← (#[leantex] ++ lists).filterM (·.pathExists)).mapM IO.FS.realPath
  let lines ← files.mapM fun file => return s!"{file} {(← file.metadata).modified.sec}"
  return "\n".intercalate (lines.toList ++ [mends])

/-- What TeX says about an error that it cannot get past, or else the last that it says. -/
private def reasonIn (messages : ByteArray) : String :=
  -- Some hyphenation patterns greet the user in Latin-1.
  let lines := (String.fromUTF8Lossy messages).splitOn "\n"
  let error := lines.dropWhile (!·.startsWith "! ")
  "\n".intercalate (if error.isEmpty then lines.drop (lines.length - 10) else error.take 10)

/-- Has the engine read TeX Live's file `NAME.ini`, which builds the format for the program with that name. -/
private def makeFormat (leantex : FilePath) (trees : Array FilePath) (name : String) : IO ByteArray :=
  IO.FS.withTempDir fun folder => do
    IO.FS.writeFile (folder / firstAid) mends
    let engine ← IO.Process.spawn {
      cmd := leantex.toString
      args := #["--initex", "--input", folder.toString, "--output", folder.toString] ++
        -- The star starts the engine in e-TeX's extended mode, which LaTeX needs.
        trees.flatMap (#["--texmf", ·.toString]) ++ #[s!"*{name}.ini"]
      stdin := .null
      stdout := .piped }
    let messages ← engine.stdout.readBinToEnd
    unless (← engine.wait) == 0 do throw <| .userError (reasonIn messages)
    IO.FS.readBinFile (folder / s!"{name}.fmt")

/-- The file that says what a format was built from. -/
private def stampOf (format : FilePath) : FilePath := format.addExtension "sources"

/-- Whether a format is there that was built from these. -/
def isBuilt (leantex : FilePath) (trees : Array FilePath) (format : FilePath) : IO Bool := do
  unless (← format.pathExists) && (← (stampOf format).pathExists) do return false
  return (← IO.FS.readFile (stampOf format)) == (← sourcesOf leantex trees)

/-- Builds LaTeX into the format that takes the place of an engine of TeX Live's. -/
def buildFormat (leantex : FilePath) (trees : Array FilePath) (engine : Latex.Engine) (format : FilePath) : IO Unit := do
  let sources ← sourcesOf leantex trees
  -- The last one may be from an engine that this one does not understand.
  for old in [stampOf format, format] do Store.Disk.remove old
  let made ← makeFormat leantex trees engine.name
  if let some folder := format.parent then IO.FS.createDirAll folder
  Store.Disk.replace format made
  Store.Disk.replace (stampOf format) sources.toUTF8

end Setup
