/-!
# Finding TeX Live

The engine takes TeX's packages and fonts from the TeX Live that is installed on this computer, or else from what
`lake exe fetch-latex` has downloaded of it.
-/

namespace Tex

open System (FilePath)

/-- Whether a tree has LaTeX. TeX Live can be installed without it. -/
private def hasLatex (tree : FilePath) : IO Bool :=
  (tree / "tex" / "latex" / "base" / "latex.ltx").pathExists

/-- The newest release in a folder where TeX Live's installer puts them side by side. A Mac can have the whole of
`2026` and also `2026basic`, which has less in it. -/
private def newestRelease (folder : FilePath) : IO (Array FilePath) := do
  unless ← folder.isDir do return #[]
  let releases ← (← folder.readDir).filterM fun entry => hasLatex (entry.path / "texmf-dist")
  let year (name : String) : Nat := (name.takeWhile Char.isDigit).toNat?.getD 0
  let isBetter (one other : IO.FS.DirEntry) : Bool :=
    let (one, other) := (one.fileName, other.fileName)
    year one > year other || year one == year other && one.length < other.length
  return (releases.qsort isBetter).take 1 |>.map (·.path)

/-- Where Linux distributions put the parts of TeX Live. The one that is searched first comes first. -/
private def packaged : Array FilePath :=
  #["/var/lib/texmf", "/usr/share/texmf", "/usr/share/texlive/texmf-dist", "/usr/share/texmf-dist"]

/-- Where `lake exe fetch-latex` puts what it downloads. It is in the folder of this project, whose programs are in
`.lake/build/bin`. -/
def ownFolder : IO FilePath := do
  return Nat.repeat (·.parent.getD ".") 4 (← IO.appPath) / "texlive"

/-- The folders of the TeX Live that is installed here, the one to search first in front. If there is none, the newest of those that were
downloaded into the folder `own` takes its place. -/
def findTexLive (own : IO FilePath := ownFolder) : IO (Array FilePath) := do
  let home := ((← IO.getEnv "HOME").map (FilePath.mk · / "texlive")).toArray
  for folder in #[FilePath.mk "/usr/local/texlive"] ++ home do
    let found ← newestRelease folder
    unless found.isEmpty do return found
  let found ← packaged.filterM (·.isDir)
  if ← found.anyM hasLatex then return found
  newestRelease (← own)

/-- The year of the TeX Live that a tree belongs to. Its installer leaves a file that says so, and so do Linux
distributions. -/
def releaseOf (tree : FilePath) : IO (Option Nat) := do
  for folder in tree :: tree.parent.toList do
    let file := folder / "release-texlive.txt"
    if ← file.pathExists then
      let words := (((← IO.FS.readFile file).splitOn "\n").headD "").splitOn " "
      if let some year := words.findSome? (·.toNat?) then return year
  return none

/-- Whether a tree has the outlines of the fonts for bullet lists and the T1 encoding, which TeX Live's basic scheme
lacks. -/
def hasOutlines (tree : FilePath) : IO Bool :=
  [tree, tree / "texmf-dist"].anyM fun root => (root / "fonts" / "type1" / "public" / "cm-super").isDir

end Tex
