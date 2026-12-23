import Tests.PdfSupport
import Tex.Files
import Tex.Tree

/-! The files of TeX Live, which tests read. -/

namespace Tests

/-- The tree that has everything but the settings of this installation. -/
def texLive : IO System.FilePath := do
  return (← run "kpsewhich" #["-var-value=TEXMFDIST"]).trimAscii.toString

/-- Whether TeX Live has all of its packages and fonts here. -/
def isTexLiveComplete : IO Bool := do
  let .ok root ← (run "kpsewhich" #["-var-value=TEXMFROOT"]).toBaseIO | return false
  let packages := s!"{root.trimAscii}/tlpkg/texlive.tlpdb"
  return (← (run "grep" #["-q", "^name scheme-full$", packages]).toBaseIO) matches .ok _

/-- Does a test if TeX Live has the files that it needs. Otherwise says which of them are missing. -/
def ifInstalled (names : List String) (what : String) (test : TestM Unit) : TestM Unit := do
  let missing ← names.filterM fun name => return (← (run "kpsewhich" #[name]).toBaseIO) matches .error _
  if missing.isEmpty then test else IO.println s!"TeX Live lacks {", ".intercalate missing}, so {what} are not tested."

def filesWith (directory : System.FilePath) (extensions : List String) : IO (Array System.FilePath) := do
  return (← directory.walkDir).filter fun path => extensions.contains (path.extension.getD "")

/-- Finds files by name, as `leantex` does. -/
def texLiveFiles : IO Tex.FileAccess := do
  let some root := (← texLive).parent | throw (.userError "TeX Live is not in a folder")
  let trees ← Tex.Trees.load [root.toString] true
  return {
    read := fun name => (trees.find name)[0]?.mapM fun (path : String) => IO.FS.readBinFile path
    write := fun name _ => throw (.userError s!"{name} cannot be written here")
    treeFiles := fun endings => return trees.flatMap (·.filesEnding endings) }

end Tests
