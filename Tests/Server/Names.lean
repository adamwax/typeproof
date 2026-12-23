import Biber.Unicode
import Tests.Server.Check
import Tex.Project

namespace Tests.Server

/-- Names of files, as a Mac may store them and as people type them. -/
private def spellings : List (String × String) := [
  ("main.tex", "main.tex"),
  ("U\u0308bersicht", "\u00dcbersicht"),
  ("\u00dcbersicht", "\u00dcbersicht"),
  ("Vie\u0323\u0302t", "Vi\u1ec7t"),
  ("\u1112\u1161\u11ab\u1100\u1173\u11af", "\ud55c\uae00"),
  -- Nothing changes when there is no such letter, when a mark comes first, or when another one is in between.
  ("q\u0308", "q\u0308"),
  ("\u0308a", "\u0308a"),
  ("a\u0305\u0308", "a\u0305\u0308")]

private def codes (text : String) : List Nat :=
  text.toList.map Char.toNat

/-- Checks how names are spelled, and that a document finds its files however they are. -/
def names : Checks Unit := do
  for (apart, whole) in spellings do
    checkEq s!"{apart} is spelled with {whole.length} characters" (codes (Biber.Unicode.nfc apart)) (codes whole)
  let (apart, whole) := ("U\u0308bersicht.txt", "\u00dcbersicht.txt")
  IO.FS.withTempDir fun folder => do
    let project : Tex.Project := { input := folder.toString, output := folder.toString, root := "main.tex", trees := {} }
    for (stored, asked) in [(apart, whole), (whole, apart), (apart, "\u00dcbersicht.TXT")] do
      IO.FS.writeFile (folder / stored) "found"
      check s!"{stored} with {stored.length} characters is found as {asked} with {asked.length}"
        ((← (← project.access).read asked) == some "found".toUTF8)
      IO.FS.removeFile (folder / stored)

end Tests.Server
