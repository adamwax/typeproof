import Font.OpenType.Names
import Packages.Index
import Std.Data.HashSet
import Tex.Live

/-!
`lake exe list-fonts` writes the names of TeX Live's OpenType fonts to `Font/OpenType/fonts.txt`, which goes into `leantex`. A new
TeX Live has more of them. So it has to run again then, on a computer that has all of it.
-/

open Font.OpenType System

def main : IO UInt32 := do
  let some root := (← (← Tex.findTexLive).filterM (· / "tlpkg" / "texlive.tlpdb" |>.pathExists))[0]?
    | IO.eprintln "There is no TeX Live here."; return 1
  let index := Packages.Index.ofDatabase (← IO.FS.readFile (root / "tlpkg" / "texlive.tlpdb")) ""
  let fonts := root / "texmf-dist" / "fonts"
  let mut found := #[]
  for path in (← (fonts / "opentype").walkDir) ++ (← (fonts / "truetype").walkDir) do
    let file := path.fileName.getD ""
    if fileEndings.any (file.toLower.endsWith ·) then
      -- Someone may have put other fonts there.
      let some ({ name := package, .. }, _) := index.find? file | continue
      for font in NamedFont.ofFile file (← IO.FS.readBinFile path) do
        /- If several fonts have the same name, a document gets the first of them. That should be the most ordinary one. This one says that it
        belongs to GFS Didot, which has a bold italic font of its own. -/
        let isMisnamed := font.postScriptName == "GFSArtemisia-BoldItalic"
        let isOrdinary := (font.postScriptName.splitOn "Regular").length > 1
        let order := [toString isMisnamed, (path.parent.getD "").toString, toString font.isItalic, toString !isOrdinary, file]
        found := found.push (order, { font with package })
  let mut lines := #[]
  let mut known : Std.HashSet String := {}
  for (_, font) in found.toList.mergeSort (·.1 ≤ ·.1) do
    unless known.contains font.postScriptName do
      known := known.insert font.postScriptName
      lines := lines.push font.line
  IO.FS.writeFile ("Font" / "OpenType" / "fonts.txt") ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"TeX Live has {lines.size} fonts."
  return 0
