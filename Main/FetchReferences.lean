/-!
`lake exe fetch-references` downloads what our TeX, its companions, Metafont and BibTeX are measured against: the sources of the
programs that they are ports of, whose sections our comments name, Knuth's trip and trap tests, the test of e-TeX's own
features, HarfBuzz's fonts for testing Apple's tables, and Unicode's test for the ends of lines. They go to `references`, a folder
that Git ignores, or to another one that is given.
-/

/-- Files from one place that go to the same folder. -/
structure Collection where
  folder : String
  url : String
  files : List String

/-- CTAN sends us on to a mirror, which is another one each time. -/
def ctan : String := "https://mirror.ctan.org"

/-- The sources of the programs in TeX Live 2026. CTAN has them too, but only in an archive of 99 MB. -/
def texLive : String :=
  "https://raw.githubusercontent.com/TeX-Live/texlive-source/f26cc5ed05a1f784d1e694fe5b9cfc3ce992c03d/texk/web2c"

def harfBuzz : String := "https://raw.githubusercontent.com/harfbuzz/harfbuzz/12.3.2/test/shape/data"

def collections : List Collection := [
  { folder := "knuth", url := s!"{ctan}/systems/knuth/dist/tex", files := [
      "tex.web", "tripman.tex", "trip.tex", "trip.pl", "tripin.log", "trip.log", "trip.fot", "trip.typ", "tripos.tex"] },
  { folder := "metafont", url := s!"{ctan}/systems/knuth/dist/mf", files := [
      "mf.web", "trapman.tex", "trap.mf", "trap.pl", "trapin.log", "trapin.fot", "trap.log", "trap.fot", "trap.72270gf"] },
  { folder := "texware", url := s!"{ctan}/systems/knuth/dist/texware", files := ["pltotf.web", "tftopl.web", "dvitype.web"] },
  { folder := "etex", url := s!"{texLive}/etexdir", files := ["etex.ch"] },
  { folder := "etrip", url := s!"{texLive}/etexdir/etrip", files := [
      "etripman.tex", "etrip.tex", "etrip.pl", "etripin.log", "etrip.log", "etrip.fot", "etrip.typ", "etrip.out"] },
  { folder := "bibtex", url := s!"{ctan}/biblio/bibtex/base", files := ["bibtex.web"] },
  { folder := "bibtex", url := texLive, files := ["bibtex.ch"] },
  { folder := "unicode", url := "https://www.unicode.org/Public/17.0.0/ucd/auxiliary", files := ["LineBreakTest.txt"] },
  { folder := "harfbuzz", url := s!"{harfBuzz}/in-house/fonts", files := [
      "MORXTwentyeight.ttf", "TRAK.ttf", "e6185e88b04432fbf373594d5971686bb7dd698d.ttf"] },
  { folder := "harfbuzz", url := s!"{harfBuzz}/text-rendering-tests/fonts", files := [
      "TestKERNOne.otf", "TestMORXEight.ttf", "TestMORXEighteen.ttf", "TestMORXEleven.ttf", "TestMORXForty.ttf",
      "TestMORXFour.ttf", "TestMORXFourteen.ttf", "TestMORXFourtyone.ttf", "TestMORXNine.ttf", "TestMORXOne.ttf",
      "TestMORXSeventeen.ttf", "TestMORXSixteen.ttf", "TestMORXTen.ttf", "TestMORXThirteen.ttf",
      "TestMORXThirtyeight.ttf", "TestMORXThirtyfive.ttf", "TestMORXThirtyfour.ttf", "TestMORXThirtynine.ttf",
      "TestMORXThirtyone.ttf", "TestMORXThirtyseven.ttf", "TestMORXThirtythree.ttf", "TestMORXThirtytwo.ttf",
      "TestMORXThree.ttf", "TestMORXTwelve.ttf", "TestMORXTwenty.ttf", "TestMORXTwentyeight.ttf",
      "TestMORXTwentyfive.ttf", "TestMORXTwentynine.ttf", "TestMORXTwentyone.ttf", "TestMORXTwentyseven.ttf",
      "TestMORXTwentysix.ttf", "TestMORXTwentythree.ttf", "TestMORXTwentytwo.ttf", "TestMORXTwo.ttf"] }]

def main (arguments : List String) : IO Unit := do
  let references : System.FilePath := arguments.headD "references"
  for { folder, url, files } in collections do
    let folder := references / folder
    let files ← files.filterM fun (file : String) => return !(← (folder / file).pathExists)
    if files.isEmpty then continue
    IO.println s!"Downloading {", ".intercalate files} to {folder}"
    let unfinished := folder / "unfinished"
    IO.FS.createDirAll unfinished
    let options := #["--fail", "--fail-early", "--silent", "--show-error", "--location", "--proto", "=https",
      "--retry", "5", "--retry-all-errors", "--remote-name-all"]
    discard <| IO.Process.run { cmd := "curl", args := options ++ files.map (s!"{url}/{·}"), cwd := unfinished }
    for file in files do IO.FS.rename (unfinished / file) (folder / file)
    IO.FS.removeDirAll unfinished
