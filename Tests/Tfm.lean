import Font.Tfm.PlToTf
import Font.Tfm.TfToPl
import Font.DviType
import Tests.TexLive

/-!
The TFM tools and DVItype against Knuth's trip test and every font metric file in TeX Live. The first argument is the folder
that `lake exe fetch-references` fills, unless that is `references`.
-/

open Font Tests

def texLiveMetrics : IO (Array System.FilePath) := do
  filesWith ((← texLive) / "fonts/tfm") ["tfm"]

def lines (text : String) : List String :=
  (text.splitOn "\n").map (·.trimAscii.toString)

/-- What PLtoTF takes for granted: the header that a font has if nothing is said of it, and sizes of zero. -/
def defaults : List String :=
  ["(FAMILY UNSPECIFIED)", "(FACE F MRR)", "(CODINGSCHEME UNSPECIFIED)", "(SEVENBITSAFEFLAG TRUE)",
    "(CHARHT R 0.0)", "(CHARDP R 0.0)", "(CHARIC R 0.0)"]

/-- The lines of a property list that PLtoTF keeps. It skips comments. In them, TFtoPL puts the steps of a ligature program
that no character leads to, and says that a file was damaged. Two of the font `arev` in TeX Live are. -/
def essence (pl : String) : List String :=
  let kept := (lines pl).foldl (init := (#[], false)) fun (kept, isUnused) line =>
    if isUnused then (kept, line != ")")
    else if line == "(COMMENT THIS PART OF THE PROGRAM IS NEVER USED!" then (kept, true)
    else (if defaults.contains line || line.startsWith "(COMMENT THE TFM FILE WAS BAD" then kept else kept.push line, false)
  kept.1.toList

/-- Metrics of the Japanese fonts of pTeX are also in files called `.tfm`. They have a format of their
own, whose first number is 9 or 11, too small for the length of a TFM file. -/
def isForPTeX (tfm : ByteArray) : Bool :=
  tfm[0]! == 0 && (tfm[1]! == 9 || tfm[1]! == 11)

def testPropertyLists (knuth : System.FilePath) : TestM Unit := do
  let trip ← IO.FS.readBinFile (knuth / "trip.pl")
  check "trip.pl survives PLtoTF and TFtoPL"
    ((tfToPl (plToTf trip).tfm).pl.toUTF8 == trip)
  let tasks ← (← texLiveMetrics).mapM fun path => IO.asTask do
    let tfm ← IO.FS.readBinFile path
    let first := tfToPl tfm
    if isForPTeX tfm then return (s!"{path} is refused", !first.isComplete)
    let second := tfToPl (plToTf first.pl.toUTF8).tfm
    return (s!"the property list of {path} survives", first.isComplete && essence first.pl == essence second.pl)
  for task in tasks do
    let (name, holds) ← IO.ofExcept (← IO.wait task)
    check name holds
  IO.println s!"{tasks.size} TFM files in TeX Live"
  /- A label that is out of reach needs a step to redirect to it, even if its character has no width. -/
  let far := "(LIGTABLE (LABEL C a) " ++ String.join (.replicate 300 "(KRN C a R 0.1) ")
    ++ "(LABEL C b) (KRN C a R 0.2) (STOP)) (CHARACTER C a (CHARWD R 0.5)) (CHARACTER C c (CHARWD R 0.5))"
  let { tfm, hasErrors, .. } := plToTf far.toUTF8
  check "a font can label the program of a character that it lacks"
    (!hasErrors && 256 * tfm[16]!.toNat + tfm[17]!.toNat == 302)
  check "a property list with an error is reported" (plToTf "(CHARACTER C a (CHARWD R 0.5)) junk".toUTF8).hasErrors

/-- The changes to a header that the two programs make on purpose: TFtoPL writes strings in upper case,
and PLtoTF works out for itself whether a font is seven-bit safe. -/
def normalizeHeader (original converted : ByteArray) : ByteArray := Id.run do
  let sevenBitSafe := 92
  let mut bytes := original.set! sevenBitSafe converted[sevenBitSafe]!
  for start in [32, 72] do
    for i in [start + 1:start + 1 + original[start]!.toNat] do
      bytes := bytes.set! i (Char.ofNat original[i]!.toNat).toUpper.toUInt8
  return bytes

/-- The width of every character, looked up through its index. -/
def widths (tfm : ByteArray) : Array (Nat × ByteArray) :=
  let size (i : Nat) := 256 * tfm[2 * i]!.toNat + tfm[2 * i + 1]!.toNat
  let (lh, bc, ec) := (size 1, size 2, size 3)
  let info := 24 + 4 * lh
  let table := info + 4 * (ec + 1 - bc)
  (Array.range (ec + 1 - bc)).map fun i =>
    let start := table + 4 * tfm[info + 4 * i]!.toNat
    (bc + i, tfm.extract start (start + 4))

def testComputerModern : TestM Unit := do
  for path in ← texLiveMetrics do
    let name := path.fileStem.getD ""
    if path.parent.bind (·.fileName) == some "cm" then
      let original ← IO.FS.readBinFile path
      let converted := (plToTf (tfToPl original).pl.toUTF8).tfm
      if name == "cminch" then
        check "cminch only loses widths that it stores twice"
          (widths original == widths converted && original.size == converted.size + 8)
      else
        check s!"{name} comes back byte for byte, apart from its header"
          (normalizeHeader original converted == converted)

/-- TFtoPL repairs a damaged file as it goes, so whatever it writes should be a font without faults. -/
def testDamage (knuth : System.FilePath) : TestM Unit := do
  let trip := (plToTf (← IO.FS.readBinFile (knuth / "trip.pl"))).tfm
  let mut fonts := #[("trip", trip)]
  for path in ← texLiveMetrics do
    let name := path.fileStem.getD ""
    if ["cmr10", "cmsy10", "cmex10", "cmmi10"].contains name then
      fonts := fonts.push (name, ← IO.FS.readBinFile path)
  let mut repaired := 0
  for (name, tfm) in fonts do
    for seed in [0:400] do
      let picks := noise seed 24
      let mut damaged := tfm
      for i in [0:1 + seed % 8] do
        let position := (256 * picks[3 * i]!.toNat + picks[3 * i + 1]!.toNat) % tfm.size
        damaged := damaged.set! position picks[3 * i + 2]!
      let first := tfToPl damaged
      if first.isComplete then
        repaired := repaired + 1
        let second := tfToPl (plToTf first.pl.toUTF8).tfm
        let faults := (second.transcript.splitOn "Bad TFM file").length - 1
        check s!"{name} with damage {seed} is repaired" (second.isComplete && faults == 0)
          second.transcript
  IO.println s!"{repaired} damaged files repaired"

/-- Settings that make TeX Live's TeX pass the trip test. -/
def tripSettings : String :=
  "error_line = 64\nhalf_error_line = 32\nmax_print_line = 72\nmain_memory = 2999\n\
   max_strings = 3000\npool_size = 34000\nstring_vacancies = 8000\nfont_mem_size = 20000\n\
   font_max = 75\nstack_size = 200\nnest_size = 40\nbuf_size = 500\nsave_size = 600\n\
   dvi_buf_size = 800\nmax_in_open = 6\nparam_size = 60\ntrie_size = 8000\nMAKETEXTFM = 0\n\
   MAKETEXTEX = 0\nTEXINPUTS = .\nTFMFONTS = .\nTEXFORMATS = .\nTEXPOOL = .\n\
   openout_any = a\nopenin_any = a\n"

def tex (directory : System.FilePath) (arguments : Array String) (typed : String) : IO Unit := do
  let environment := #[("TEXMFCNF", some directory.toString)]
  let child ← IO.Process.spawn {
    cmd := "tex", args := arguments, cwd := directory, env := environment
    stdin := .piped, stdout := .null, stderr := .null }
  let (stdin, child) ← child.takeStdin
  stdin.putStr typed
  stdin.flush
  discard child.wait

/-- Glue was in single precision where Knuth made his reference output, and is in double precision in
TeX Live. -/
def inSinglePrecision (line : String) : String :=
  " ".intercalate <| (line.splitOn " ").map fun word =>
    match word.toNat? with
    | some number => toString number.toFloat32.toUInt64
    | none => word

def testDviType (knuth : System.FilePath) : TestM Unit := do
  IO.FS.withTempDir fun directory => do
    let tfm := (plToTf (← IO.FS.readBinFile (knuth / "trip.pl"))).tfm
    IO.FS.writeBinFile (directory / "trip.tfm") tfm
    IO.FS.writeBinFile (directory / "trip.tex") (← IO.FS.readBinFile (knuth / "trip.tex"))
    IO.FS.writeFile (directory / "texmf.cnf") tripSettings
    tex directory #["-ini", "-progname=initex"] "\n\\input trip\n"
    tex directory #["-progname=tex"] " &trip  trip \n"
    let output ← IO.mkRef ""
    let isComplete ← dviType
      { level := .mnemonics, startPage := .replicate 10 none, resolution := 72.27 }
      (fun name => return if name == "trip" then some tfm else none)
      (← IO.FS.readBinFile (directory / "trip.dvi")) (fun text => output.modify (· ++ text))
    let ours := (← output.get).splitOn "\n"
    let knuths := (← IO.FS.readFile (knuth / "trip.typ")).splitOn "\n"
    check "DVItype reads all of trip.dvi" isComplete
    check "trip.typ has as many lines as Knuth's" (ours.length == knuths.length)
    let mut rounded := 0
    for (our, knuth) in ours.zip knuths do
      if our != knuth && inSinglePrecision our == knuth then rounded := rounded + 1
      else unless our.startsWith "' TeX output" do
        check "trip.typ" (our == knuth) s!"{our} should be {knuth}"
    IO.println s!"{knuths.length} lines of trip.typ, {rounded} equal after rounding to single precision"

def main (arguments : List String) : IO UInt32 := do
  let knuth := (← referenceFolder arguments) / "knuth"
  runTests do
    testPropertyLists knuth
    testComputerModern
    testDamage knuth
    testDviType knuth
