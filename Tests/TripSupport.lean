import Font.DviType
import Font.Tfm.PlToTf
import Std.Data.HashMap
import Tests.PdfSupport
import Tex.Engine.Run

/-!
What the trip test and the e-TRIP test have in common. Both run TeX twice on one file, which first dumps a format and
then uses it, and compare what TeX writes with reference files.
-/

open Tests

namespace Trip

/-- The capacities that `tripman.tex` asks for, and those in `tex.web`. -/
def config : Tex.Engine.Config where
  initex := true
  memTop := 3000
  memMax := 3000
  bufSize := 500
  errorLine := 64
  halfErrorLine := 32
  maxPrintLine := 72
  stackSize := 200
  maxInOpen := 6
  fontMax := 75
  fontMemSize := 20000
  paramSize := 60
  nestSize := 40
  maxStrings := 1674
  poolSize := 8367
  saveSize := 600
  trieSize := 8000
  trieOpSize := 500
  dviBufSize := 800
  hashSize := 2100
  hashPrime := 1777
  hyphSize := 307
  eightBit := false
  isTexLive := false

abbrev Files := Std.HashMap String ByteArray

/-- Runs TeX on files in memory, and returns what the user sees on the terminal, including the lines typed. -/
def runTex (config : Tex.Engine.Config) (files : IO.Ref Files) (typed : List String) : IO ByteArray := do
  let screen ← IO.mkRef ByteArray.empty
  let typed ← IO.mkRef typed
  let job : Tex.Engine.Job := {
    config
    files := {
      read := fun name => return (← files.get)[name]?
      write := fun name bytes => files.modify (·.insert name bytes)
      pathInTexLive := pure }
    terminal := {
      write := fun bytes => screen.modify (· ++ bytes)
      readLine := do
        let line :: rest ← typed.get | return none
        typed.set rest
        screen.modify (· ++ (line ++ "\n").toUTF8)
        return some line.toUTF8 } }
  discard job.run
  screen.get

def dviListing (font : String) (dvi tfm : ByteArray) : IO ByteArray := do
  let output ← IO.mkRef ""
  discard <| Font.dviType { level := .mnemonics, startPage := .replicate 10 none, resolution := 72.27 }
    (fun name => return if name == font then some tfm else none) dvi (fun text => output.modify (· ++ text))
  return (← output.get).toUTF8

/-- What the two runs of a test produced. -/
structure Results where
  firstScreen : ByteArray
  firstLog : ByteArray
  screen : ByteArray
  log : ByteArray
  listing : ByteArray
  files : Files

/-- Runs TeX twice on `name.tex`, whose font is called `name` too, with the given lines typed on the terminal. -/
def runTwice (config : Tex.Engine.Config) (references : System.FilePath) (name : String) (first second : List String) :
    IO Results := do
  let reference (extension : String) := IO.FS.readBinFile (references / s!"{name}.{extension}")
  let tfm := (Font.plToTf (← reference "pl")).tfm
  let files ← IO.mkRef (Std.HashMap.ofList [(s!"{name}.tex", ← reference "tex"), (s!"{name}.tfm", tfm)])
  let file (extension : String) := return (← files.get).getD s!"{name}.{extension}" .empty
  let firstScreen ← runTex config files first
  let firstLog ← file "log"
  let screen ← runTex config files second
  let log ← file "log"
  let listing ← dviListing name (← file "dvi") tfm
  return { firstScreen, firstLog, screen, log, listing, files := ← files.get }

/-- Writes everything to a folder, for a closer look. -/
def Results.write (results : Results) (folder : System.FilePath) (name : String) : IO Unit := do
  IO.FS.createDirAll folder
  for (file, bytes) in results.files.toList ++ [(s!"{name}in.fot", results.firstScreen),
      (s!"{name}in.log", results.firstLog), (s!"{name}.fot", results.screen), (s!"{name}.typ", results.listing)] do
    IO.FS.writeBinFile (folder / file) bytes

/-! ## Comparing with the reference files -/

def lines (bytes : ByteArray) : Array String :=
  (String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat)).splitOn "\n" |>.toArray

def roundToSingle (n : Nat) : Nat := n.toFloat32.toUInt64.toNat

/-- The number of scaled points that TeX prints as `text`, such as 98304 for `1.5`. -/
def scaled? (text : String) : Option Nat := do
  let [whole, fraction] := text.splitOn "." | none
  return (← whole.toNat?) * 65536 + ((← fraction.toNat?) * 65536 + 10 ^ fraction.length / 2) / 10 ^ fraction.length

/--
Whether two words of output are the same number apart from rounding. Knuth's reference files come from a TeX with
single-precision glue ratios. Ours are double, as in TeX Live, so his numbers have to be ours rounded.
-/
def agreesInSinglePrecision (our knuth : String) : Bool :=
  let units := ["fil", "fill", "filll"]
  let unitOf (word : String) := (units.find? (word.endsWith ·)).getD ""
  let number (word : String) := (word.dropEnd (unitOf word).length).toString
  let agree (parse : String → Option Nat) := match parse (number our), parse (number knuth) with
    | some a, some b => roundToSingle a == b
    | _, _ => false
  unitOf our == unitOf knuth && (agree String.toNat? || agree scaled?)

/-- The numbers in the line of statistics about the string pool. Ours are smaller, because the pool has no messages. -/
def poolStatistics? (line : String) : Option (Nat × Nat) := do
  let [strings, characters] := line.splitOn " strings of total length " | none
  return (← strings.toNat?, ← characters.toNat?)

/-- How a line of ours may differ from the reference. -/
inductive Difference where
  | none
  | rounding
  | strings
  | wrong
  deriving BEq

def compareLines (our their : String) : Difference :=
  if our == their then .none
  else if (poolStatistics? our).isSome && (poolStatistics? their).isSome then .strings
  else
    let (ourWords, theirWords) := (our.splitOn " ", their.splitOn " ")
    let wrong := (ourWords.zip theirWords).filter fun (a, b) => a != b
    if ourWords.length == theirWords.length && wrong.all fun (a, b) => agreesInSinglePrecision a b then .rounding
    else .wrong

/-- Lines of a reference file, the first of them at `line`, and what has to stand in their place in ours. -/
structure Change where
  line : Nat
  theirs : List String
  ours : List String

/-- Makes the changes in a reference file. They have to be in order. -/
def makeChanges (name : String) (changes : List Change) (reference : Array String) : TestM (Array String) := do
  let mut lines := #[]
  let mut next := 0
  for change in changes do
    let first := change.line - 1
    let stop := first + change.theirs.length
    let found := reference.extract first stop
    check s!"line {change.line} of the reference for {name}" (found == change.theirs.toArray)
      s!"is {repr found}, not {repr change.theirs}"
    lines := lines ++ reference.extract next first ++ change.ours
    next := stop
  return lines ++ reference.extract next reference.size

/--
Compares a file of ours with a reference file in which `changes` have been made. `rounded` is how many lines may differ
because of rounding, and `strings` how many because of the size of the string pool.
-/
def compare (name : String) (ours theirs : ByteArray) (changes : List Change := []) (rounded : Nat := 0)
    (strings : Nat := 0) : TestM Unit := do
  let ours := lines ours
  let theirs ← makeChanges name changes (lines theirs)
  check s!"{name} has as many lines as the reference" (ours.size == theirs.size) s!"{ours.size}, not {theirs.size}"
  let differences := ours.zipWith compareLines theirs
  let mut complaints := 0
  for our in ours, their in theirs, difference in differences, line in [1:ours.size + 1] do
    if complaints == 10 then
      check s!"{name}, from line {line} on" false "not compared after ten wrong lines"
      break
    if difference == .wrong then complaints := complaints + 1
    check s!"line {line} of {name}" (difference != .wrong) s!"is {repr our}, not {repr their}"
  let count (kind : Difference) := (differences.filter (· == kind)).size
  check s!"{name} differs only where the manual allows it" (count .rounding == rounded && count .strings == strings)
    s!"{count .rounding} lines of rounding and {count .strings} of string counts"
  IO.println s!"{name}: {count .none} of {theirs.size} lines are identical, {count .rounding} differ by rounding, \
    {count .strings} in the size of the string pool"

/-- Compares what `trip.tex` produced with Knuth's files. -/
def compareTrip (knuth : System.FilePath) (results : Results) (firstLog log screen : List Change := []) :
    TestM Unit := do
  let reference (name : String) := IO.FS.readBinFile (knuth / name)
  compare "tripin.log" results.firstLog (← reference "tripin.log") firstLog (strings := 1)
  compare "trip.log" results.log (← reference "trip.log") log (rounded := 8)
  compare "trip.fot" results.screen (← reference "trip.fot") screen
  compare "trip.typ" results.listing (← reference "trip.typ") (rounded := 3)
  compare "tripos.tex" (results.files.getD "tripos.tex" .empty) (← reference "tripos.tex")
  check "8terminal.tex is empty" (results.files["8terminal.tex"]?.any ByteArray.isEmpty)

end Trip
