import Font.Tfm.TfToPl
import Mf.Run
import Tests.TripSupport

/-!
Knuth's trap test for Metafont. `trapman.tex` says how to run it and which differences are allowed.

    lake exe fetch-references                  downloads the test to `references`
    lake exe test-trap [REFERENCES [OUTPUT]]   runs it, and writes what Metafont produced to `OUTPUT`
-/

open Tests Trip

namespace Trap

/-- The capacities that `trapman.tex` asks for, and those in `mf.web`. -/
def config : Mf.Config where
  isInimf := true
  memTop := 3000
  memMax := 3000
  maxInternal := 100
  bufSize := 500
  errorLine := 64
  halfErrorLine := 32
  maxPrintLine := 72
  screenWidth := 100
  screenDepth := 200
  stackSize := 30
  maxStrings := 2000
  poolSize := 32000
  moveSize := 5000
  maxWiggle := 300
  pathSize := 300
  bistackSize := 785
  ligTableSize := 5000
  maxKerns := 500
  maxFontDimen := 50
  hashSize := 2100
  hashPrime := 1777
  maxInOpen := 6
  paramSize := 150
  eightBit := false
  hasScreen := true

/-- Runs Metafont on files in memory, and returns what the user sees on the terminal, including the lines typed. -/
def runMetafont (files : IO.Ref Files) (typed : List String) : IO ByteArray := do
  let screen ← IO.mkRef ByteArray.empty
  let typed ← IO.mkRef typed
  let job : Mf.Job := {
    config
    files := {
      read := fun name => return (← files.get)[name]?
      write := fun name bytes => files.modify (·.insert name bytes) }
    terminal := {
      write := fun bytes => screen.modify (· ++ bytes)
      readLine := do
        let line :: rest ← typed.get | return none
        typed.set rest
        screen.modify (· ++ (line ++ "\n").toUTF8)
        return some line.toUTF8 } }
  discard job.run
  screen.get

/-- A line about the string pool. Ours has more room, because the messages of Metafont are not in it. -/
def usage (line : Nat) (theirs ours : String) : Change := { line, theirs := [theirs], ours := [ours] }

/-- The changes in what the first run writes, when the line about the string pool is number `line`. -/
def firstChanges (line dumped : Nat) : List Change :=
  [usage line "String usage 26&83 (892&11481 still untouched)" "String usage 26&83 (1974&31917 still untouched)",
    usage dumped "1116 strings of total length 20570" "510 strings of total length 2379"]

def lastUsage (line : Nat) : Change :=
  usage line "String usage 41&161 (816&7678 still untouched)" "String usage 41&161 (1932&28248 still untouched)"

end Trap

open Trap

def main (arguments : List String) : IO UInt32 := do
  let folder := (← referenceFolder arguments) / "metafont"
  let reference (name : String) := IO.FS.readBinFile (folder / name)
  let files ← IO.mkRef (Std.HashMap.ofList [("trap.mf", ← reference "trap.mf")])
  let file (name : String) := return (← files.get).getD name .empty
  let firstScreen ← runMetafont files ["", "\\input trap"]
  let firstLog ← file "trap.log"
  let screen ← runMetafont files [" &trap  trap "]
  let log ← file "trap.log"
  let gf ← file "trap.72270gf"
  let metrics := (Font.tfToPl (← file "trap.tfm")).pl.toUTF8
  if let _ :: output :: _ := arguments then
    let output : System.FilePath := output
    IO.FS.createDirAll output
    for (name, bytes) in [("trapin.fot", firstScreen), ("trapin.log", firstLog), ("trap.pl", metrics), ("trap.fot", screen)]
        ++ (← files.get).toList do
      IO.FS.writeBinFile (output / name) bytes
  runTests do
    compare "trapin.fot" firstScreen (← reference "trapin.fot") (firstChanges 67 75)
    compare "trapin.log" firstLog (← reference "trapin.log") (firstChanges 150 177)
    compare "trap.fot" screen (← reference "trap.fot") [lastUsage 39]
    compare "trap.log" log (← reference "trap.log") [
      usage 1825 "String usage 24&92 (859&11353 still untouched)" "String usage 24&92 (1975&31923 still untouched)",
      lastUsage 4235,
      usage 4251 " 68 strings out of 884" " 68 strings out of 2000",
      usage 4252 " 3752 string characters out of 11430" " 3752 string characters out of 32000"]
    compare "trap.pl" metrics (← reference "trap.pl")
    check "trap.72270gf is the same, byte for byte" (gf == (← reference "trap.72270gf"))
