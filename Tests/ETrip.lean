import Tests.TripSupport
import Tex.PdfTeX.Primitives

/-!
The e-TRIP test. The items are those of `etripman.tex`, which says how to run it and which differences are allowed.

Extended mode has pdfTeX's primitives and units too. The program calls itself Typeproof TeX there, but only in the log, because
these tests load the format after the greeting on the terminal.

    lake exe fetch-references                   downloads the test to `references`
    lake exe test-etrip [REFERENCES [OUTPUT]]   runs it, and writes what e-TeX produced to `OUTPUT`
-/

open Tests Trip

/-- How many control sequences there are if e-TeX has `count`. -/
def controlSequences (count : Nat) : String :=
  s!"{count + Tex.Engine.pdfTeXPrimitives.size} multiletter control sequences"

/-! ## The trip test in extended mode (item 4) -/

/-- A line that extended mode leaves out. -/
def missing (line : Nat) (text : String) : Change := ⟨line, [text], []⟩

/-- An hbox that extended mode shows as part of a display. -/
def displayed (line : Nat) (text : String) : Change := ⟨line, [text], [text ++ ", display"]⟩

/-- A number above 255 is a valid register, so `trip.tex` does not get the error that it wants. The format has the 38
words of that register, and 66 new control sequences. -/
def firstLogChanges : List Change := [
  ⟨1, ["This is TeX, Version 3.141592653 (INITEX)  4 JUL 1776 12:00", "**\\input trip"],
    ["This is Typeproof TeX, Version 3.141592653 (INITEX)  4 JUL 1776 12:00", "entering extended mode",
      "***\\input trip"]⟩,
  ⟨36, ["! Bad register code (256).",
    "l.29 ...{1} \\toksdef\\tokens=256 ",
    "                                \\show\\errorstopmode",
    "A register number must be between 0 and 255.",
    "I changed this one to zero.",
    ""], []⟩,
  ⟨452, ["471 memory locations dumped; current usage is 96&278", "341 multiletter control sequences"],
    ["509 memory locations dumped; current usage is 134&278", controlSequences 407]⟩]

def openGroups : List String := [
  "",
  "### semi simple group (level 1) entered at line 429 (begingroup)",
  "### bottom level"]

/-- An assignment that changes nothing is not saved, so the end of the group does not restore it. -/
def logChanges : List Change := [
  ⟨1, ["This is TeX, Version 3.141592653 (preloaded format=trip 1776.7.4)  4 JUL 1776 12:00", "** &trip  trip",
      "(trip.tex ##"],
    ["This is Typeproof TeX, Version 3.141592653 (preloaded format=trip 1776.7.4)  4 JUL 1776 12:00",
      "entering extended mode", "**&trip \\toksdef\\tokens=0 \\input trip", " (trip.tex"]⟩,
  missing 1769 "{restoring \\fam=-1}",
  missing 1779 "{restoring \\displayindent=0.0pt}",
  missing 1833 "{restoring \\fam=-1}",
  displayed 2136 ".\\hbox(0.0+0.0)x0.0, shifted 50.0",
  displayed 2139 ".\\hbox(0.0+0.0)x0.0, shifted 100.0",
  displayed 2571 ".\\hbox(0.0+0.0)x15.0, glue set 0.1875, shifted 5.0",
  ⟨2652, ["cm, mm, dd, cc, bp, or sp; but yours is a new one!"],
    ["cm, mm, dd, cc, nd, nc, bp, or sp; but yours is a new one!"]⟩,
  missing 2836 "{restoring current font=\\ip}",
  missing 3224 "{restoring \\fam=-1}",
  displayed 3373 ".\\hbox(68.26251+98.15005)x19.0, glue set - 1.0, shifted 9.0",
  displayed 3558 ".\\hbox(20.5+50.80002)x8.27895, shifted 19.72105",
  missing 3767 "{restoring \\fam=-1}",
  missing 3840 "{restoring \\fam=-1}",
  displayed 3896 "..\\hbox(12.0+4.0)x8.1778",
  displayed 3918 "..\\hbox(0.0+13.00002)x-0.1778, glue set - 57.67767fil",
  displayed 3926 "....\\hbox(7.0+1.0)x5.0, shifted 47.5",
  missing 4012 "{restoring \\fam=-1}",
  displayed 4048 ".\\hbox(0.0+0.0)x1009.0, shifted 7227.0",
  displayed 4052 ".\\hbox(0.0+0.0)x-7127.0, shifted 7227.0",
  ⟨4846, ["I'll pretend you didn't say \\long or \\outer or \\global."],
    ["I'll pretend you didn't say \\long or \\outer or \\global or \\protected."]⟩,
  ⟨7294, [], openGroups⟩,
  ⟨7301, [" 372 multiletter control sequences out of 2100"], [s!" {controlSequences 438} out of 2100"]⟩,
  ⟨7304, [" 7i,7n,9p,113b,38s stack positions out of 200i,40n,60p,500b,600s"],
    [" 7i,7n,9p,136b,40s stack positions out of 200i,40n,60p,500b,600s"]⟩]

def screenChanges : List Change := [
  ⟨2, ["** &trip  trip ", "(trip.tex ##"],
    ["**&trip \\toksdef\\tokens=0 \\input trip", "entering extended mode", "## (trip.tex"]⟩,
  ⟨78, [], openGroups⟩]

/-! ## The test of e-TeX's own features (items 5 to 10) -/

/-- The reference files are those of TeX Live, from this moment. -/
def etripConfig : Tex.Engine.Config := { config with year := 2023, month := 1, day := 22, time := 11 * 60 + 25 }

/-- TeX Live has one more primitive, for SyncTeX, and gives the folder of each file that it opens. -/
def etripFirstLogChanges : List Change := [
  ⟨1, ["This is e-TeX, Version 3.141592653-2.6 (TeX Live 2023) (INITEX)  22 JAN 2023 11:25"],
    ["This is Typeproof TeX, Version 3.141592653 (INITEX)  22 JAN 2023 11:25"]⟩,
  ⟨4, ["(./etrip.tex"], ["(etrip.tex"]⟩,
  ⟨29, ["408 multiletter control sequences"], [controlSequences 407]⟩,
  ⟨36, ["Hyphenation trie of length 434 has 12 ops out of 35111"],
    ["Hyphenation trie of length 434 has 12 ops out of 500"]⟩]

/--
The nodes of TeX Live have an extra word for SyncTeX. Ours are as large as those of the first e-TeX, whose log from 2004
also has 50 and 51 here. The nodes of one word reach the same number, 308.

TeX Live counts a hyphenation exception once if it is given again, and `tex.web` counts both.
-/
def etripLogChanges : List Change := [
  ⟨1, ["This is e-TeX, Version 3.141592653-2.6 (TeX Live 2023) (preloaded format=etrip 2023.1.22)  22 JAN 2023 11:25"],
    ["This is Typeproof TeX, Version 3.141592653 (preloaded format=etrip 2023.1.22)  22 JAN 2023 11:25"]⟩,
  ⟨4, ["(./etrip.tex e-IniTeX: e-Trip format loaded."], ["(etrip.tex e-IniTeX: e-Trip format loaded."]⟩,
  ⟨692, ["Memory usage before: 52&185; after: 36&179; still untouched: 1671", "(./etrip.out) ( "],
    ["Memory usage before: 50&185; after: 36&179; still untouched: 672", "(etrip.out) ( "]⟩,
  ⟨785, ["                % end of outer \\scantokens) (./etrip.out"],
    ["                % end of outer \\scantokens) (etrip.out"]⟩,
  ⟨2718, ["Memory usage before: 53&323; after: 44&323; still untouched: 834"],
    ["Memory usage before: 51&323; after: 44&323; still untouched: 672"]⟩,
  ⟨2720, ["Memory usage before: 53&323; after: 44&323; still untouched: 834"],
    ["Memory usage before: 51&323; after: 44&323; still untouched: 672"]⟩,
  ⟨4419, [" 19 strings out of 1808", " 145 string characters out of 7702", " 3165 words of memory out of 3999",
      " 409 multiletter control sequences out of 15000+0"],
    [" 23 strings out of 1674", " 137 string characters out of 8367", " 2665 words of memory out of 3000",
      s!" {controlSequences 408} out of 2100"]⟩,
  ⟨4424, [" 10 hyphenation exceptions out of 659"], [" 11 hyphenation exceptions out of 307"]⟩]

def etripScreenChanges : List Change := [
  ⟨1, ["This is e-TeX, Version 3.141592653-2.6 (TeX Live 2023) (preloaded format=etex)", "**entering extended mode",
      "(./etrip.tex e-IniTeX: e-Trip format loaded."],
    ["This is TeX, Version 3.141592653 (INITEX)", "**&etrip etrip", "entering extended mode",
      "(etrip.tex e-IniTeX: e-Trip format loaded."]⟩]

def etripListingChanges : List Change := [
  ⟨1, ["This is DVItype, Version 3.6 (TeX Live 2023)"], ["This is DVItype, Version 3.6"]⟩]

def main (arguments : List String) : IO UInt32 := do
  let references ← referenceFolder arguments
  let (knuth, etrip) := (references / "knuth", references / "etrip")
  let compatible ← runTwice config knuth "trip" ["", "\\input trip"] [" &trip  trip "]
  let extended ← runTwice config knuth "trip" ["", "*\\input trip"] ["&trip \\toksdef\\tokens=0 \\input trip"]
  let results ← runTwice etripConfig etrip "etrip" ["*etrip"] ["&etrip etrip"]
  if let _ :: output :: _ := arguments then
    let output := System.FilePath.mk output
    compatible.write (output / "compatible") "trip"
    extended.write (output / "extended") "trip"
    results.write (output / "etrip") "etrip"
  let reference (name : String) := IO.FS.readBinFile (etrip / name)
  runTests do
    IO.println "The trip test in compatibility mode"
    compareTrip knuth compatible
    IO.println "The trip test in extended mode"
    compareTrip knuth extended firstLogChanges logChanges screenChanges
    IO.println "The test of e-TeX's own features"
    compare "etripin.log" results.firstLog (← reference "etripin.log") etripFirstLogChanges (strings := 1)
    compare "etrip.log" results.log (← reference "etrip.log") etripLogChanges
    compare "etrip.fot" results.screen (← reference "etrip.fot") etripScreenChanges
    compare "etrip.typ" results.listing (← reference "etrip.typ") etripListingChanges
    compare "etrip.out" (results.files.getD "etrip.out" .empty) (← reference "etrip.out")
