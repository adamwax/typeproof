import Net.Edition
import Tests.Server.Check

/-! Tests of when the server compiles by itself, and of when people hear what came of that. -/

namespace Tests.Server

open Net

/-- What a compile of `main.tex` has found, which reads `chapter.tex`, misses `later.tex`, and refers to a supplement. -/
private def finding (flaws : Nat := 0) (passTime : Nat := 100) (time : Nat := passTime) (isSettled := true) : Compiler.Result := {
  succeeded := flaws == 0, log := "", pdf := some "a.pdf", isSettled, flaws, passTime, time
  sought := some (.ofList ["main.tex", "chapter.tex", "later.tex"]), soughtByOthers := some (.ofList ["supplement.tex"]) }

private def outcome : Collab.ServerMessage := .compiled true "" none

/-- A compile of the text as it is, which ends at a certain time. -/
private def _root_.Net.Edition.compile (edition : Edition) (result : Compiler.Result) (ended : Nat) (changed : Array String := #[])
    (broken : Option Nat := none) : Edition :=
  (edition.start false).finish result outcome changed ended broken

/-- Changes of `main.tex` at some times. -/
private def _root_.Net.Edition.write (edition : Edition) (times : List Nat) : Edition :=
  times.foldl (·.change ["main.tex"] ·) edition

def editions : Checks Unit := do
  let made (result : Compiler.Result := finding) : Edition := (({} : Edition).compile result 10000).tell
  let steady (start stop : Nat) : List Nat := (List.range ((stop - start) / 500 + 1)).map (start + 500 * ·)
  let full := (made.write [20000]).compile .full 30000
  let due : List (String × Edition × Option Nat) := [
    ("a document that was never compiled is out of date", {}, some 1000),
    ("one that was is not", made, none),
    ("a change is compiled after a pause", made.write [20000], some 21000),
    ("however long a pass takes", (made (finding (passTime := 20000) (time := 60000))).write [20000], some 21000),
    ("the pause starts anew with each change", made.write [20000, 20500, 21000], some 22000),
    ("someone who never pauses has not to wait forever", made.write (steady 20000 40000), some 30000),
    ("a file that the document does not read does not matter", made.change ["notes.tex"] 20000, none),
    ("one that it has missed does", made.change ["Later.tex"] 20000, some 21000),
    ("so does a database, which LaTeX does not look for", made.change ["refs.bib"] 20000, some 21000),
    ("and a document that has labels for this one", made.change ["supplement.tex"] 20000, some 21000),
    ("a file that changed while it was read is compiled again", made.compile finding 30000 #["chapter.tex"], some 1000),
    ("a file that changed meanwhile and is not read is not", made.compile finding 30000 #["notes.tex"], none),
    ("passes that were left out follow in a pause", (made.write [20000]).compile (finding (isSettled := false)) 20500, some 21000),
    ("a compile that made way for another starts again after it", ((made.write [20000]).start false).abandon 21000, some 21000),
    ("without room on the disk, there is another try after a while", full, some 40000),
    ("which does not come sooner if someone types", full.write [31000], some 40000),
    ("nor later", full.write [39500], some 40000),
    ("once there is room, everything is as before", (full.compile finding 40000).write [41000], some 42000)]
  for (name, edition, expected) in due do checkEq name (edition.due? (isCrowded := false)) expected
  -- While people type, they see most of it on pages. The first time is when there is a PDF, and the second when it has all.
  let busy := made.write (steady 20000 60000)
  let part := ((made.write [20000]).start false (outdated := some 24000)).finish finding outcome #["main.tex"] 25000
  let withPages : List (String × Edition × Edition.Pages × Nat × Nat) := [
    ("with pages, too, there is a pause first", made.write [20000], {}, 21000, 21000),
    ("whoever has made errors has a longer one", made.write [20000], { halts := [20000] }, 23000, 50000),
    ("which does not start anew when someone else types", busy, { halts := [21000, 40000] }, 24000, 50000),
    ("whoever types on with errors has not to wait forever, either", busy, { halts := [60000] }, 50000, 50000),
    ("nobody waits for what has come at once with errors", busy, { halts := [0] }, 3000, 50000),
    ("while people type, the PDF keeps up with the pages", busy, { hasNews := true }, 30000, 50000),
    ("it has rested since the last one, not since what that lacks", part.write [60000], { hasNews := true }, 35000, 54000),
    ("if new pages do not fit into the PDF, there is no pause", busy, { hasNews := true, isUrgent := true }, 0, 50000),
    ("but not if they have nothing new", busy, { halts := [60000], isUrgent := true }, 50000, 50000)]
  for (name, edition, pages, due, whole) in withPages do
    checkEq name (edition.due? false (some pages), edition.whole? false (some pages)) (some due, some whole)
  checkEq "without changes, there is nothing to compile" (made.due? false (some { hasNews := true, isUrgent := true })) none

  let dueInCrowd : List (String × Edition × Option Nat) := [
    ("when others need the server, too, the pause is as long as a pass takes",
      (made (finding (passTime := 3000))).write [20000], some 23000),
    ("but not shorter than otherwise", made.write [20000], some 21000),
    ("and not longer than five seconds", (made (finding (passTime := 20000))).write [40000], some 45000),
    ("nothing is compiled more often than the last compile took",
      (made (finding (passTime := 3000) (time := 9000))).write [11000], some 19000),
    ("not even what a compile has left out", (made.write [20000]).compile (finding (isSettled := false)) 21000, some 21100)]
  for (name, edition, expected) in dueInCrowd do checkEq name (edition.due? (isCrowded := true)) expected
  checkEq "nor does it matter there what is on the pages"
    (((made (finding (passTime := 3000) (time := 9000))).write [11000]).due? (isCrowded := true)
      (some { halts := [11000], hasNews := true, isUrgent := true })) (some 19000)

  let told : List (String × Edition × Nat) := [
    ("good news is told at once", (made.write [20000]).compile finding 21100, 21100),
    ("new flaws wait until the text has rested", (made.write [20000]).compile (finding 1) 21100, 23000),
    ("so does word of a full disk", full.write [30500], 33500),
    ("flaws that people know do not", ((made (finding 1)).write [20000]).compile (finding 1) 21100, 21100),
    ("more of them do", ((made (finding 1)).write [20000]).compile (finding 2) 21100, 23000),
    ("flaws that pages have shown for a while are told at once",
      (made.write (steady 20000 50000)).compile (finding 1) 50100 (broken := some 21000), 31000),
    ("while someone goes on writing, they wait ten seconds",
      (((made.write [20000]).compile (finding 1) 21100).write (steady 21500 30500)).compile (finding 1) 31000, 31100),
    ("and no longer in all than that after they were found",
      ((((made.write [20000]).compile (finding 1) 21100).write [28000]).compile (finding 2) 29100).write [30500], 31100)]
  for (name, edition, expected) in told do checkEq name edition.told expected
  let awaited := ((made.write (steady 20000 23500)).start false).finish (finding 1) outcome #[] 23600 (isAwaited := true)
  checkEq "if whoever has made them has rested, they are told at once" (awaited.write [23700]).told 23600

  let failed (edition : Edition) : Edition :=
    (edition.start false).finish (finding 1) (.compiled false "" none) #[] 20000
  let dubious : List (String × Edition × Bool) := [
    ("a document with errors that someone compiles again starts from nothing", failed made, true),
    ("but not after a change", (failed made).write [21000], false),
    ("nor if it has just done so", failed ((failed made).start true), false),
    ("one for which there was no room does, whatever has changed", full.write [31000], true),
    ("one without errors does not", made, false),
    ("one that lacks a package does, because that may be there for the asking now", made { finding with lacks := true }, true),
    ("even after a change", (made { finding with lacks := true }).write [21000], true),
    ("but not once it has the package", (made { finding with lacks := true }).compile finding 21000, false)]
  for (name, edition, expected) in dubious do checkEq name edition.isDubious expected

end Tests.Server
