import Net.Labels
import Tests.Server.Bench

/-! Tests of documents that refer to others of their project. -/

namespace Tests.Server

open Net
open System (FilePath)

/-- A document that looks for the labels of some others beside it and shows those of the supplement. -/
private def asking (others : List String := ["supplement"]) : List String :=
  [s!"put main.sought; {"; ".intercalate (others.map (s!"thesis/{·}.aux"))}", "show thesis/supplement.aux", "pdf main"]

private def supplement (labels : String := "labels") : String × List String :=
  ("supplement.tex", [r"\documentclass{article}", "put supplement.sought; thesis/supplement.tex; thesis/data.tex", "count-runs", s!"leave {labels}", "pdf other"])

/-- What stands after a line in the log, or nothing if it is not there. -/
private def after (line : String) (result : Compiler.Result) : Option String :=
  (result.log.splitOn "\n").findSome? fun found => (found.dropPrefix? s!"{line}: ").map (·.copy)

private def shown : Compiler.Result → Option String := after "show thesis/supplement.aux"

/-- A document that looks for the labels of the supplement in a folder that only its author has. -/
private def askingInBuild : List String :=
  ["put main.sought; thesis/build/supplement.aux", "show thesis/build/supplement.aux", "pdf main"]

private def warnings (result : Compiler.Result) : List String :=
  (result.log.splitOn "\n").filterMap fun line => (line.dropPrefix? "leantex Warning: ").map (·.copy)

private def _root_.Tests.Server.Bench.withFiles (bench : Bench) (files : List (String × List String)) : Bench :=
  { bench with others := files.toArray.map fun (name, lines) => { path := s!"thesis/{name}", content := .text ("\n".intercalate lines) } }

/-- How many passes each of the others has had that count them. -/
private def _root_.Tests.Server.Bench.runsOfOthers (bench : Bench) : IO (List String) := do
  let folder := bench.folder / "compile" / "others"
  unless ← folder.pathExists do return []
  let counts := (← folder.walkDir).filter (·.extension == some "dvi")
  counts.toList.mapM fun path => IO.FS.readFile path

private def checkLabels (bench : Bench) : Checks Unit := do
  let bench := bench.withFiles [supplement]
  let (result, _) ← bench.compile asking
  bench.checkEq "a document gets the labels of another one in the same compile" (shown result, result.isSettled) (some "labels", true)
  bench.checkEq "the PDF is its own" (← result.pdf.mapM fun path => (IO.FS.readFile path : IO String)) (some "%PDF-1.7 main\n%%EOF\n")
  let runs ← bench.runsOfOthers
  let (result, _) ← bench.compile (asking ++ ["say more"])
  bench.checkEq "if only its own text changes, the other one rests" (shown result, ← bench.runsOfOthers) (some "labels", runs)
  let (result, _) ← (bench.withFiles [supplement, ("notes.tex", ["new"])]).compile asking
  bench.checkEq "and so it does if a file changes that it does not read" (shown result, ← bench.runsOfOthers) (some "labels", runs)
  bench.checkEq "whoever looks after the PDF hears what the other one reads" (result.soughtByOthers.map (·.contains "thesis/data.tex")) (some true)
  let (_, _) ← (bench.withFiles [supplement, ("data.tex", ["new"])]).compile asking
  bench.check "it is compiled again if a file changes that it reads" ((← bench.runsOfOthers) != runs)
  let runs ← bench.runsOfOthers
  let next := bench.withFiles [supplement "others"]
  let (result, _) ← next.compile asking (need := return .thisPass)
  bench.checkEq "while someone goes on writing, the labels from before do" (shown result, result.isSettled, ← bench.runsOfOthers)
    (some "labels", false, runs)
  let (result, _) ← next.compile asking
  bench.checkEq "once the text rests, the new ones come" (shown result, result.isSettled) (some "others", true)
  for need in [Compiler.Need.everything, .thisPass] do
    let (result, _) ← bench.compile askingInBuild (need := return need)
    bench.checkEq "a document can look for the labels in a folder where its author has LaTeX write them"
      (after "show thesis/build/supplement.aux" result) (some "labels")
  let (result, _) ← bench.compile ["put main.sought; thesis/notes.tex", "pdf main"]
  bench.checkEq "nothing stays of another one that the document does not refer to any more"
    (result.soughtByOthers.map (·.toList), ← bench.runsOfOthers) (some [], [])

/-- Whether another document is compiled for one that asks for its labels, given some lines of both. -/
private def checkChoice (bench : Bench) : Checks Unit := do
  let start := r"\documentclass{article}"
  let choices : List (String × List String × List String × Bool) := [
    ("a file that is only looked for is another document, as with the macros on Overleaf's help page", ["say (supplement.tex)"], [start], true),
    ("one that the document reads is a part of it", ["say (./supplement.tex)"], [start], false),
    ("also if its name leads there from elsewhere", ["say (./parts/../supplement.tex)"], [start], false),
    ("a part that people compile by itself reads the start of the whole one",
      [r"\documentclass[supplement]{subfiles}", "say (./supplement.tex)"], [start], true),
    ("the class can be in a file that the other one reads", [], [r"\input{start}", r"\begin{document}"], true),
    ("a chapter is no document", [], [r"\chapter{One}", r"% \documentclass{book}"], false),
    ("what the document has written itself comes first", ["put supplement.aux; own"], [start], false),
    ("unless it asks for a file outside of its folder", ["put supplement.aux; own", "say ../thesis/supplement.aux"], [start], true)]
  for (name, own, other, isCompiled) in choices do
    bench.startOver
    let (_, _) ← (bench.withFiles [("supplement.tex", other ++ ["count-runs"])]).compile (own ++ asking)
    bench.checkEq name (!(← bench.runsOfOthers).isEmpty) isCompiled
  bench.startOver
  let nearer := ("build/supplement.tex", [r"\chapter{One}"])
  let (_, _) ← (bench.withFiles [("supplement.tex", [start, "count-runs"]), nearer]).compile askingInBuild
  bench.checkEq "a document further out is not meant if there is a file in that place" (← bench.runsOfOthers) []

private def checkRounds (bench : Bench) : Checks Unit := do
  let following (limit : Nat) : IO (Option String × Bool) := do
    bench.startOver
    let other := ("supplement.tex", [r"\documentclass{article}", "put supplement.sought; thesis/main.aux", s!"follow thesis/main.aux {limit}"])
    let line := s!"follow thesis/supplement.aux {limit}"
    let (result, _) ← (bench.withFiles [other]).compile ["put main.sought; thesis/supplement.aux", line, "pdf main"]
    return (after line result, result.isSettled)
  bench.checkEq "two documents that refer to each other take turns until nothing changes" (← following 4) (some "4", true)
  bench.checkEq "but not without end" (← following 1000) (some "7", true)

private def checkTroubles (bench : Bench) : Checks Unit := do
  let broken := ("supplement.tex", [r"\documentclass{article}", "fail"])
  let complaint := "thesis/supplement.tex has no labels for this document, because it does not compile. Make it the main file to see why."
  bench.startOver
  let (result, _) ← (bench.withFiles [broken]).compile asking
  bench.checkEq "if the other one does not compile, the log says so" (shown result, warnings result, result.succeeded) (some "?", [complaint], true)
  let (result, _) ← (bench.withFiles [broken, ("supplement.aux", ["finished"])]).compile asking
  bench.checkEq "unless the project has its labels" (shown result, warnings result) (some "finished", [])
  bench.startOver
  let hurried := (bench.withLimits { seconds := 1 }).withFiles [("endless.tex", [r"\documentclass{article}", "loop"]), supplement]
  let (result, _) ← hurried.compile (asking ["endless", "supplement"])
  bench.checkEq "one that never ends takes the time of the others" (shown result, warnings result)
    (some "?", ["There was no time left for thesis/supplement.tex, so what refers to it may be wrong. The next compile goes on with it."])
  let (result, _) ← hurried.compile (asking ["endless", "supplement"])
  bench.checkEq "but only once" (shown result) (some "labels")
  let names := (List.range 22).map (s!"other{·}")
  let many := bench.withFiles (names.map fun name => (s!"{name}.tex", [r"\documentclass{article}", "count-runs"]))
  let (result, _) ← many.compile (asking names)
  bench.checkEq "there is a limit to how many are compiled" ((warnings result).headD "", (← bench.runsOfOthers).length)
    ("This document refers to 22 others. This server compiles only 20 of them for it.", 20)

/-- Compiles with a stand-in for `leantex` that tries what the root file of each document says. -/
def referring : Checks Unit := Bench.using fun bench => do
  let engines ← Engines.new (budget := 1024 * 1024 * 1024)
  for (way, engines) in [("", none), ("with an engine that stays, ", some engines)] do
    let bench := { bench with way, compiler.engines := engines }
    bench.startOver
    checkLabels bench
    checkChoice bench
    checkRounds bench
    checkTroubles bench
  engines.dismissIn bench.folder

end Tests.Server
