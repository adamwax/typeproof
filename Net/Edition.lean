import Collab.Message
import Net.Compiler

/-!
How long a PDF is up to date, and when the server makes the next one by itself. Nobody should have to ask for it, and nobody
who does ask should have to wait for others who don't.
-/

namespace Net

open Collab

/-- What a room knows about the PDF of a main file. Times are in milliseconds, as `IO.monoMsNow` tells them. -/
structure Edition where
  /-- Where the last compile has looked for files. Until there was one, that could be anywhere. -/
  sought : Option (Std.HashSet String) := none
  /-- The same for other documents that this one has labels from. -/
  soughtByOthers : Option (Std.HashSet String) := some ∅
  /-- When one of these files last changed. -/
  changed : Nat := 0
  /-- When the first of the changes was that are not in the PDF, if there are any. -/
  outdated : Option Nat := some 0
  /-- When the last compile ended, and how long it took. -/
  ended : Nat := 0
  time : Nat := 0
  /-- How long the last pass took that made a PDF. -/
  passTime : Nat := 0
  /-- What came of the last compile. It is `none` while there is a new one, or if that was not finished. -/
  outcome : Option ServerMessage := none
  /-- How many flaws the last compile has found, and how many people know of. -/
  flaws : Nat := 0
  known : Nat := 0
  /-- Since when each compile has found more flaws than people know of. -/
  worse : Option Nat := none
  /-- Whether the last compile was made from nothing but the text as it is. -/
  isAnew : Bool := false
  /-- Whether it lacked a package that could not be had. -/
  lacks : Bool := false
  /-- What not to try to get again until someone asks for a compile. -/
  missed : Packages.Missed := #[]
  /-- Whether the server had no room for the last one. -/
  lacksRoom : Bool := false

namespace Edition

/-- How long the text has to rest before it is compiled. The first of these does, unless the server is crowded. Then it is as
long as a pass takes, but no longer than the second. -/
def pauses : Nat × Nat := (1000, 5000)

/-- How long the text has to rest before people hear of new flaws. They may pause in the middle of a command. If LaTeX stumbles
over what one of them has typed, only that person has to rest for that long. Then everybody gets a PDF with the errors. -/
def calm : Nat := 3000

/-- How long changes and new flaws wait for such a rest. With several people at work, there may be none for a long time. -/
def patience : Nat := 10000

/-- How long changes wait while someone types on although LaTeX stumbles over that. It could leave out a whole chapter. But nobody
else sees what they type before there is a PDF with it. -/
def longPatience : Nat := 3 * patience

/-- What to know about the pages that take the place of some in the PDF while people type. -/
structure Pages where
  /-- When those have typed last over whose text LaTeX stumbles. -/
  halts : List Nat := []
  /-- Whether people see something there that no whole pass has had. -/
  hasNews : Bool := false
  /-- Whether someone sees no new ones before there is another PDF. -/
  isUrgent : Bool := false

/-- When to compile all of the text: after a pause, or if there is none for a long time. While LaTeX stumbles over some of it, no
pause is enough. Everything else is on the pages by then. -/
def whole? (edition : Edition) (isCrowded : Bool) (pages? : Option Pages := none) : Option Nat :=
  edition.outdated.map fun since =>
    let pause := if isCrowded then max pauses.1 (min pauses.2 edition.passTime) else pauses.1
    let limit := since + if pages?.isSome then longPatience else patience
    if pages?.all (·.halts.isEmpty) then min (edition.changed + pause) limit else limit

/-- When to compile, be it only what is on the pages and what those have typed who have rested. On a crowded server, that is
never more often than the last compile took, so that others have their share. If there was no room for that, it takes a while until
the next one tries again. -/
def due? (edition : Edition) (isCrowded : Bool) (pages? : Option Pages := none) : Option Nat := do
  let since ← edition.outdated
  let { halts, hasNews, isUrgent } := pages?.getD {}
  let news := if hasNews then [if isUrgent then 0 else max since edition.ended + patience] else []
  let first := (halts.map (· + calm) ++ news).foldl min (← edition.whole? isCrowded pages?)
  let pause := max (if isCrowded then edition.time else 0) (if edition.lacksRoom then patience else 0)
  return if pause == 0 then first else max first (edition.ended + pause)

/-- How long a compile may go on that lacks the latest changes. Something half-typed can keep TeX busy for minutes. -/
def limit (edition : Edition) : Nat := 3 * max pauses.2 edition.passTime

/-- What to tell someone who wants the PDF, if it is up to date. -/
def current? (edition : Edition) : Option ServerMessage :=
  if edition.outdated.isNone then edition.outcome else none

/-- Whether to start from nothing the next time. If someone asks for the same again, the errors may come from what an earlier
version has left behind, although each pass writes that anew. If there was no room, a part of that may be missing. A package may be
there for the asking now, but an engine that stays does not ask again. -/
def isDubious (edition : Edition) : Bool :=
  edition.lacks || edition.lacksRoom || !edition.isAnew && edition.current? matches some (.compiled false ..)

/-- Whether pages with some flaws can be shown to people who have not asked for them. New flaws may be there only because
someone is still at it. -/
def isGood (edition : Edition) (flaws : Nat) : Bool := flaws ≤ edition.known

/-- When to tell people what came of the last compile if they have not asked for it. -/
def told (edition : Edition) : Nat :=
  match edition.worse with
  | some since => min (edition.changed + calm) (since + patience)
  | none => edition.ended

/-- Takes in that people know what came of the last compile. -/
def tell (edition : Edition) : Edition := { edition with known := edition.flaws, worse := none }

/-- Whether LaTeX looks for a file itself, so it can be on pages. -/
def shows (edition : Edition) (path : String) : Bool := edition.sought.all (Tex.Project.isSought · path)

/-- Whether the file at a path of the project can matter to the PDF. -/
def isAbout (edition : Edition) (path : String) : Bool :=
  Compiler.isRead edition.sought path || edition.soughtByOthers.all (Tex.Project.isSought · path)

/-- Takes in that files at some paths of the project have changed. -/
def change (edition : Edition) (paths : List String) (now : Nat) : Edition :=
  if paths.any edition.isAbout then
    { edition with changed := now, outdated := edition.outdated <|> some now }
  else edition

/-- Takes in that a compile starts. If it does without some changes, `outdated` is when the first of those was. -/
def start (edition : Edition) (startsOver : Bool) (outdated : Option Nat := none) : Edition :=
  let isAnew := startsOver || edition.isAnew && edition.outdated.isNone
  { edition with outdated, outcome := none, isAnew }

/-- Takes in that a compile did not come to its end. -/
def abandon (edition : Edition) (now : Nat) : Edition :=
  { edition with outdated := edition.outdated <|> some now }

/-- Takes in what came of a compile, during which files at some paths have `changed`. `broken` is since when a page is missing. If
the compile `isAwaited`, whoever has made the errors has rested. -/
def finish (edition : Edition) (result : Compiler.Result) (outcome : ServerMessage) (changed : Array String)
    (now : Nat) (broken : Option Nat := none) (isAwaited : Bool := false) : Edition :=
  let { sought, soughtByOthers, lacks, missed, isSettled, isFull, flaws, time, .. } := result
  let edition := { edition with sought, soughtByOthers, lacks, missed }
  -- A file that was read for the first time may have changed meanwhile.
  let isCurrent := isSettled && !isFull && !changed.any edition.isAbout
  { edition with
    ended := now, time, flaws, lacksRoom := isFull
    passTime := if result.pdf.isSome then result.passTime else edition.passTime
    worse := if isAwaited || edition.isGood flaws then none else edition.worse <|> broken <|> some now
    outcome := if isSettled then some outcome else none
    outdated := if isCurrent then none else edition.outdated <|> some now }

end Edition

end Net
