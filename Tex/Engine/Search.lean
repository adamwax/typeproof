import Tex.Engine.Machine

/-!
# Looking for the pages with new text

When people type, they want to see the page with that text, and other pages only if it makes them different, too. Nobody can say from the
text alone which pages these are. But a page that is done has to leave what the next one goes on from. So the pages that people see are as
they should be once each goes on where the one before it ends.
-/

namespace Tex.Engine

/-! ## Places in files that change -/

/-- Whether there is the same left to do as in another pass, which can have read earlier versions of the files. -/
def Rest.isAs (rest earlier : Rest) (files : Std.HashMap String KnownFile) : Bool :=
  rest.look == earlier.look && (rest.files == earlier.files ||
    rest.files.size == earlier.files.size && (rest.files.zip earlier.files).all fun (now, before) =>
      now.path == before.path && files[now.path]?.any fun file => file.usedIn? before.version before.next now.version == some now.next)

/-- The same error with its place in the files as a quick pass sees them now, unless that has gone. -/
def ErrorNote.now? (error : ErrorNote) (files : Std.HashMap String KnownFile) : Option ErrorNote := do
  let some { path, version, next } := error.file? | return error
  let file ← files[path]?
  let { number, .. } := file.now true
  return { error with file? := some { path, version := number, next := ← file.usedIn? version next number } }

/-- Where a line starts that some page shows, in the version of its file that a quick pass sees now. -/
def PageLine.startNow (line : PageLine) (files : Std.HashMap String KnownFile) : Nat :=
  files[line.file]?.elim line.start fun file => file.byteIn line.version line.start (file.now true).number

/-- Whether a page shows something from a part of a file, given where that is now. -/
def PageNote.shows (note : PageNote) (files : Std.HashMap String KnownFile) (path : String) (start stop : Nat) : Bool := Id.run do
  let some file := files[path]? | return false
  let now := (file.now true).number
  -- Most lines are in the same version as the one before.
  let mut (version, first, last) := (now, start, stop)
  for line in note.lines do
    if line.file != path then continue
    if line.version != version then
      (version, first, last) := (line.version, file.byteIn now start line.version, file.byteIn now stop line.version)
    if first ≤ line.start && line.start < last then return true
  return false

/-! ## The pages that people see -/

/-- The pages that people see: those of the last whole PDF, or what has taken their places since. The times are always those of the whole pass. -/
structure Screen where
  pages : Array PageNote := #[]
  /-- What was left to do when the last page was done. -/
  ending : Rest := {}

namespace Screen

/-- What people see goes on from this after so many pages. -/
def next (screen : Screen) (count : Nat) : Rest := (screen.pages[count]?).elim screen.ending (·.before)

/-- Whether a page has to be made anew, because it does not go on where the page before it ends. There can be one more than people see. -/
def isOutdated (screen : Screen) (files : Std.HashMap String KnownFile) (number : Nat) : Bool :=
  (screen.pages[number - 1]?).any (·.isOutdated) ||
    number > 1 && (screen.pages[number - 2]?).any fun { after, .. } => !after.isAs (screen.next (number - 1)) files

/-- The first page from some number on that has to be made anew, apart from some others. -/
def outdated? (screen : Screen) (files : Std.HashMap String KnownFile) (start : Nat := 1) (except : Array Nat := #[]) : Option Nat := Id.run do
  for number in [start:screen.pages.size + 2] do
    if screen.isOutdated files number && !except.contains number then return some number
  return none

/-- How long the whole pass had worked when a page was done, or else its last one. -/
def timeOf (screen : Screen) (number : Nat) : Nat :=
  if number == 0 then 0 else ((screen.pages[number - 1]?).or screen.pages.back?).elim 0 (·.time)

/-- Puts a page into the place of the one with its number. -/
def put (screen : Screen) (number : Nat) (note : PageNote) : Screen :=
  let note := { note with time := screen.timeOf number }
  { screen with pages := if number ≤ screen.pages.size then screen.pages.set! (number - 1) note else screen.pages.push note }

/-- Notes that some pages have to be made anew, given what says so for the number and the note of each. -/
def outdate (screen : Screen) (isOutdated : Nat → PageNote → Bool) : Screen :=
  { screen with pages := screen.pages.mapIdx fun k note => if isOutdated (k + 1) note then { note with isOutdated := true } else note }

end Screen

/-! ## What is to be on them -/

/-- A line in which people have changed something, from its first byte up to that of the next line. -/
structure Target where
  /-- The path of the file. -/
  path : String
  start : Nat
  stop : Nat
deriving BEq, Inhabited

/-- Whether a job has read a line, given what it has done with files. -/
def Target.isRead (target : Target) (readings : Array Reading) : Bool :=
  readings.any fun { path, used, .. } => path == target.path && target.start < used

/-- A search for the page with a line. -/
structure Search where
  target : Target
  isOver : Bool := false
  /-- Whether the present pass has started before the line. If not, another one has to look for it. -/
  isAhead : Bool := false
  /-- How many pages are done since the present pass has read the line, if it has. -/
  pages? : Option Nat := none

/-- For how many pages people wait at most until the one with the line comes. -/
def longestSearch : Nat := 10

end Tex.Engine
