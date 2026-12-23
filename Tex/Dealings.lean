import Std.Data.HashMap
import Std.Time
import Tex.XeTeX.Encodings

/-!
# What a job has to do with files

A process that stays goes back to a state of an earlier pass and goes on from there. That is only right if a job would come to
this state with the files as they are now, too. So it notes all that the job wants to know about files, and later looks whether
the answers are still the same. What the job writes stays in memory, so that going back undoes that as well.
-/

namespace Tex

open System (FilePath)

/-! ## Files that change -/

/-- What a file is at some time. -/
structure Version where
  bytes : ByteArray
  /-- How many edits there had been before, since the process first read the file. -/
  number : Nat := 0
  /-- Where its lines start, and the first place after it. -/
  lines : Thunk (Array Nat) := .mk fun _ => (XeTex.lineStarts bytes).push (bytes.size + 1)

/-- What is different in the next version of a file: the bytes from `start` to `stop` have made way for others, which go up to
`newStop`. -/
structure Edit where
  start : Nat
  stop : Nat
  newStop : Nat

/-- How many bytes two files have in common after the position `a` of one and `b` of the other, or right before these. At most `limit` of
them count. It compares `step` bytes at once as long as they are the same. -/
private partial def common (one other : ByteArray) (a b limit : Nat) (isBefore : Bool := false) (step : Nat := 4096) (k : Nat := 0) : Nat :=
  let next (bytes : ByteArray) (position : Nat) :=
    if isBefore then bytes.extract (position - k - step) (position - k) else bytes.extract (position + k) (position + k + step)
  if k + step ≤ limit && next one a == next other b then common one other a b limit isBefore step (k + step)
  else if step > 1 then common one other a b limit isBefore (step / 64) k
  else k

/-- Where the next lines start after the start of one, with that. The end of the file counts as such a place, too. -/
private def nextLines (bytes : ByteArray) (start : Nat) : Array Nat := Id.run do
  let mut starts := #[start]
  for k in [start + 1:bytes.size + 1] do
    if bytes[k - 1]! == '\n'.toUInt8 || k == bytes.size then starts := starts.push k
    if starts.size > 64 then break
  return starts

/-- From where on two files go on with the same text again, given some lines of both. It takes as few of these as it can. -/
private def nextSame (old new : ByteArray) (oldLines newLines : Array Nat) : Nat × Nat := Id.run do
  let goOnAlike (a b : Nat) : Bool :=
    let same := common old new a b (min 64 (min (old.size - a) (new.size - b)))
    same == 64 || a + same == old.size && b + same == new.size
  for most in [1:max oldLines.size newLines.size] do
    for fewer in [0:most + 1] do
      for (j, k) in [(most - fewer, most), (most, most - fewer)] do
        if let (some a, some b) := (oldLines[j]?, newLines[k]?) then if goOnAlike a b then return (a, b)
  return (old.size, new.size)

namespace Edit

/-- What leads back from the next version. -/
def inverse (edit : Edit) : Edit := { edit with stop := edit.newStop, newStop := edit.stop }

/-- What has to change in a file to make another one of it, from its start to its end. Several people can have typed at once. Each edit leads
to a version of its own, although nobody has seen those in between. -/
partial def between (old new : ByteArray) (a b : Nat := 0) (edits : Array Edit := #[]) : Array Edit := Id.run do
  let same := common old new a b (min (old.size - a) (new.size - b))
  let a := a + same
  let b := b + same
  if a == old.size && b == new.size then return edits
  let mut lineStart := a
  while lineStart > 0 && old[lineStart - 1]! != '\n'.toUInt8 && a - lineStart < b do lineStart := lineStart - 1
  let (nextA, nextB) := if edits.size < 64 then nextSame old new (nextLines old lineStart) (nextLines new (b - (a - lineStart))) else (old.size, new.size)
  -- The next line can be one that starts before this difference.
  let back := max (a - nextA) (b - nextB)
  let start := b - back
  let rest := common old new nextA nextB (min (nextA - (a - back)) (nextB - start)) (isBefore := true)
  between old new nextA nextB (edits.push { start, stop := start + (nextA - rest) - (a - back), newStop := nextB - rest })

end Edit

/-- A file of the project, with all that has happened to it since the process first read it. -/
structure KnownFile where
  /-- What it is in its folder. -/
  saved : Version
  /-- When that was written. There is no time if it was so shortly before that the file can have changed again without another
  one. -/
  time? : Option IO.FS.SystemTime := none
  /-- The version that came last, and whether that is what people have typed since the folder was brought up to date. -/
  latest : Version := saved
  isTyped : Bool := false
  /-- What is different in each version after the first one. -/
  edits : Array Edit := #[]

namespace KnownFile

/-- What the file is for a pass. Only a quick one sees what people have typed. -/
def now (file : KnownFile) (isQuick : Bool) : Version :=
  if isQuick && file.isTyped then file.latest else file.saved

/-- The version that has these bytes. -/
private def withBytes (file : KnownFile) (bytes : ByteArray) : KnownFile × Version :=
  if bytes == file.saved.bytes then (file, file.saved)
  else if bytes == file.latest.bytes then (file, file.latest)
  else
    let edits := file.edits ++ Edit.between file.latest.bytes bytes
    let latest := { bytes, number := edits.size }
    ({ file with latest, edits }, latest)

/-- Looks at a file, for the first time or again. There is none if it cannot be read. -/
private def look (known? : Option KnownFile) (path : String) : IO (Option KnownFile) := do
  let time? := (← (FilePath.mk path).metadata.toBaseIO).toOption.map (·.modified)
  if let some known := known? then if time?.isSome && known.time? == time? then return known
  let some bytes := (← (IO.FS.readBinFile path).toBaseIO).toOption | return none
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  let time? := time?.filter fun { sec, .. } => sec + 2 ≤ now
  let some known := known? | return some { saved := { bytes }, time? }
  let (file, saved) := known.withBytes bytes
  return some { file with saved, time? }

/-- What has to change in a version to make another one of it. -/
def editsBetween (file : KnownFile) (version now : Nat) : Array Edit :=
  if version ≤ now then file.edits.extract version now else (file.edits.extract now version).reverse.map (·.inverse)

/-- Where a byte of one version is in another one. If it is not there, that is where others have taken its place. -/
def byteIn (file : KnownFile) (version position other : Nat) : Nat :=
  if version == other then position else
    (file.editsBetween version other).foldl (init := position) fun position { start, stop, newStop } =>
      if position < start then position else if stop ≤ position then position + newStop - stop else start

/-- Where a job that has used so many bytes of one version goes on in another one. What is new right there is still to come. Nobody can
say that if it is in the middle of something that has changed. -/
def usedIn? (file : KnownFile) (version used other : Nat) : Option Nat :=
  if version == other then some used else
    (file.editsBetween version other).foldlM (init := used) fun used { start, stop, newStop } =>
      if used ≤ start then some used else if stop ≤ used then some (used + newStop - stop) else none

/-- The same for the present version, in which a line has to start there. -/
def usedNow? (file : KnownFile) (version used : Nat) (now : Version) : Option Nat := do
  if version == now.number then return used
  let used ← file.usedIn? version used now.number
  guard (used == 0 || now.bytes.size ≤ used || now.bytes[used - 1]? == some '\n'.toUInt8)
  return used

/-- Whether a job would have read the same up to there, or from some place on up to there. What is new right at that place counts, too. -/
def isSame (file : KnownFile) (version used : Nat) (now : Version) (start : Nat := 0) : Bool :=
  (file.usedNow? version used now).isSome && Id.run do
    let mut (start, used) := (start, used)
    for edit in file.editsBetween version now.number do
      if used ≤ edit.start then continue
      if start < edit.stop || start ≤ edit.start then return false
      (start, used) := (start + edit.newStop - edit.stop, used + edit.newStop - edit.stop)
    return true

end KnownFile

/-! ## What a job does with them -/

/-- Where a job has found a file. -/
inductive Location where
  | at (path : String)
  /-- Nowhere. A quick pass does not ask for files, and a whole one can end before there is an answer. Then nobody knows whether another
  one would have found it. -/
  | missing (isCertain : Bool)
  /-- The job has written or deleted it itself, so that does not depend on what is in the folders. -/
  | own
deriving BEq

/-- A file of the project that a job has read. -/
structure Reading where
  path : String
  /-- Whether people have written it, and not a program. Only these files matter to a quick pass, and not even they do if it was another
  program that has read them. -/
  isByAuthor : Bool
  /-- The number of its version. -/
  version : Nat
  /-- How many bytes the job has used. One more than there are stands for the end of the file. -/
  used : Nat
  /-- Whether a quick pass went on although something had changed before that. -/
  isOutdated : Bool := false
deriving Inhabited

/-- What a job has done with files so far. -/
structure Dealings where
  /-- Where it has found the files that it has looked for, by their names. -/
  places : Std.HashMap String Location := {}
  /-- The endings of names for which it has asked what files the project has. -/
  endings : List String := []
  readings : Array Reading := #[]
  /-- The number of the last reading if the last file is from the project, or else 0. -/
  latest : Nat := 0
  /-- Whether each file that was missing would have been missing to a whole pass, too. -/
  isCertain : Bool := true
  /-- What else it has asked, with the answers. -/
  answers : Std.HashMap String String := {}
  /-- What it has written, by the paths. `none` stands for a file that it has deleted. Without a process that stays, this only
  has the paths. -/
  written : Std.HashMap String (Option ByteArray) := {}
  /-- The names of these files, by the key that similar names have in common. -/
  names : Std.HashMap String (List String) := {}

/-- Notes how many bytes of a file the job has used, given the number of its reading. -/
def Dealings.use (dealings : Dealings) (reading used : Nat) : Dealings :=
  { dealings with readings := dealings.readings.modify (reading - 1) fun reading => { reading with used := max reading.used used } }

/-- What a process knows about files. -/
structure Knowledge where
  /-- Whether the process stays after a pass. Then it only reads the folders. -/
  stays : Bool
  /-- Whether the present pass is a quick one. -/
  isQuick : IO.Ref Bool
  dealings : IO.Ref Dealings
  /-- The files of the project that a job has read, by their paths. -/
  files : IO.Ref (Std.HashMap String KnownFile)
  /-- How to find the answers to what jobs have asked. -/
  questions : IO.Ref (Std.HashMap String (IO String))
  /-- Where names led when a job first looked for them, and where they lead now if that is somewhere else. -/
  places : IO.Ref (Std.HashMap String Location)
  moved : IO.Ref (Std.HashMap String Location)

namespace Knowledge

def new (stays : Bool) : BaseIO Knowledge := return {
  stays, isQuick := ← IO.mkRef false, dealings := ← IO.mkRef {}, files := ← IO.mkRef {}, questions := ← IO.mkRef {}
  places := ← IO.mkRef {}, moved := ← IO.mkRef {} }

variable (knowledge : Knowledge)

/-- Notes where the job has found a file. -/
def notePlace (name : String) (place : Location) : BaseIO Unit := do
  knowledge.dealings.modify fun dealings => { dealings with
    places := dealings.places.insertIfNew name place, isCertain := dealings.isCertain && place != .missing false }
  if knowledge.stays then knowledge.places.modify (·.insertIfNew name place)

/-- Notes that the job looks at all files of the project whose names have one of these endings. -/
def noteEndings (endings : List String) : BaseIO Unit :=
  knowledge.dealings.modify fun dealings => { dealings with endings := (dealings.endings ++ endings).eraseDups }

/-- Reads a file of the project, if there is one at the path. -/
def read (path : String) (isByAuthor : Bool) : IO (Option ByteArray) := do
  let isQuick ← knowledge.isQuick.get
  let some file ← KnownFile.look (← knowledge.files.get)[path]? path | return none
  knowledge.files.modify (·.insert path file)
  let { bytes, number, .. } := file.now isQuick
  knowledge.dealings.modify fun dealings => { dealings with
    readings := dealings.readings.push { path, isByAuthor, version := number, used := bytes.size + 1 }
    latest := dealings.readings.size + 1 }
  return bytes

/-- Notes that the last file which the job has read is not from the project. -/
def noteOther : BaseIO Unit := knowledge.dealings.modify ({ · with latest := 0 })

/-- Runs another program that the job needs for a whole pass, but not for a quick one. -/
def apart {α : Type} (program : IO α) : IO α := do
  let count := (← knowledge.dealings.get).readings.size
  try program
  finally knowledge.dealings.modify fun dealings => { dealings with
    readings := dealings.readings.mapIdx fun k reading => { reading with isByAuthor := reading.isByAuthor && k < count } }

/-- Answers a question of the job. The same question always has the same text. -/
def answer {α : Type} (question : String) (describe : α → String) (find : IO α) : IO α := do
  let answer ← find
  if knowledge.stays then
    knowledge.questions.modify (·.insert question (describe <$> find))
    knowledge.dealings.modify fun dealings => { dealings with answers := dealings.answers.insertIfNew question (describe answer) }
  return answer

/-- Notes that the job reads a file line by line, and has used `used` bytes so far. -/
def start (reading used : Nat) : BaseIO Unit :=
  knowledge.dealings.modify fun dealings => { dealings with readings := dealings.readings.modify (reading - 1) ({ · with used }) }

def use (reading used : Nat) : BaseIO Unit := knowledge.dealings.modify (·.use reading used)

/-! ## Whether that would still be so -/

/-- Takes what people have typed into a file. -/
def type (path : String) (bytes : ByteArray) : IO Unit := do
  let known? ← match (← knowledge.files.get)[path]? with
    | some known => pure (some known)
    | none => KnownFile.look none path
  let (file, version) := (known?.getD { saved := { bytes := .empty } }).withBytes bytes
  knowledge.files.modify (·.insert path { file with isTyped := version.number != file.saved.number })

/-- Looks at all files again, and forgets what people have typed, because the folder has it by now. -/
def lookAgain : IO Unit := do
  for (path, known) in ← knowledge.files.get do
    let file := (← KnownFile.look known path).getD { known with time? := none }
    knowledge.files.modify (·.insert path { file with isTyped := false })

/-- The present answers to everything that jobs have asked. -/
def answers : IO (Std.HashMap String String) := do
  (← knowledge.questions.get).foldM (init := {}) fun answers question find => return answers.insert question ((← find.toBaseIO).toOption.getD "")

/-- Whether a whole pass that starts now would come to a state, given what its job had done with files until then. -/
def isExact (dealings : Dealings) (answers : Std.HashMap String String) : BaseIO Bool := do
  let files ← knowledge.files.get
  let moved ← knowledge.moved.get
  return dealings.isCertain
    && dealings.readings.all (fun { path, version, used, isOutdated, .. } =>
      !isOutdated && files[path]?.any fun file => file.isSame version used (file.now false))
    && dealings.answers.all (fun question answer => answers[question]? == some answer)
    && moved.all fun name place => dealings.places[name]?.all fun before => before == .own || before == place

end Knowledge

end Tex
