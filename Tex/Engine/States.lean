import Tex.Engine.Lines
import Tex.Engine.Search
import Tex.Machine.Past

/-!
# States to go back to

A process that stays keeps states of a job while it runs, and later goes on from one of them instead of from the start. Between two
commands, a job is no more than its memory, what is `Outside` of that, and what it has done with files.
-/

namespace Tex.Engine

/-- A part of `Outside` with what it was. -/
structure Kept (α : Type) where
  ref : IO.Ref α
  value : α

/-- What a state is there for. -/
inductive Role where
  /-- Other passes can go on from it. -/
  | shared
  /-- Its own pass goes on from it, and then nobody needs it any more. -/
  | own
  /-- Nobody goes back to it. It only stays because others have their differences from it. -/
  | over
deriving BEq

/-- What a job was at some time. -/
structure State where
  /-- The number of its memory in `Past`, or 0 if it had not started. -/
  number : Nat := 0
  outside : Outside Kept
  /-- Brings back everything else that is not in the memory. -/
  restore : BaseIO Unit
  dealings : Dealings := {}
  /-- How long the job had worked until then, in nanoseconds. -/
  time : Nat := 0
  role : Role := .shared
  /-- Whether later pages come after those that people see: it is from the last whole pass that has made a PDF, or from a quick one since. -/
  isSeen : Bool := false
  /-- Whether the whole pass that has started last has come by it. -/
  isCurrent : Bool := false
  /-- The number of the quick pass that it is from, or 0. -/
  quick : Nat := 0

/-- A place where people have changed something lately. -/
structure Spot where
  target : Target
  /-- How many bytes before the line a job was when it was between two commands for the last time before it read that. What it reads with
  one command, such as a display, can start long before the line. -/
  lead : Nat := 0
  /-- The same for the present pass, which may not have read the line yet. -/
  distance : Nat := lead
deriving Inhabited

/-- The states of a process. -/
structure States where
  past : Past
  knowledge : Knowledge
  /-- Returns what brings back everything that neither the memory nor `Outside` has. -/
  remember : BaseIO (BaseIO Unit)
  /-- How many bytes others have taken of the memory for the states. -/
  taken : BaseIO Nat
  /-- The pages that quick passes go on from. -/
  screen : IO.Ref Screen
  kept : IO.Ref (Array State)
  /-- How many quick passes there have been. -/
  quick : IO.Ref Nat
  /-- How long the job had worked when it last went on, and when that was. -/
  resumed : IO.Ref (Nat × Nat)
  /-- When the last state was kept or gone back to, and the line that came soon after it if people work there. -/
  latest : IO.Ref (Nat × Option Target)
  /-- Until when there are no more states, because there was no room for one. -/
  fullUntil : IO.Ref Nat
  spots : IO.Ref (Array Spot)

namespace State

/-- How many pages are done. -/
def pages (state : State) : Nat := state.outside.pageNotes.value.size

/-- Whether all files still have room for the places of their text. -/
private def hasRoom (state : State) (files : Std.HashMap String KnownFile) : Bool :=
  state.outside.sources.value.all fun { file, room, .. } => files[file]?.all fun file => (file.now true).bytes.size < room

/-- Whether the job has not come to a line yet. -/
def isBefore (state : State) (files : Std.HashMap String KnownFile) (target : Target) : Bool :=
  state.dealings.readings.all fun { path, version, used, .. } =>
    path != target.path || files[path]?.all fun file => file.byteIn version used (file.now true).number ≤ target.start

/-- Whether a quick pass can go on from a state, so that its pages go on from those on the screen. The last page before the state has to leave
what the one on the screen does, and what the job has read since then has to be as it is now. -/
def fits (state : State) (screen : Screen) (files : Std.HashMap String KnownFile) : Bool := Id.run do
  let { dealings := { readings, .. }, outside, .. } := state
  let last := outside.pageNotes.value.back?.elim {} (·.after)
  if state.pages > 0 && !(screen.pages[state.pages - 1]?).any (last.isAs ·.after files) then return false
  for h : k in [0:readings.size] do
    let { path, isByAuthor, version, used, .. } := readings[k]
    if !isByAuthor then continue
    let start := if k < last.readings then (last.files.find? (·.path == path)).elim used (·.next) else 0
    if !files[path]?.any fun file => file.isSame version used (file.now true) start then return false
  return state.hasRoom files

/-- How far the job has come: how many pages it has done, and how much of the files as they are now it has read. Of two states with the same,
the newer one is further. -/
private def progress (state : State) (files : Std.HashMap String KnownFile) : List Nat :=
  let used := state.dealings.readings.foldl (init := 0) fun sum { path, isByAuthor, version, used, .. } =>
    if isByAuthor then sum + files[path]?.elim used fun file => file.byteIn version used (file.now true).number else sum
  [state.pages, used, state.number]

/-- The state with the files as they are now. What a job reads from there on is what it finds in them. A quick pass can go on
although something has changed before that. Then text that was read earlier keeps its places, and what comes after has others. -/
private def renewed (state : State) (files : Std.HashMap String KnownFile) (isQuick : Bool) : State := Id.run do
  let { dealings, outside, .. } := state
  let isSame (file : KnownFile) (reading : Reading) : Bool := file.isSame reading.version reading.used (file.now isQuick)
  let mut sources := outside.sources.value.map fun source => Id.run do
    let some file := files[source.file]? | return source
    let now := file.now isQuick
    if source.version == now.number then return source
    let isUnchanged := dealings.readings.all fun reading => reading.path != source.file || isSame file reading
    return { source with
      version := now.number, lines := now.lines.get
      edits := if isUnchanged then source.edits else source.edits ++ file.editsBetween source.version now.number }
  let mut lists := #[]
  for list in [outside.inputFile.value, outside.readFile.value] do
    let mut texts := list
    for k in [0:list.size] do
      let text := list[k]!
      let some { path, version, isByAuthor, .. } := if text.reading == 0 then none else dealings.readings[text.reading - 1]? | continue
      let some file := files[path]? | continue
      if isQuick && !isByAuthor then continue
      let now := file.now isQuick
      let next := (file.usedNow? version text.next now).getD text.next
      let mut source := text.source
      if source != 0 && source != ownSource then
        let old := sources[countUpTo sources (·.first) source.position - 1]!
        if !old.edits.isEmpty then
          match sources.find? fun new => new.file == path && new.version == now.number && new.edits.isEmpty with
          | some new => source := new.start
          | none =>
            let new := { old with first := firstFreePlace sources, room := roomFor now.bytes, edits := #[] }
            sources := sources.push new
            source := new.start
      texts := texts.set! k { text with bytes := now.bytes, start := text.start + next - text.next, next, source }
    lists := lists.push texts
  let readings := dealings.readings.map fun reading => match files[reading.path]? with
    | none => reading
    | some file =>
      if isQuick && !reading.isByAuthor then reading
      else { reading with
        version := (file.now isQuick).number, used := (file.usedNow? reading.version reading.used (file.now isQuick)).getD reading.used
        isOutdated := reading.isOutdated || !isSame file reading }
  return { state with
    dealings := { dealings with readings }
    outside := { outside with
      sources := { outside.sources with value := sources }
      inputFile := { outside.inputFile with value := lists[0]! }
      readFile := { outside.readFile with value := lists[1]! } } }

end State

namespace States

/-- Has no states yet. What is different between those to come can take `limit` MB apart from what is `taken`, for a memory with so many
cells. -/
def new (knowledge : Knowledge) (remember : BaseIO (BaseIO Unit)) (cells : UInt32) (limit : Nat) (taken : BaseIO Nat) : IO States := do
  return {
    past := ← Past.new cells (256 * limit), knowledge, remember, taken, screen := ← IO.mkRef {}, kept := ← IO.mkRef #[], quick := ← IO.mkRef 0
    resumed := ← IO.mkRef (0, ← IO.monoNanosNow), latest := ← IO.mkRef (0, none), fullUntil := ← IO.mkRef 0
    spots := ← IO.mkRef #[] }

variable (states : States)

/-- How long the job has worked, in nanoseconds. -/
def time : BaseIO Nat := do
  let (before, since) ← states.resumed.get
  return before + ((← IO.monoNanosNow) - since)

/-- Does something whose time does not count. -/
def pause {α : Type} (action : BaseIO α) : BaseIO α := do
  let time ← states.time
  let result ← action
  states.resumed.set (time, ← IO.monoNanosNow)
  return result

def forget (number : Nat) : BaseIO Unit := do
  states.past.drop number
  states.kept.modify (·.filter (·.number != number))

/-- Makes sure that nobody goes back to some of the states, and forgets those that no other one needs. -/
private def giveUp (isUseless : State → Bool) : BaseIO Unit := do
  states.kept.modify (·.map fun state => if state.role == .shared && isUseless state then { state with role := .over } else state)
  for { number, role, .. } in ← states.kept.get do
    if role == .over then if ← states.past.isFree number then states.forget number

/-- Forgets the state that is least useful, which is one in between two others that are close. The first one stays, and so do those
right before a place where someone works. Returns whether there was one to forget. -/
private def makeRoom : BaseIO Bool := do
  let shared := (← states.kept.get).filter (·.role == .shared) |>.qsort (·.time < ·.time)
  let files ← states.knowledge.files.get
  let screen ← states.screen.get
  let spots ← states.spots.get
  -- How useful each is to the passes that can come by it, which are quick ones or whole ones or both.
  let mut uses : Std.HashMap Nat Nat := {}
  for isOnWay in [fun state => state.isSeen && state.fits screen files, State.isCurrent] do
    let way := shared.filter isOnWay
    let needed := spots.filterMap fun { target, .. } => (way.filter (·.isBefore files target)).back?.map (·.number)
    let mut before := 0
    for h : k in [0:way.size] do
      let { number, time, .. } := way[k]
      let gap := (way[k + 1]?.elim (2 * time) (·.time)) - before
      before := time
      uses := uses.insert number (max (uses.getD number 0) (if k == 0 || needed.contains number then 1000 * gap else gap))
  let mut least? : Option (Nat × Nat) := none
  for { number, .. } in shared[1:] do
    if (← states.past.isPresent number) || !(← states.past.isFree number) then continue
    let use := uses.getD number 0
    if least?.all (use < ·.1) then least? := some (use, number)
  let some (_, number) := least? | return false
  states.forget number
  return true

/-- What the job has done with files up to now. -/
def dealingsNow (env : @& Env) : BaseIO Dealings := do
  let files := (← env.inputFile.get) ++ (← env.readFile.get)
  return files.foldl (init := ← states.knowledge.dealings.get) fun dealings { reading, next, .. } =>
    if reading > 0 then dealings.use reading next else dealings

/-- What the job is now, for the number of a state. -/
private def describe (env : @& Env) (number : Nat) (role : Role) : BaseIO State := do
  let restore ← states.remember
  let restoreFonts ← (← env.xeTeX.get).library?.elim (return (return)) (·.remember)
  let isQuick ← states.knowledge.isQuick.get
  return {
    number, role, isSeen := isQuick, isCurrent := !isQuick, quick := ← if isQuick then states.quick.get else pure 0
    outside := ← env.toOutside.traverse fun ref => return { ref, value := ← ref.get }
    restore := do restore; restoreFonts
    dealings := ← states.dealingsNow env, time := ← states.time }

/-- The state of a job that has not started. It is not kept with the others. -/
def start (env : @& Env) : BaseIO State := return { ← states.describe env 0 .own with time := 0 }

/-- Keeps what the job is now, and returns that, if there is room for it. -/
def keep (memory : @& Memory) (env : @& Env) (role : Role) : BaseIO (Option State) := do
  let began ← IO.monoNanosNow
  if began < (← states.fullUntil.get) then return none
  let changes ← states.past.changes memory
  while !(← states.past.hasRoom changes (← states.taken)) do unless ← states.makeRoom do
    -- To go through the whole memory takes a while, so a pass must not do that again and again for nothing.
    let now ← IO.monoNanosNow
    states.fullUntil.set (now + 50 * (now - began))
    return none
  let state ← states.describe env (← states.past.keep memory changes) role
  states.kept.modify (·.push state)
  return state

/-- The line that the job is about to read soon from its files, if people work there. A state right before it is what helps a quick pass
most. -/
private def ahead? (files : Array TextFile) : BaseIO (Option Target) := do
  let { readings, .. } ← states.knowledge.dealings.get
  let mut spots ← states.spots.get
  let mut ahead? := none
  for { reading, next, .. } in files do
    let some { path, .. } := if reading == 0 then none else readings[reading - 1]? | continue
    for k in [0:spots.size] do
      let { target, lead, distance } := spots[k]!
      if target.path != path then continue
      if target.start < next then spots := spots.set! k { target, lead := distance }
      else
        let distance := target.start - next
        spots := spots.set! k { target, lead, distance }
        if distance ≤ 2 * lead + 400 then ahead? := some target
  states.spots.set spots
  return ahead?

/-- Keeps a state right before each line where people work, others now and then, and one soon after the start of a whole pass. -/
def keepIfDue (memory : @& Memory) (env : @& Env) : BaseIO Unit := do
  let (time, last?) ← states.latest.get
  let ahead? ← states.ahead? (← env.inputFile.get)
  let isFirst := !(← states.knowledge.isQuick.get) && (← states.kept.get).all (!·.isCurrent)
  let isLate := time + 100000000 ≤ (← IO.monoNanosNow)
  if isFirst || isLate || ahead?.isSome && ahead? != last? then
    discard <| states.keep memory env .shared
    states.latest.set (← IO.monoNanosNow, ahead?)

/-- Keeps a state right here, unless the last one is from only a moment ago. -/
def keepHere (memory : @& Memory) (env : @& Env) : BaseIO Unit := do
  let (time, last?) ← states.latest.get
  let now ← IO.monoNanosNow
  if now < time + 20000000 then return
  discard <| states.keep memory env .shared
  states.latest.set (now, last?)

/-- Makes the job what it was in a state. With `isQuick`, it reads the files as a quick or a whole pass finds them now. -/
def goBack (memory : @& Memory) (state : State) (isQuick? : Option Bool) : BaseIO Unit := do
  let files ← states.knowledge.files.get
  let { number, outside, restore, dealings, time, .. } := isQuick?.elim state (state.renewed files)
  if number == 0 then states.past.clear memory else states.past.goBack memory number
  memory.setHalted 0
  discard <| outside.traverse (g := fun _ => Unit) fun { ref, value } => ref.set value
  restore
  states.knowledge.dealings.set dealings
  let now ← IO.monoNanosNow
  states.resumed.set (time, now)
  states.spots.modify (·.map fun { target, lead, .. } => { target, lead })
  states.latest.set (now, ← states.ahead? outside.inputFile.value)

/-! ## Which states count -/

/-- Whether a whole pass that starts now would come to a state. -/
def isExact (state : State) : IO Bool := do states.knowledge.isExact state.dealings (← states.knowledge.answers)

/-- Finds the last state that a whole pass would come to with the files as they are now, which is where the next one starts. Without
one, it starts anew. The pages that people see stay the same until it is done, so quick passes still need the states of those. -/
def startWhole : IO (Option State) := do
  let answers ← states.knowledge.answers
  let exact ← (← states.kept.get).filterM fun { role, dealings, .. } =>
    if role == .shared then states.knowledge.isExact dealings answers else return false
  states.kept.modify (·.map fun state => { state with isCurrent := exact.any (·.number == state.number) })
  states.giveUp fun { isSeen, isCurrent, .. } => !isSeen && !isCurrent
  return exact.foldl (init := none) fun last? state => if last?.any fun last => state.time < last.time then last? else some state

/-- Notes that people see the pages of the whole pass that has started last. -/
def showWhole : BaseIO Unit := do
  states.giveUp (!·.isCurrent)
  states.kept.modify (·.map ({ · with isSeen := true }))

/-! ## Quick passes -/

/-- Starts a quick pass, and returns its number. -/
def startQuick : BaseIO Nat := states.quick.modifyGet fun quick => (quick + 1, quick + 1)

/-- The last state from which a quick pass can go on, among those that come before something. -/
def nearest? (isBefore : State → Bool) : BaseIO (Option State) := do
  let files ← states.knowledge.files.get
  let screen ← states.screen.get
  let useful := (← states.kept.get).filter fun state =>
    state.role == .shared && state.isSeen && isBefore state && state.fits screen files
  let last? := (useful.map fun state => (state.progress files, state)).foldl (init := none) fun last? (progress, state) =>
    if last?.any fun (last, _) => progress < last then last? else some (progress, state)
  return last?.map (·.2)

/-- Notes that macros can still have the old text of a line, up to a page. Only states of the present pass have the new one. -/
def giveUpOld (target : Target) (number : Nat) : BaseIO Unit := do
  let files ← states.knowledge.files.get
  let quick ← states.quick.get
  states.giveUp fun state => state.quick != quick && state.pages < number && !state.isBefore files target

/-- Gives up what no pass would go on from. -/
def tidy : BaseIO Unit := do
  let files ← states.knowledge.files.get
  let screen ← states.screen.get
  states.giveUp fun state => !state.isCurrent && !(state.isSeen && state.fits screen files)

/-- Forgets all states. -/
def clear : BaseIO Unit := do
  for { number, .. } in ← states.kept.get do states.forget number

end States

end Tex.Engine
