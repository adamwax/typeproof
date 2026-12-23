import Tex.Desk
import Tex.Engine.Run
import Tex.Engine.States
import Tex.Project

/-!
# Pages for people who type

A process that stays gets an order with each letter, and shows the page with that letter at once. To do so, it goes on from a state right before
the line. Once each line has its page, the next order can come. Other pages can have different text by then, because some has moved on to them or
away from them. These are made as long as there is nothing better to do.
-/

namespace Tex

open Engine (Config Env ErrorNote Job PageNote Search Spot State States Target)

/-- Why a pass has ended before the document. -/
inductive Interruption where
  /-- Nobody wants it any more. -/
  | dropped
  /-- It took too long. -/
  | late

/-- A whole pass. -/
structure Pass where
  /-- The number of the order for it. -/
  id : Nat := 0
  isUnderWay : Bool := false
  /-- How long the job had worked when this pass went on with it, by `States.time`. -/
  start : Nat := 0
  /-- When its time is over, by `States.time`. There is no such time if it may take as long as it likes. -/
  deadline? : Option Nat := none
  interruption? : Option Interruption := none
  /-- Whether it waits for a file, so that nothing else holds it up. -/
  isWaiting : Bool := false
  /-- Whether people can see its pages before it is done, because they have not typed anything since, and it has no new errors. -/
  isShown : Bool := true
  /-- How long it has taken to show them, in nanoseconds. -/
  timeToShow : Nat := 0

/-- An order for pages, and the quick pass that looks for them. -/
structure Quick where
  /-- The number of the order, when it began, and until when it may take, by the clock. -/
  id : Nat := 0
  began : Nat := 0
  limit : Nat := 0
  /-- What people wait for, the latest change first. -/
  searches : Array Search := #[]
  /-- Whether nobody waits any more. From then on, the passes are for all other pages that have to be made anew. -/
  isFree : Bool := false
  /-- Until when these have their turn even if there is another order for pages. -/
  share : Nat := 0
  /-- Whether nothing more comes. -/
  isReady : Bool := true
  /-- The numbers of the pass and of the state that it has gone on from, and until when it may take. -/
  pass : Nat := 0
  origin : Nat := 0
  deadline : Nat := 0
  isOver : Bool := false
  /-- Whether that is because people should not have to wait any longer. -/
  isLate : Bool := false
  /-- The pages that could not be made. -/
  failed : Array Nat := #[]
  /-- The passes that have come to an error, with the states that they have gone on from. -/
  deadEnds : Array (Nat × Nat) := #[]

/-- Whether a pass that goes on from a state comes to the same error as an earlier one. -/
def Quick.isDeadEnd (quick : Quick) (state : State) : Bool :=
  quick.deadEnds.any fun (pass, origin) => state.quick == pass || state.number == origin

/-- The errors in a pass, beside those of the last whole one. -/
structure Mistakes where
  /-- How many it has looked at. -/
  seen : Nat := 0
  /-- What the last whole pass had besides these. -/
  others : Array ErrorNote := #[]

/-- A process that stays, with its job. -/
structure Stay where
  project : Project
  job : Job
  /-- What time it is for a job that starts now. -/
  configNow : IO Config
  memory : Memory
  env : Env
  states : States
  /-- The state of a job that has not started. -/
  start : State
  /-- How long an order may take, in nanoseconds. -/
  limit? : Option Nat
  desk : Desk
  /-- Takes the reports. -/
  output : IO.FS.Stream
  pass : IO.Ref Pass
  quick : IO.Ref Quick
  /-- When it was last the turn of pages that nobody waits for, beside a whole pass. -/
  turn : IO.Ref Nat
  mistakes : IO.Ref Mistakes
  /-- The errors of the last whole pass. -/
  errors : IO.Ref (Array ErrorNote)
  /-- Makes a PDF with the last page of a document, and what says where everything on it was read. -/
  writePage : Document → IO (ByteArray × ByteArray)
  /-- Notes that the PDF of the last whole pass is the one that people see now. -/
  publish : BaseIO Unit

namespace Stay

/-! ## Talking to the server -/

variable (stay : Stay)

/-- Tells the server something, with the file that belongs to it. -/
def report (report : Report) (bytes : ByteArray := .empty) : BaseIO Unit :=
  discard <| EIO.toBaseIO do
    stay.output.write s!"{report.line}\n".toUTF8
    stay.output.write bytes
    stay.output.flush

def drop (id : Nat) : BaseIO Unit := stay.report (.dropped id)

/-- The next order, which stays where it is. -/
def next? : BaseIO (Option Message) := stay.desk.next? stay.drop

/-- Says that nothing more comes for the last order for pages, unless the server knows. -/
def conclude : BaseIO Unit := do
  let { id, isReady, .. } ← stay.quick.get
  if isReady then return
  stay.report (.ready id)
  stay.quick.modify ({ · with isReady := true })

/-- How long a turn takes, in nanoseconds. -/
private def turnLength : Nat := 300000000

/-- Whether a whole pass has had its turn, so that it is time for pages that nobody waits for. -/
def hasTurn : BaseIO Bool := return (← stay.turn.get) + 2 * turnLength ≤ (← IO.monoNanosNow)

/-- Until when there is time for pages that nobody waits for, by the clock. Beside a whole pass, they only get every other turn. -/
private def spareTime : BaseIO Nat := do
  let { limit, .. } ← stay.quick.get
  let { isUnderWay, isWaiting, .. } ← stay.pass.get
  if !isUnderWay || isWaiting then return limit
  if ← stay.hasTurn then stay.turn.set (← IO.monoNanosNow)
  return min limit ((← stay.turn.get) + turnLength)

/-- Lets the next order come. Pages that nobody waits for then have as much time as people have waited for theirs. Without that, one that takes long
would not come as long as somebody types. -/
private def release : BaseIO Unit := do
  let { id, began, isFree, .. } ← stay.quick.get
  if isFree then return
  stay.report (.free id)
  let now ← IO.monoNanosNow
  let deadline ← stay.spareTime
  stay.quick.modify ({ · with isFree := true, share := now + min (now - began) 1000000000, deadline })

/-- Whether an order is more urgent than pages that nobody waits for. -/
private def isInterrupted : BaseIO Bool := do
  let some { order, .. } ← stay.next? | return false
  return !(order matches .text .. | .page ..) || (← stay.quick.get).share ≤ (← IO.monoNanosNow)

/-! ## Places in the text -/

/-- Takes what people have typed into a file. Only quick passes see it. -/
def type (path : String) (bytes : ByteArray) : BaseIO Unit := do
  let some path := Project.inside? stay.project.input path | return
  discard <| (stay.states.knowledge.type path bytes).toBaseIO

/-- The line with a place in the text as a quick pass sees it now, if the job has read the file. -/
private def target? (place : Place) : BaseIO (Option Target) := do
  let some path := Project.inside? stay.project.input place.path | return none
  let some file := (← stay.states.knowledge.files.get)[path]? | return none
  let { bytes, lines, .. } := file.now true
  let lines := lines.get
  let line := Engine.countUpTo lines id (positionOf bytes place.position)
  return some { path, start := lines.getD (line - 1) 0, stop := lines.getD line (bytes.size + 1) }
where
  /-- The byte at which the character starts that has so many before it. -/
  positionOf (bytes : ByteArray) (count : Nat) (k : Nat := 0) : Nat :=
    if k < bytes.size then
      if bytes.get! k &&& 0xC0 == 0x80 then positionOf bytes count (k + 1)
      else if count == 0 then k else positionOf bytes (count - 1) (k + 1)
    else k

/-- Looks for the lines with some places. It also notes that people work there now, and forgets where they did long ago. -/
private def aim (places : List Place) : BaseIO (Array Search) := do
  let targets := (← places.filterMapM stay.target?).eraseDups
  for target in targets.reverse do
    let isClose (spot : Spot) : Bool :=
      let { path, start, .. } := spot.target
      path == target.path && start < target.start + 2048 && target.start < start + 2048
    stay.states.spots.modify fun spots =>
      let spot : Spot := { target, lead := (spots.find? isClose).elim 0 (·.lead) }
      (#[spot] ++ spots.filter (!isClose ·)).take 16
  return targets.toArray.map ({ target := · })

/-- Whether something from a part of a file, as it is now, is in text that is still to come, and whether the heads of later pages can show it. -/
private def isLeft (path : String) (start stop : Nat) : BaseIO (Bool × Bool) := do
  let { memory, env, states, .. } := stay
  let some file := (← states.knowledge.files.get)[path]? | return (false, false)
  let places := (← env.sources.get).filterMap fun source =>
    if source.file == path && source.version == (file.now true).number && source.edits.isEmpty then
      some (source.start + Int32.ofNat start, source.start + Int32.ofNat stop)
    else none
  -- What macros still have of a package has its places there, but what is ready for a page does not.
  let places := (← env.packagePlaces.get).fold (init := places) fun places place origins =>
    if origins.any fun origin => places.any fun (first, stop) => first ≤ origin && origin < stop then places.push (place, place + 1) else places
  match ← Engine.isLeft places memory env with
  | .done result => return result
  | _ => return (false, false)

/-! ## The screen -/

/-- Begins to look for errors in a pass that goes on from a state. -/
def lookForErrors (state : State) : BaseIO Unit := do
  let files ← stay.states.knowledge.files.get
  let seen := state.outside.errorNotes.value.size
  stay.mistakes.set { seen, others := ((← stay.errors.get).extract seen).filterMap (·.now? files) }

/-- How many errors there have been since the last time that the last whole pass did not have. -/
def newErrors : BaseIO Nat := do
  let { env, states, mistakes, .. } := stay
  let { seen, others } ← mistakes.get
  let notes ← env.errorNotes.get
  if notes.size == seen then return 0
  let files ← states.knowledge.files.get
  let known ← stay.errors.get
  let (count, others) := (notes.extract seen).foldl (init := (0, others)) fun (count, others) note =>
    -- A head can have a mistake on more pages than before.
    if note.file?.isNone && known.contains note then (count, others)
    else match note.now? files |>.bind others.idxOf? with
      | some k => (count, others.eraseIdx! k)
      | none => (count + 1, others)
  mistakes.set { seen := notes.size, others }
  return count

/-- Makes a PDF of the page that the job has just done, and shows it for an order. Returns whether that was possible. -/
private def show_ (id number : Nat) (hasMore : Bool) : BaseIO Bool := do
  let { memory, env, states, .. } := stay
  -- What it takes to make the PDF of a page is no part of the pass.
  let dealings ← states.knowledge.dealings.get
  let restore ← states.remember
  let mut isShown := false
  if let Flow.done document ← Engine.documentSoFar memory env then
    if let .ok (pdf, sources) ← (stay.writePage document).toBaseIO then
      stay.report (.file "page.pdf" pdf.size) pdf
      stay.report (.file "page.sources" sources.size) sources
      stay.report (.shown id number 0 hasMore)
      isShown := true
  restore
  states.knowledge.dealings.set dealings
  return isShown

/-- Puts the page that the job has just done on the screen, given its number and its note. People only hear of it if it does not look like the one
that is there. Returns whether that was possible. -/
def put (id number : Nat) (note : PageNote) : BaseIO Bool := do
  let { states, .. } := stay
  let files ← states.knowledge.files.get
  let screen ← states.screen.get
  if (screen.pages[number - 1]?).all (·.look != note.look) then
    let hasMore := !note.after.isAs (screen.next number) files
    if !(← stay.show_ id number hasMore) then return false
  states.screen.set (screen.put number note)
  return true

/-! ## Quick passes -/

/-- A line with those around it that a page shows. What is new in it has not been on a page before, but they have. -/
private def surroundings (target : Target) (note : PageNote) : BaseIO Target := do
  let { path, start, stop } := target
  let files ← stay.states.knowledge.files.get
  let some file := files[path]? | return target
  let shown := note.lines.toList.filterMap fun line => if line.file == path then some (line.startNow files) else none
  let lines := (file.now true).lines.get
  return { path, start := (shown.filter (· < start)).max?.getD start
           stop := (shown.filter (stop ≤ ·)).min?.elim stop fun last => lines.getD (Engine.countUpTo lines id last) stop }

/-- Whether the search for a line ends with a page, given its note and number, and how many pages are done since the job has read the line. That is so
unless the line is still to come, and even then nobody waits for long. Macros can have it, too, as for a slide that uncovers its lines one after
another. Then later pages have to be made anew. -/
private def isLast (target : Target) (note : PageNote) (number pages : Nat) : BaseIO Bool := do
  let { states, quick, .. } := stay
  let files ← states.knowledge.files.get
  let screen ← states.screen.get
  let isLate := Engine.longestSearch ≤ pages || (← quick.get).began + 300000000 ≤ (← IO.monoNanosNow)
  if !note.after.isAs (screen.next number) files && (← stay.isLeft target.path target.start target.stop).1 then return isLate
  let later := screen.pages.extract number
  let { path, start, stop } ← stay.surroundings target note
  let hasMacros : PageNote → Bool := (·.shows files path start stop)
  let last := (later.mapIdx fun k note => if hasMacros note then number + k + 1 else 0).foldl max 0
  if last == 0 then return true
  let (isInText, isInHeads) ← stay.isLeft path start stop
  if isInText || isInHeads then return true
  states.screen.set (screen.outdate fun k note => number < k && hasMacros note)
  states.giveUpOld target last
  let hasLine : PageNote → Bool := (·.shows files target.path target.start target.stop)
  return isLate || hasLine note || (later.findIdx? hasLine).all (Engine.longestSearch ≤ pages + ·)

/-- Until when a quick pass may look for a line, given how many pages were done and how long the job had worked in the state that it goes on from.
Someone may have begun something that swallows the rest of the text, so nobody waits for a page that takes much longer than usual. If it always
takes long, there is no such time. Then it is made while nobody waits. -/
private def patience? (target : Target) (pages time : Nat) : BaseIO (Option Nat) := do
  let { states, quick, .. } := stay
  let { path, start, stop } := target
  let screen ← states.screen.get
  let files ← states.knowledge.files.get
  let isRead (note : PageNote) : Bool :=
    note.after.files.any (fun { path := name, version, next } =>
      name == path && files[path]?.any fun file => start < file.byteIn version next (file.now true).number) ||
    note.lines.any fun line => line.file == path && start ≤ line.startNow files
  let firstFrom (number : Nat) (isWanted : PageNote → Bool) : Option Nat :=
    (screen.pages.extract (number - 1)).findIdx? isWanted |>.map (number + ·)
  let first := (firstFrom (pages + 1) isRead).getD screen.pages.size
  -- A float can have it, and come much later.
  let number := (firstFrom first (·.shows files path start stop)).getD first
  if 2000000000 < screen.timeOf number - time then
    -- The page before can leave the line to it. Any state after that has the old text.
    states.screen.set (screen.outdate fun k _ => k == first)
    return none
  let usual := screen.timeOf (max (pages + 3) (number + 1)) - time
  return some (min (← quick.get).limit ((← IO.monoNanosNow) + 1000000000 + 3 * usual))

/-- Ends the pass because the page that it is at cannot be shown. People keep the old one. -/
private def fail (number errors : Nat) : BaseIO Unit := do
  let { id, isFree, .. } ← stay.quick.get
  if !isFree then stay.report (.shown id number errors)
  stay.quick.modify fun quick => { quick with
    isOver := true, failed := quick.failed.push number, deadEnds := quick.deadEnds.push (quick.pass, quick.origin) }

/-- Looks at the page that a quick pass has just done, and decides whether the pass goes on. It does not if there is a state that is closer to
what is left to do. -/
def afterQuickPage (note : PageNote) (number : Nat) : BaseIO Unit := do
  let { env, states, quick, .. } := stay
  let errors ← stay.newErrors
  if errors > 0 then return ← stay.fail number errors
  if !(← stay.put (← quick.get).id number note) then return ← stay.fail number 1
  let { readings, .. } ← states.dealingsNow env
  let searches ← (← quick.get).searches.mapM fun search => do
    let { target, isOver, isAhead, pages? } := search
    if isOver || !isAhead || pages?.isNone && !target.isRead readings then return search
    let pages := pages?.getD 0 + 1
    return { search with pages? := some pages, isOver := ← stay.isLast target note number pages }
  quick.modify ({ · with searches })
  if searches.any fun { isOver, pages?, .. } => !isOver && pages?.isSome then return
  let files ← states.knowledge.files.get
  match searches.find? (!·.isOver) with
  | some { target, isAhead, .. } =>
    let isClosest := isAhead && !(← states.nearest? (·.isBefore files target)).any (number ≤ ·.pages)
    let deadline? ← if isClosest then stay.patience? target number (← states.time) else pure none
    quick.modify fun quick => deadline?.elim { quick with isOver := true } ({ quick with deadline := · })
  | none =>
    stay.release
    let next? := (← states.screen.get).outdated? files (number + 1) (← quick.get).failed
    let isClosest ← next?.elim (return false) fun next => return !(← states.nearest? (·.pages < next)).any (number ≤ ·.pages)
    if !isClosest then quick.modify ({ · with isOver := true })

/-- What a quick pass does every now and then. Returns whether it goes on. A page with new errors is not shown, so there is no reason to complete
it. As long as people wait, one that takes too long counts as such a page. After that, any order is more urgent. -/
private def attendQuick (isBetweenCommands : Bool) : BaseIO Bool := do
  let { memory, env, states, quick, .. } := stay
  let { id, isFree, deadline, isOver, .. } ← quick.get
  if isOver then return false
  let number := (← env.pageNotes.get).size + 1
  let errors ← stay.newErrors
  if errors > 0 then
    stay.fail number errors
    return false
  let now ← IO.monoNanosNow
  if now < deadline && !(isFree && (← stay.isInterrupted)) then
    if isBetweenCommands then states.keepIfDue memory env
    return true
  -- Another pass can go on right here, but only between two commands. That does not take long.
  if !isBetweenCommands && now < deadline + 20000000 then
    quick.modify ({ · with deadline := min deadline now })
    return true
  if isBetweenCommands then states.keepHere memory env
  if !isFree then
    stay.report (.shown id number 1)
    states.screen.modify (·.outdate fun k _ => k == number)
  quick.modify ({ · with isOver := true, isLate := !isFree })
  return false

/-- Makes a quick pass that goes on from a state, unless that leads to an error. -/
private def goOn (state : State) (deadline : Nat) : BaseIO Unit := do
  let { memory, env, states, quick, .. } := stay
  if (← quick.get).isDeadEnd state then return
  let files ← states.knowledge.files.get
  let pass ← states.startQuick
  stay.lookForErrors state
  quick.modify fun quick => { quick with
    pass, origin := state.number, deadline, isOver := false, isLate := false
    searches := quick.searches.map fun search => { search with isAhead := state.isBefore files search.target, pages? := none } }
  states.goBack memory state (some true)
  env.watch?.forM (·.set stay.attendQuick)
  let isAtEnd ← Engine.carryOn memory env
  let notes ← env.pageNotes.get
  let errors ← stay.newErrors
  if errors > 0 then stay.fail (notes.size + 1) errors
  else if isAtEnd then
    states.screen.modify fun screen => { pages := screen.pages.extract 0 notes.size, ending := notes.back?.elim {} (·.after) }
  let { readings, .. } ← states.dealingsNow env
  quick.modify fun quick => { quick with searches := quick.searches.map fun search =>
    -- The page with a line can take too long. Then nobody waits for that line again.
    let isLate := quick.isLate && search.isAhead && search.target.isRead readings
    { search with isOver := search.isOver || search.pages?.isSome || isLate } }

/-- Makes the pages that have to be made anew, wherever they are, for as long as there is nothing better to do. -/
def catchUp : BaseIO Unit := do
  let { states, quick, .. } := stay
  repeat
    let now ← IO.monoNanosNow
    let { limit, failed, .. } ← quick.get
    if limit ≤ now then return ← stay.conclude
    let deadline ← stay.spareTime
    if deadline ≤ now || (← stay.isInterrupted) then return
    let files ← states.knowledge.files.get
    let some number := (← states.screen.get).outdated? files (except := failed) | return ← stay.conclude
    if let some state ← states.nearest? (·.pages < number) then stay.goOn state deadline
    -- If nothing has interrupted that, the page would not come with another try either.
    if (← IO.monoNanosNow) < deadline && !(← stay.isInterrupted) && (← states.screen.get).isOutdated files number then
      quick.modify fun quick => { quick with failed := quick.failed.push number }

/-- Shows the pages with some places, and then others as long as there is time. The job is anywhere after that. -/
def page (id : Nat) (places : List Place) : BaseIO Unit := do
  let { states, quick, .. } := stay
  let began ← IO.monoNanosNow
  quick.set { id, began, limit := began + 5000000000, searches := ← stay.aim places, isReady := false }
  -- Without a whole PDF, there is nothing on the screen that a page could be a part of.
  if (← states.screen.get).pages.isEmpty then return ← stay.conclude
  repeat
    let some { target, .. } := (← quick.get).searches.find? (!·.isOver) | break
    let files ← states.knowledge.files.get
    if let some state ← states.nearest? (·.isBefore files target) then
      if let some deadline ← stay.patience? target state.pages state.time then stay.goOn state deadline
    quick.modify fun quick => { quick with
      searches := quick.searches.map fun search => { search with isOver := search.isOver || search.target == target } }
  stay.release
  stay.catchUp

end Stay

end Tex
