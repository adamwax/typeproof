import Ps.Operators.Composite

/-! Operators that decide what is run, and those that keep the memory and bring it back. -/

namespace Ps

/-- Counts with a control variable, as `for` does. It stays an integer if it starts and moves on as one. -/
def countLoop (run : Run) : M Unit := do
  let procedure ← popProcedure
  let some limit := (← pop).toFloat? | fail "typecheck"
  let step ← pop
  let start ← pop
  match start, step with
  | .int start, .int step =>
    if step == 0 && .ofInt start ≤ limit then fail "rangecheck"
    let limit := (max (-1e10) (min 1e10 (if step > 0 then limit.floor else limit.ceil))).toInt64.toInt
    untilExit do
      let mut value := start
      while (if step > 0 then value ≤ limit else value ≥ limit) do
        push (.ofInt value)
        run procedure
        value := value + step
  | start, step =>
    let some start := start.toFloat? | fail "typecheck"
    let some step := step.toFloat? | fail "typecheck"
    untilExit do
      let mut value := start.toFloat32.toFloat
      while (if step > 0 then value ≤ limit else value ≥ limit) do
        pushReal value
        run procedure
        value := (value + step).toFloat32.toFloat

/-- Runs something and catches a `stop`, saying whether there was one. -/
def runStopped (run : Run) (value : Value) : M Bool := fun s =>
  let { running, .. } := s
  match run value s with
  | .ok _ s => .ok false s
  | .error .stop s => .ok true { s with running }
  | .error signal s => .error signal s

/-- Puts operators in the place of the names in a procedure, and in all procedures within it, that stand for one. That
happens only once to those within it, because a name can stand for something else by the time of the next `bind`. -/
partial def bindNames (pending : List Span) : M Unit := do
  match pending with
  | [] => return
  | span :: pending =>
    let values ← items span
    spend (values.size + 1)
    let mut pending := pending
    for value in values, index in [0:values.size] do
      match value with
      | .name name true =>
        if let some (_, .operator number) ← search? (name * 8) then setItem span index (.operator number)
      | .array inner true =>
        if !inner.isBound then
          setItem span index (.array { inner with isBound := true } true)
          pending := inner :: pending
      | _ => pure ()
    bindNames pending

/-- What an error does unless the program has a handler of its own: it is written down, and stops what is being run. The
error's name and what it was found in are on the stack. -/
def settleError (operatorNames : Array String) : M Unit := do
  let .name name _ ← pop | fail "typecheck"
  let command ← pop
  storeEntry Machine.dollarError "newerror" (.bool true)
  storeEntry Machine.dollarError "errorname" (.name name false)
  storeEntry Machine.dollarError "command" command
  let error := (← textOf name, Pdf.Syntax.latin1 (← showValue operatorNames command))
  modify fun s => s.withAround fun around => { around with complaint := some error }
  throw .stop

/-- The name of the operator that does so, which programs don't get to see. -/
def settleName : String := " settle"

/-! ## Saving and restoring -/

def pushSaved (kind : SavedKind) : M Unit := do
  let { page, .. } ← get
  let steps := page.graphics.path.size
  if page.savedCount ≥ Machine.mostSaved || page.savedSteps + steps > Machine.mostPathSteps then fail "limitcheck"
  spend (steps / 64 + 1)
  modify fun s => s.withPage fun page => { page with
    saved := (kind, page.graphics) :: page.saved, savedCount := page.savedCount + 1, savedSteps := page.savedSteps + steps }

/-- Goes back to a graphics state on the stack, and takes it and those above it away. -/
def Page.popSaved (page : Page) (count : Nat) : Page := Id.run do
  let mut { graphics, saved, savedCount, savedSteps, .. } := page
  for _ in [0:count] do
    if let (_, last) :: rest := saved then
      graphics := last
      saved := rest
      savedCount := savedCount - 1
      savedSteps := savedSteps - last.path.size
  return { page with graphics, saved, savedCount, savedSteps }

def popSaved (count : Nat) : M Unit := do
  spend (count / 8 + 1)
  modify (·.withPage (·.popSaved count))

def saveMemory : M Unit := do
  let id ← newSerial
  let { memory := { arrays, dicts, strings, used, snapshots, isGlobal, .. }, files, .. } ← get
  /- Whatever is changed from now on is copied first. -/
  spend (used / 256)
  if snapshots.length ≥ 1000 then fail "limitcheck"
  let snapshot : Snapshot := { id, arrays, dicts, strings := strings.size, files := files.size, used, isGlobal }
  modify fun s => s.withMemory fun m => { m with snapshots := snapshot :: m.snapshots }
  pushSaved (.save id)
  push (.save id)

/-- Whether a value lies in global memory. Those that need no memory count as if they did. -/
def Value.isGlobal (value : Value) (g : Global) : Bool :=
  match value with
  | .array span _ => span.length == 0 || isAmong g.arrays span.block
  | .string span _ => span.length == 0 || isAmong g.strings span.block
  | .dict block => isAmong g.dicts block
  | .file .. | .save _ | .graphics _ => false
  | _ => true

/-- Whether a value lies in memory that a `restore` gives up. -/
def Value.isNewerThan (value : Value) (snapshot : Snapshot) (g : Global) : Bool :=
  match value with
  | .array span _ => span.block ≥ snapshot.arrays.size && !value.isGlobal g
  | .string span _ => span.block ≥ snapshot.strings && !value.isGlobal g
  | .dict block => block ≥ snapshot.dicts.size && !value.isGlobal g
  | .file number _ => number ≥ snapshot.files
  | _ => false

/-- Blocks as they were at a `save`, but for those in global memory, which are as they are now. -/
def bringBack {α : Type} [Inhabited α] (saved now : Array α) (global : Array Nat) : Array α := Id.run do
  let mut blocks := saved
  for block in [saved.size:(global.back?.map (· + 1)).getD 0] do
    blocks := blocks.push (if isAmong global block then now.getD block default else default)
  for block in global do
    if block < saved.size then blocks := blocks.setIfInBounds block (now.getD block default)
  return blocks

def restoreMemory (id : Nat) : M Unit := do
  let s ← get
  let some snapshot := s.memory.snapshots.find? (·.id == id) | fail "invalidrestore"
  let since := s.page.saved.takeWhile (·.1 != .save id)
  if since.any (·.1 == .wall) then fail "invalidrestore"
  let { global, .. } := s.memory
  let operands := s.stack.extract 0 s.depth
  if operands.any (·.isNewerThan snapshot global) then fail "invalidrestore"
  if s.memory.scopes.any fun block => (Value.dict block).isNewerThan snapshot global then fail "invalidrestore"
  spend ((operands.size + global.arrays.size + global.strings.size + global.dicts.size) / 8)
  for number in [snapshot.files:s.files.size] do closeFile number
  modify fun s => s.withMemory fun m => { m with
    arrays := bringBack snapshot.arrays m.arrays m.global.arrays
    dicts := bringBack snapshot.dicts m.dicts m.global.dicts
    strings := bringBack (m.strings.extract 0 snapshot.strings) m.strings m.global.strings
    used := snapshot.used, isGlobal := snapshot.isGlobal, snapshots := (m.snapshots.dropWhile (·.id != id)).drop 1 }
  let isKept : ProgramKey → Bool
    | .outlines block => block < snapshot.dicts.size || isAmong global.dicts block
    | .font .. => true
  modify fun s => s.withPage fun page => { page with resources := { page.resources with
    programOf := page.resources.programOf.filter fun key _ => isKept key } }
  popSaved (since.length + 1)

def control (operatorNames : Array String) : Array Operator := #[
  calling "exec" fun run => do run (← pop),
  calling "if" fun run => do
    let procedure ← popProcedure
    if ← popBool then run procedure,
  calling "ifelse" fun run => do
    let otherwise ← popProcedure
    let procedure ← popProcedure
    run (if ← popBool then procedure else otherwise),
  calling "for" countLoop,
  calling "repeat" fun run => do
    let procedure ← popProcedure
    let count ← popNat
    untilExit do for _ in [0:count] do
      spend 1
      run procedure,
  calling "loop" fun run => do
    let procedure ← popProcedure
    untilExit do repeat
      spend 1
      run procedure,
  plain settleName (settleError operatorNames),
  plain "exit" (throw .exit),
  plain "stop" (throw .stop),
  plain "quit" (throw .quit),
  calling "stopped" fun run => do pushBool (← runStopped run (← pop)),
  plain "countexecstack" do pushInt (← get).running.size,
  plain "execstack" do
    let span ← popArray
    push (.array (← span.part 0 (min span.length (← get).running.size)) false),
  plain "bind" do
    let value ← peek
    match value with
    | .array span _ => if !span.isBound then bindNames [span]
    | _ => fail "typecheck",
  plain "save" saveMemory,
  plain "restore" do
    let .save id ← pop | fail "typecheck"
    restoreMemory id,
  plain "vmstatus" do
    pushInt (← get).memory.snapshots.length
    pushInt (← get).memory.used
    pushInt (← get).memory.most,
  plain "vmreclaim" (discard popInt),
  plain "setvmthreshold" (discard popInt),
  plain "setglobal" setGlobal,
  plain "setshared" setGlobal,
  plain "currentglobal" do pushBool (← get).memory.isGlobal,
  plain "currentshared" do pushBool (← get).memory.isGlobal,
  plain "gcheck" do pushBool ((← pop).isGlobal (← get).memory.global),
  plain "scheck" do pushBool ((← pop).isGlobal (← get).memory.global),
  plain "realtime" (pushInt 0),
  plain "usertime" (pushInt 0),
  plain "print" do
    let bytes ← bytesOf (← popString)
    say bytes,
  plain "=" do
    say (← showValue operatorNames (← pop))
    say "\n".toUTF8,
  plain "=only" do say (← showValue operatorNames (← pop)),
  plain "==" do
    say (← showFully (← pop))
    say "\n".toUTF8,
  plain "==only" do say (← showFully (← pop)),
  plain "stack" do for place in [0:(← get).depth] do
    say (← showValue operatorNames (← peek place))
    say "\n".toUTF8,
  plain "pstack" do for place in [0:(← get).depth] do
    say (← showFully (← peek place))
    say "\n".toUTF8,
  plain "flush" (return),
  plain "echo" (discard popBool)]
where
  setGlobal : M Unit := do
    let isGlobal ← popBool
    modify fun s => s.withMemory fun m => { m with isGlobal }
  say (bytes : ByteArray) : M Unit := modify fun s => s.withAround fun around =>
    if around.said.size + bytes.size > Machine.mostSaid then around else { around with said := around.said ++ bytes }
  /-- Writes a value the way a program would. -/
  showFully (value : Value) (depth : Nat := 0) : M ByteArray := do
    match value with
    | .name name false => return "/".toUTF8 ++ (← get).memory.names.bytes name
    | .string span _ => return Pdf.Serialize.string (← bytesOf span) .empty
    | .array span isExecutable =>
      if _h : depth < 10 then
        let mut out := if isExecutable then "{".toUTF8 else "[".toUTF8
        for value in ← items span, index in [0:span.length] do
          if index > 0 then out := out.push 32
          out := out ++ (← showFully value (depth + 1))
        return out ++ (if isExecutable then "}".toUTF8 else "]".toUTF8)
      else return "...".toUTF8
    | .operator number => return s!"--{operatorNames.getD number ""}--".toUTF8
    | .dict _ => return "-dict-".toUTF8
    | .mark => return "-mark-".toUTF8
    | .null => return "null".toUTF8
    | .file .. => return "-file-".toUTF8
    | value => showValue operatorNames value
  termination_by 10 - depth

end Ps
