import Tests.Server.Check
import Tex.Machine.Past

/-!
The memory of TeX and Metafont:

    lake exe test-memory

It comes from the operating system, and Lean takes it for one of its own objects. So it depends on how Lean lays out an object,
on what its runtime does with one whose count is zero, and on what the C compiler makes of a write.
-/

open Tests.Server (Checks check checkEq)
open Tex

namespace Tests.Memory

def count : UInt32 := 30000000

/-- Does something for each cell, from the first one on. -/
@[specialize] partial def forCells (action : UInt32 → BaseIO Unit) (i : UInt32 := 0) : BaseIO Unit := do
  if i < count then
    action i
    forCells action (i + 1)

/-- A number that is not the same in any two cells. -/
def mark (i : UInt32) : Int32 := ⟨i * 0x9E3779B1⟩

/-- How many cells do not have the number that is expected there. -/
@[specialize] def countWrong (m : Memory) (expected : UInt32 → Int32) : BaseIO Nat := do
  let wrong ← IO.mkRef 0
  forCells fun i => do if (← m.read i) != expected i then wrong.modify (· + 1)
  wrong.get

/-- How long something takes, in microseconds. -/
def timeOf (action : BaseIO Unit) : BaseIO Nat := do
  let start ← IO.monoNanosNow
  action
  return ((← IO.monoNanosNow) - start) / 1000

/-- Runs this program again to do one thing, with a command of the shell before it. Returns how it ended and what it said. -/
def again (what : String) (before : String := "exec") : IO (UInt32 × String) := do
  let script := s!"{before} \"$0\" {what}"
  let output ← IO.Process.output { cmd := "/bin/sh", args := #["-c", script, (← IO.appPath).toString] }
  return (output.exitCode, output.stdout ++ output.stderr)

def checkCells (m : Memory) : Checks Unit := do
  checkEq "a new memory is zero" (← countWrong m fun _ => 0) 0
  forCells fun i => m.write i (mark i)
  checkEq "every cell keeps its number" (← countWrong m mark) 0
  checkEq "the globals are the first cells" (← [0, 1, 2047].mapM (m.readGlobal ·)) ([0, 1, 2047].map mark)
  m.writeGlobal 1 (-7)
  checkEq "a global changes only its cell" (← [0, 1, 2].mapM (m.read ·)) [mark 0, -7, mark 2]
  checkEq "what is beyond the cells reads as zero" (← [count, 0x80000000, 0xFFFFFFFF].mapM (m.read ·)) [0, 0, 0]

/-- An object of Lean would be counted here, and freed at the end. -/
def checkSharing (m : Memory) : Checks Unit := do
  forCells fun i => m.write i (mark i)
  let tasks ← (List.range 100).mapM fun i => IO.asTask do
    let copies := Array.replicate 1000 m
    copies.foldlM (init := 0) fun sum copy => return sum + (← copy.read i.toUInt32)
  let sums ← tasks.mapM fun task => do IO.ofExcept (← IO.wait task)
  checkEq "many can hold the memory, in many threads" sums ((List.range 100).map fun i => 1000 * mark i.toUInt32)
  checkEq "that changes no cell" (← countWrong m mark) 0

def checkClearing (m : Memory) : Checks Unit := do
  m.clear
  checkEq "a memory that is cleared is zero" (← countWrong m fun _ => 0) 0
  m.write (count - 1) 5
  checkEq "it can be used after that" (← [count - 2, count - 1, count].mapM (m.read ·)) [0, 5, 0]

/-- The C compiler has to find out that a write needs no object. With one, it would take fifty times as long. -/
def checkSpeed (m : Memory) : Checks Unit := do
  let writing ← timeOf <| forCells fun i => m.write i 1
  let reading ← timeOf <| discard <| countWrong m fun _ => 1
  check s!"a write takes about as long as a read ({writing} and {reading} µs for all cells)" (writing < 10 * reading + 10000)

def checkEnds : Checks Unit := do
  for _ in [0:20000] do (← Memory.new count).free
  check "a memory that is given back leaves its addresses to others" true
  let (code, said) ← again "outside"
  check s!"a write beyond the cells ends the program (with {code})" (code > 128 && said == "")
  unless System.Platform.isOSX do
    let (code, said) ← again "start" "ulimit -v 8000000; exec"
    check "without enough addresses, there is a message" (code == 1 && said.contains "ulimit -v")

/-- The page of a cell. -/
def pageOf (i : UInt32) : USize := (4 * i.toUSize + 16) / 4096

/-- The pages of a new memory that are in use after a write to some cells. -/
def usedPages (cells : List UInt32) : IO (Array USize) := do
  let m ← Memory.new count
  let presence ← Memory.new (Memory.presenceCells count)
  for i in cells do m.write i 1
  let used ← IO.mkRef #[]
  m.forUsedPages presence fun page => used.modify (·.push page)
  m.free
  presence.free
  used.get

/-- The system's own pages can have up to 2 MB. -/
def checkUse : Checks Unit := do
  let cells := [5, 10000000, count - 1]
  let used ← usedPages cells
  check "a page that somebody has written to is in use" (cells.all fun i => used.contains (pageOf i))
  check s!"few others are, too ({used.size} in all)" (used.size ≤ 512 * cells.length)
  check "none is beyond the end" (used.all (· ≤ pageOf (count - 1)))
  if System.Platform.isOSX then
    let profile := "(version 1) (allow default) (deny sysctl-read (sysctl-name-prefix \"hw.pagesize\"))"
    checkEq "in a sandbox that hides the size of the system's pages, all are in use" (← again "use" s!"exec sandbox-exec -p '{profile}'")
      (0, s!"{pageOf (count - 1) + 1}\n")

/-- The cells of a small memory, some at a time from each part of it. -/
def smallCount : UInt32 := 3000000

def cellsOf (m : Memory) : BaseIO (Array Int32) :=
  (Array.range (smallCount.toNat / 7)).mapM fun i => m.read (7 * i).toUInt32

/-- Changes a memory at random, keeps some of its states, forgets others, and goes back now and then. Each time, the memory has to
be what a whole copy of that state says. -/
def checkPast (seed : Nat) : Checks Unit := do
  let m ← Memory.new smallCount
  let past ← Past.new smallCount 170
  let random ← IO.mkRef (mkStdGen seed)
  let upTo (limit : Nat) : BaseIO Nat := random.modifyGet fun gen => randNat gen 0 limit
  let mut states : Array (Nat × Array Int32) := #[]
  let mut wrong := 0
  let mut tooFull := 0
  for _ in [0:400] do
    for _ in [0:← upTo 40] do
      let start ← upTo (smallCount.toNat / 7 - 200)
      for i in [start:start + (← upTo 100)] do m.write (7 * i).toUInt32 (Int32.ofNat (← upTo 5))
    let changes ← past.changes m
    if ← past.hasRoom changes then states := states.push (← past.keep m changes, ← cellsOf m)
    else tooFull := tooFull + 1
    if states.size > 1 && ((← upTo 3) == 0 || !(← past.hasRoom changes)) then
      let index ← upTo (states.size - 1)
      if ← past.isFree states[index]!.1 then
        past.drop states[index]!.1
        states := states.eraseIdx! index
    if !states.isEmpty && (← upTo 3) == 0 then
      let (state, cells) := states[← upTo (states.size - 1)]!
      past.goBack m state
      if (← cellsOf m) != cells then wrong := wrong + 1
  checkEq s!"a memory goes back to what it was (seed {seed}, {tooFull} states without room)" wrong 0
  let last ← states.filterM fun (state, cells) => do
    past.goBack m state
    return (← cellsOf m) != cells
  checkEq s!"all {states.size} states are there until the end" last.size 0
  let mut round := 0
  while !states.isEmpty && round < 100 do
    round := round + 1
    for (state, _) in states do if ← past.isFree state then past.drop state; states := states.filter (·.1 != state)
  checkEq "without them, all the room is free again" (← past.stored) 0
  m.free

def all : Checks Unit := do
  let m ← Memory.new count
  checkCells m
  checkSharing m
  checkClearing m
  checkSpeed m
  m.free
  checkEnds
  checkUse
  for seed in [1, 2, 3] do checkPast seed

end Tests.Memory

def main : List String → IO UInt32
  | ["outside"] => do
    (← Memory.new Tests.Memory.count).write 0xFFFFFFFF 1
    IO.println "It is still running."
    return 0
  | ["start"] => do
    (← Memory.new Tests.Memory.count).free
    return 0
  | ["use"] => do
    IO.println (← Tests.Memory.usedPages [5]).size
    return 0
  | _ => do
    let (_, failed) ← Tests.Memory.all.run 0
    IO.println s!"{failed} failed"
    return if failed == 0 then 0 else 1
