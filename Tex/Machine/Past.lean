import Std.Data.HashMap
import Tex.Machine.Memory

/-!
# What a memory was

A job that goes back to an earlier state has to find every cell as it was. There is one whole copy of the memory, which has one of
the states. Around it, the other states are a tree. Each of them only has the blocks of 64 bytes that are different in its
neighbour on the way to the copy. To come to another state, the copy goes there from neighbour to neighbour and exchanges these
blocks on the way, so that the tree always leads to where the copy is. Henry Baker found this for arrays ("Shallow Binding Makes
Functional Arrays Fast", 1991).
-/

namespace Tex

/-- What a state has that is different in its neighbour on the way to the copy. -/
private structure Past.Difference where
  /-- The number of the neighbour, or 0 if the copy has this state itself. -/
  neighbour : Nat := 0
  /-- The pages of the store with the blocks, in the order of their places in the memory. -/
  pages : Array UInt32 := #[]
deriving Inhabited

/-- States of a memory. Each has a number, and these count from 1. -/
structure Past where
  private mk ::
  /-- How many pages the store can take. -/
  private limit : Nat
  private copy : Memory
  /-- The number of the state that the copy has, or 0 if it has none that is kept. -/
  private present : IO.Ref Nat
  private presence : Memory
  /-- Pages with blocks. The first page is not for them, because it has the number of cells. -/
  private store : Memory
  /-- The pages of `store` that have nothing at present. -/
  private unused : IO.Ref (Array UInt32)
  private latest : IO.Ref Nat
  private states : IO.Ref (Std.HashMap Nat Past.Difference)

namespace Past

/-- Has no states yet, for a memory with `count` cells. Until the program ends, it takes as much as that memory uses, and up to `limit` pages
for what is different between the states. -/
def new (count : UInt32) (limit : Nat) : IO Past := do
  return {
    limit, copy := ← Memory.new count [(0, count)], present := ← IO.mkRef 0
    presence := ← Memory.new (Memory.presenceCells count)
    store := ← Memory.new (1024 * (limit + 1)).toUInt32, unused := ← IO.mkRef ((Array.range' 1 limit).reverse.map (·.toUInt32))
    latest := ← IO.mkRef 0, states := ← IO.mkRef {} }

variable (past : Past)

/-! ## The store

A page has places for 60 blocks. In front of them, it says where each belongs in the memory, and how many there are. -/

private def blocksPerPage : Nat := 60

/-- The cell of a page that says where its block with number `k` belongs, or how many blocks it has if `k` is 63. -/
@[inline] private def noteCell (page : UInt32) (k : Nat) : UInt32 := 1024 * page - 4 + k.toUInt32
@[inline] private def placeOf (page : UInt32) (k : Nat) : USize := 64 * page.toUSize + 4 + k.toUSize

@[inline] private def size (page : UInt32) : BaseIO Nat := return (← past.store.read (noteCell page 63)).toUInt32.toNat
@[inline] private def setSize (page : UInt32) (size : Nat) : BaseIO Unit :=
  past.store.write (noteCell page 63) (Int32.ofNat size)
@[inline] private def block (page : UInt32) (k : Nat) : BaseIO UInt32 := return (← past.store.read (noteCell page k)).toUInt32

/-- Takes a page that is not in use. There always is one if `room` has been asked for. -/
private def take : BaseIO UInt32 := past.unused.modifyGet fun unused => (unused.back?.getD 0, unused.pop)

/-- Adds the block with number `k` of another page to the pages that are being filled. -/
private def add (pages : Array UInt32) (page : UInt32) (k : Nat) : BaseIO (Array UInt32) := do
  let last := pages.back?.getD 0
  let count ← if last == 0 then pure blocksPerPage else past.size last
  let isFull := count == blocksPerPage
  let last ← if isFull then past.take else pure last
  let count := if isFull then 0 else count
  past.store.write (noteCell last count) (← past.store.read (noteCell page k))
  past.store.copyBlock (placeOf last count) past.store (placeOf page k)
  past.setSize last (count + 1)
  return if isFull then pages.push last else pages

/-- Puts two differences together, one from a state to its neighbour and one from there to the next. If a block is in both, the first
one counts. The pages of both are free after that. -/
private partial def join (first second : Array UInt32) : BaseIO (Array UInt32) := go 0 0 0 0 #[]
where
  go (i k j l : Nat) (joined : Array UInt32) : BaseIO (Array UInt32) := do
    let one? := first[i]?
    let other? := second[j]?
    if let some page := one? then if k == (← past.size page) then
      past.unused.modify (·.push page)
      return ← go (i + 1) 0 j l joined
    if let some page := other? then if l == (← past.size page) then
      past.unused.modify (·.push page)
      return ← go i k (j + 1) 0 joined
    match one?, other? with
    | none, none => return joined
    | some page, none => go i (k + 1) j l (← past.add joined page k)
    | none, some page => go i k j (l + 1) (← past.add joined page l)
    | some page, some other =>
      let place ← past.block page k
      let otherPlace ← past.block other l
      if otherPlace < place then go i k j (l + 1) (← past.add joined other l)
      else go i (k + 1) j (if otherPlace == place then l + 1 else l) (← past.add joined page k)

/-! ## The states -/

/-- Brings the copy to a state. -/
private partial def move (state : Nat) : BaseIO Unit := do
  let { neighbour, pages } := (← past.states.get).getD state {}
  if neighbour != 0 then
    move neighbour
    for page in pages do
      for k in [0:← past.size page] do
        let block := (← past.block page k).toUSize
        -- The first page of the store has room for one block in between.
        past.store.copyBlock 1 past.store (placeOf page k)
        past.store.copyBlock (placeOf page k) past.copy block
        past.copy.copyBlock block past.store 1
    past.states.modify fun states => (states.insert neighbour { neighbour := state, pages }).insert state {}
    past.present.set state

/-- The blocks of the job's memory that are not as in the state that it was last in. -/
def changes (memory : @& Memory) : BaseIO (Array UInt32) := do
  let changed ← IO.mkRef #[]
  memory.forUsedPages past.presence fun page => do
    if !(← memory.isSamePage past.copy page) then
      for k in [0:64] do
        let block := 64 * page + k.toUSize
        if !(← memory.isSameBlock past.copy block) then changed.modify (·.push block.toUInt32)
  changed.get

/-- How many pages the states take, apart from the copy. -/
def stored : BaseIO Nat := return past.limit - (← past.unused.get).size

/-- Whether there is room for one more state, given its `changes` and how many bytes others have `taken`. -/
def hasRoom (changes : Array UInt32) (taken : Nat := 0) : BaseIO Bool := do
  -- The first state is only in the copy. To put two differences together, it takes some more pages.
  let added := if (← past.present.get) == 0 then 0 else changes.size / blocksPerPage
  return (← past.stored) + added + 4 + taken / 4096 ≤ past.limit

/-- Adds a state in which the memory is as it is now, and returns its number. There has to be room for its `changes`. -/
def keep (memory : @& Memory) (changes : Array UInt32) : BaseIO Nat := do
  let before ← past.present.get
  let state ← past.latest.modifyGet fun latest => (latest + 1, latest + 1)
  if before != 0 then
    let mut pages := #[]
    for start in [0:changes.size:blocksPerPage] do
      let page ← past.take
      let count := min blocksPerPage (changes.size - start)
      past.setSize page count
      for k in [0:count] do
        let block := changes[start + k]!
        past.store.write (noteCell page k) ⟨block⟩
        past.store.copyBlock (placeOf page k) past.copy block.toUSize
      pages := pages.push page
    past.states.modify (·.insert before { neighbour := state, pages })
  for block in changes do past.copy.copyBlock block.toUSize memory block.toUSize
  past.states.modify (·.insert state {})
  past.present.set state
  return state

/-- Brings the memory of the job back to a state. -/
def goBack (memory : @& Memory) (state : Nat) : BaseIO Unit := do
  past.move state
  memory.forUsedPages past.presence fun page => do
    if !(← memory.isSamePage past.copy page) then memory.copyPage page past.copy page

/-- Makes all cells of a memory zero. -/
def clear (memory : @& Memory) : BaseIO Unit := memory.forUsedPages past.presence memory.clearPage

/-- Whether the copy has a state. Then the `changes` of the job's memory are those since that state. -/
def isPresent (state : Nat) : BaseIO Bool := return (← past.present.get) == state

/-- The states that have this one for their neighbour. -/
private def around (state : Nat) : BaseIO (List Nat) :=
  return (← past.states.get).fold (init := []) fun found other { neighbour, .. } => if neighbour == state then other :: found else found

/-- Whether a state can be forgotten. It cannot if more than two others have their differences from it. -/
def isFree (state : Nat) : BaseIO Bool := do
  return (← past.around state).length ≤ if ← past.isPresent state then 2 else 1

/-- Forgets a state that `isFree`. -/
def drop (state : Nat) : BaseIO Unit := do
  if (← past.present.get) == state then
    match ← past.around state with
    | [] => past.present.set 0
    | other :: _ => past.move other
  let { neighbour, pages } := (← past.states.get).getD state {}
  match ← past.around state with
  | [] => past.unused.modify (· ++ pages)
  | other :: _ =>
    let { pages := first, .. } := (← past.states.get).getD other {}
    let pages ← past.join first pages
    past.states.modify (·.insert other { neighbour, pages })
  past.states.modify (·.erase state)

end Past

end Tex
