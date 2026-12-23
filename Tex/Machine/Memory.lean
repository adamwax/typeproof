/-!
# The memory of TeX and Metafont

TeX and Metafont are Pascal programs that keep everything in global variables and in arrays of a fixed size. Both run here
on the same machine: all of their integers live in one `Memory`, as cells of 32 bits.
-/

namespace Tex

/-!
The compiler folds constant arithmetic on `UInt32` but not on `Int32`, and builds an `Int32` literal
at run time. These instances compute the same values through `UInt32`, so that something like
`glueBase + parSkipCode` compiles to a single number.
-/

@[always_inline] scoped instance (priority := high) {n : Nat} : OfNat Int32 n := ⟨⟨UInt32.ofNat n⟩⟩
@[always_inline] scoped instance (priority := high) : Add Int32 := ⟨fun a b => ⟨a.toUInt32 + b.toUInt32⟩⟩
@[always_inline] scoped instance (priority := high) : Sub Int32 := ⟨fun a b => ⟨a.toUInt32 - b.toUInt32⟩⟩
@[always_inline] scoped instance (priority := high) : Mul Int32 := ⟨fun a b => ⟨a.toUInt32 * b.toUInt32⟩⟩
@[always_inline] scoped instance (priority := high) : Neg Int32 := ⟨fun a => ⟨0 - a.toUInt32⟩⟩

@[always_inline] scoped instance : Coe Char Int32 := ⟨fun c => ⟨c.val⟩⟩

/-- The code of an ASCII character, for places where the coercion from `Char` does not apply. -/
@[always_inline, inline] def _root_.Char.code (c : Char) : Int32 := ⟨c.val⟩

@[always_inline, inline] def odd (n : Int32) : Bool := n.toUInt32 &&& 1 != 0
@[always_inline, inline] def abs (n : Int32) : Int32 := if n < 0 then -n else n

/-! ## Numbers that share a cell -/

/-- The upper half of a cell that packs two 16-bit numbers. -/
@[always_inline, inline] def upper (packed : Int32) : Int32 := ⟨packed.toUInt32 >>> 16⟩
/-- The lower half of a cell that packs two 16-bit numbers. -/
@[always_inline, inline] def lower (packed : Int32) : Int32 := ⟨packed.toUInt32 &&& 0xFFFF⟩
@[always_inline, inline] def pack (upper lower : Int32) : Int32 := ⟨upper.toUInt32 <<< 16 ||| lower.toUInt32⟩

/-- Four bytes in one cell, with `b0` uppermost, for the `four_quarters` of both programs. -/
@[always_inline, inline] def packBytes (b0 b1 b2 b3 : Int32) : Int32 :=
  ⟨b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32⟩
@[always_inline, inline] def byte0 (q : Int32) : Int32 := ⟨q.toUInt32 >>> 24⟩
@[always_inline, inline] def byte1 (q : Int32) : Int32 := ⟨(q.toUInt32 >>> 16) &&& 0xFF⟩
@[always_inline, inline] def byte2 (q : Int32) : Int32 := ⟨(q.toUInt32 >>> 8) &&& 0xFF⟩
@[always_inline, inline] def byte3 (q : Int32) : Int32 := ⟨q.toUInt32 &&& 0xFF⟩

/-! ## The cells -/

/-- Cells reserved for the globals. -/
abbrev globalCells : Nat := 2048

/--
The integer state: cells of 32 bits, which change in place. Like an `IO.Ref`, it is only read and written in order, so
nothing can hold on to an older state.
-/
opaque MemoryType : NonemptyType
def Memory : Type := MemoryType.type
instance : Nonempty Memory := MemoryType.property

namespace Memory

/-!
The cells are a piece of memory from the operating system. Their number is at byte 8, and the first cell is at byte 16. The
bytes in front of that stay zero, by which Lean knows an object that it must neither count nor free.

An index has 32 bits, and a memory has addresses for all 2³² cells, although it uses only the first ones. So no index leads
out of it, and nothing has to check one. A cell that is not in use takes up no storage. It reads as zero, and writing to it
ends the program.
-/

/--
Takes a number into the memory. `lean.h` has a function that writes 32 bits, but it returns nothing, and such a function
cannot be declared here. Lean itself calls it to change a field of an object that has one reference.
-/
private structure Carrier where
  value : UInt32
  /-- With one field only, Lean would represent the object by its field. -/
  unused : UInt32
  deriving Nonempty

@[extern "mmap"]
private opaque map (address size : USize) (protection flags file : UInt32) (offset : USize) : BaseIO Memory
@[extern "mprotect"] private opaque protect (m : @& Memory) (size : USize) (protection : UInt32) : BaseIO UInt32
@[extern "munmap"] private opaque unmap (m : Memory) (size : USize) : BaseIO UInt32
@[extern "calloc"] private opaque allocateCarrier (count size : USize) : BaseIO Carrier
@[extern "realloc", tagged_return] private opaque resize {α : Type} (x : α) (size : USize) : BaseIO Memory
@[extern "madvise"] private opaque advise (m : @& Memory) (size : USize) (advice : UInt32) : BaseIO UInt32
@[extern "lean_ptr_addr"] private opaque address (m : @& Memory) : USize
@[extern "mempcpy", tagged_return]
private opaque advance {α : Type} (to source : @& α) (size : USize) : BaseIO Memory
@[extern "memcpy", tagged_return]
private opaque copy {α : Type} (to : @& α) (source : @& Memory) (size : USize) : BaseIO Memory
@[extern "memset", tagged_return] private opaque fill (m : @& Memory) (byte : UInt32) (size : USize) : BaseIO Memory
@[extern "lean_ctor_get_uint32"] private opaque get (m : @& Memory) (offset : UInt32) : BaseIO UInt32

/--
Writes 32 bits at a byte. An object starts with the number of its references, for which the 1 comes from the characters
of a string, at byte 32. The C compiler sees that the carrier never leaves this function, so all that it keeps is the
instruction that writes the number.
-/
@[always_inline, inline] private def putAt (m : @& Memory) (offset : USize) (v : UInt32) : BaseIO Unit := do
  let one := "\x01\x00\x00\x00"
  let carrier ← allocateCarrier 1 16
  discard <| copy carrier (← advance one one 32) 4
  let carrier := { carrier with value := v }
  discard <| copy (← advance m m offset) (← advance carrier carrier 8) 4
  discard <| resize carrier 0

@[always_inline, inline] private def count (m : @& Memory) : BaseIO UInt32 := m.get 0

/-- How many bytes there are addresses for. -/
private def room : USize := 4 * 0x100000000 + 16
/-- `PROT_READ`, and that together with `PROT_WRITE`. -/
private def readOnly : UInt32 := 1
private def writable : UInt32 := 3

def free (m : Memory) : BaseIO Unit := do
  discard <| m.unmap room

/-- Has Linux take pages of 4 KB for the cells from `first` to `stop`, with `MADV_NOHUGEPAGE`. -/
private def useSmallPages (m : @& Memory) (first stop : UInt32) : BaseIO Unit := do
  let start := (4 * first.toUSize + 16 + 0xFFFF) &&& ~~~0xFFFF
  let stop := 4 * stop.toUSize + 16
  if start < stop then discard <| (← advance m m start).advise (stop - start) 15

/-- A new state in which every cell is zero. `sparse` has ranges of cells of which the job uses only few. The system counts
only what can be written as memory that is in use, so it grants the addresses even where it is strict about memory. -/
def new (count : UInt32) (sparse : List (UInt32 × UInt32) := []) : IO Memory := do
  let privateAndEmpty := if System.Platform.isOSX then 0x1002 else 0x22
  let m ← map 0 room readOnly privateAndEmpty 0xFFFFFFFF 0
  if m.address == 0 - 1 then
    throw (.userError "TeX needs 20 GB of addresses, although it uses little memory. `ulimit -v` may be in the way.")
  let size := 4 * count.toUSize + 16
  if (← m.protect size writable) != 0 then
    m.free
    throw (.userError "there is not enough memory for TeX")
  -- With `MADV_HUGEPAGE`, Linux takes pages of 2 MB, which saves a tenth of the time for a short document.
  unless System.Platform.isOSX do
    discard <| m.advise size 14
    for (first, stop) in sparse do m.useSmallPages first stop
  m.putAt 8 count
  return m

/-- Makes every cell zero. -/
def clear (m : @& Memory) : BaseIO Unit := do
  discard <| (← advance m m 16).fill 0 (4 * (← m.count).toUSize)

@[always_inline, inline] def readGlobal (m : @& Memory) (i : UInt32) : BaseIO Int32 := return ⟨← m.get (4 * i + 8)⟩
@[always_inline, inline] def writeGlobal (m : @& Memory) (i : UInt32) (v : Int32) : BaseIO Unit :=
  m.putAt (4 * i.toUSize + 16) v.toUInt32
@[always_inline, inline] def read (m : @& Memory) (i : UInt32) : BaseIO Int32 := do
  return ⟨← (← advance m m (4 * i.toUSize)).get 8⟩
@[always_inline, inline] def write (m : @& Memory) (i : UInt32) (v : Int32) : BaseIO Unit :=
  m.putAt (4 * i.toUSize + 16) v.toUInt32

/-- Whether the job has been abandoned. The last global says so. -/
@[always_inline, inline] def isHalted (m : Memory) : BaseIO Bool :=
  return (← m.readGlobal (globalCells - 1).toUInt32) != 0
@[always_inline, inline] def setHalted (m : Memory) (v : Int32) : BaseIO Unit :=
  m.writeGlobal (globalCells - 1).toUInt32 v

/-! ## Pages and blocks

`Past` compares and copies a memory in pages of 4 KB and in blocks of 64 bytes. -/

@[extern "memcmp"] private opaque compareBytes (a b : @& Memory) (size : USize) : BaseIO UInt32
@[extern "mincore"] private opaque askPresence (m : @& Memory) (size : USize) (presence : @& Memory) : BaseIO UInt32
@[extern "getpagesize"] private opaque systemPageSize : BaseIO UInt32

/-- How many pages all cells take. -/
def pageCount (m : @& Memory) : BaseIO USize := return (4 * (← m.count).toUSize + 16 + 4095) / 4096

/-- Whether a page is the same in two memories. -/
@[inline] def isSamePage (a b : @& Memory) (page : USize) : BaseIO Bool := do
  return (← compareBytes (← advance a a (4096 * page)) (← advance b b (4096 * page)) 4096) == 0

/-- Whether a block is the same in two memories. -/
@[inline] def isSameBlock (a b : @& Memory) (block : USize) : BaseIO Bool := do
  return (← compareBytes (← advance a a (64 * block)) (← advance b b (64 * block)) 64) == 0

@[inline] def copyBlock (to : @& Memory) (toBlock : USize) (source : @& Memory) (block : USize) : BaseIO Unit := do
  discard <| copy (← advance to to (64 * toBlock)) (← advance source source (64 * block)) 64

@[inline] def copyPage (to : @& Memory) (toPage : USize) (source : @& Memory) (page : USize) : BaseIO Unit := do
  discard <| copy (← advance to to (4096 * toPage)) (← advance source source (4096 * page)) 4096

/-- Makes all cells of a page zero. The first page starts with their number, which stays. -/
@[inline] def clearPage (m : @& Memory) (page : USize) : BaseIO Unit := do
  let start := if page == 0 then 16 else 4096 * page
  discard <| (← advance m m start).fill 0 (4096 * (page + 1) - start)

/-- What `mincore` says about four pages that are there, or that the system has put away. Linux only says the first. A Mac says more, some
of it about every page of a memory. -/
private def isUsed : UInt32 := 0x21212121

/-- Does something for each page that the job has written to. For that, the system says which pages of the memory are there, and
`presence` keeps it. A page that it has written to the disk is not there any more, so what it said before counts as well. If it says
nothing, every page counts. -/
@[specialize] def forUsedPages (m : @& Memory) (presence : @& Memory) (action : USize → BaseIO Unit) : BaseIO Unit := do
  let count := (← m.pageCount).toNat
  -- The system has a byte for each of its own pages, which are larger on some machines. A sandbox can keep their size from us.
  let size := (← systemPageSize).toNat
  let isTold := [4096, 16384, 65536].contains size && (← m.askPresence (4096 * count.toUSize) (← advance presence presence 16)) == 0
  let pages := if isTold then size / 4096 else 1
  let groups := count / (4 * pages) + 1
  for group in [0:groups] do
    let mut flags := isUsed
    if isTold then
      let before ← presence.read (groups + group).toUInt32
      flags := (← presence.read group.toUInt32).toUInt32 &&& isUsed ||| before.toUInt32
      if flags != 0 then presence.write (groups + group).toUInt32 ⟨flags⟩
    if flags != 0 then
      for k in [0:4 * pages] do
        let page := 4 * pages * group + k
        if page < count && (flags >>> (8 * (k / pages)).toUInt32) &&& 0xFF != 0 then action page.toUSize

/-- How many cells `forUsedPages` needs for its notes about a memory with `count` cells. -/
def presenceCells (count : UInt32) : UInt32 := count / 2048 + 16

end Memory

end Tex
