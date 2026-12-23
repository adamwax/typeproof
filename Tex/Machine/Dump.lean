import Tex.Machine.Layout

/-!
# Saving the state

A format of TeX and a base of Metafont are files from which other jobs start. Such a file is a sequence of 32-bit numbers, the
least significant byte first. Most of them are cells copied as they are.
-/

namespace Tex

variable {ε : Type}

/-! ## Writing -/

/-- A file that is being written, by the program whose environment is an `ε`. -/
structure Dump (ε : Type) where
  private file : IO.Ref ByteArray

@[inline] private def pushInt (bytes : ByteArray) (x : Int32) : ByteArray :=
  let x := x.toUInt32
  (((bytes.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

namespace Dump

/-- An empty file. -/
def new : BaseIO (Dump ε) := return { file := ← IO.mkRef .empty }

/-- What has been written so far. -/
def bytes (out : Dump ε) : BaseIO ByteArray := out.file.get

/-- `dump_int` -/
def int (out : Dump ε) (x : Int32) : Proc ε Unit := proc do out.file.modify (pushInt · x)

/-- Writes the cells from `first` up to `stop`. -/
partial def cells (out : Dump ε) (first stop : UInt32) : Proc ε Unit := proc do
  out.file.set (← go first (← out.file.swap .empty))
where
  go (cell : UInt32) (bytes : ByteArray) : MachineM ε ByteArray := do
    if cell == stop then return bytes
    go (cell + 1) (pushInt bytes (← .readCell cell))

/-- Writes the entries of a table from `first` to `last`, of which each takes `width` cells. -/
def table (out : Dump ε) (table : Table ε) (width : UInt32) (first last : Int32) : Proc ε Unit :=
  out.cells (table.base + width * first.toUInt32) (table.base + width * (last + 1).toUInt32)

end Dump

/-! ## Reading -/

/-- A file that is being read, and the position of its next number. -/
structure Undump (ε : Type) where
  private bytes : ByteArray
  private next : IO.Ref Nat

@[inline] private def intAt (bytes : ByteArray) (k : Nat) : Int32 :=
  ⟨(bytes.get! k).toUInt32 ||| (bytes.get! (k + 1)).toUInt32 <<< 8 ||| (bytes.get! (k + 2)).toUInt32 <<< 16
    ||| (bytes.get! (k + 3)).toUInt32 <<< 24⟩

namespace Undump

def new (bytes : ByteArray) : BaseIO (Undump ε) := return { bytes, next := ← IO.mkRef 0 }

/-- `undump`: reads a number between `low` and `high`, and fails if the next one is not. -/
def int (input : Undump ε) (low high : Int32) : OptionT (MachineM ε) Int32 := do
  let k ← input.next.get
  guard (k + 4 <= input.bytes.size)
  let x := intAt input.bytes k
  guard (x >= low && x <= high)
  input.next.set (k + 4)
  return x

/-- Reads the cells from `first` up to `stop`. -/
partial def cells (input : Undump ε) (first stop : UInt32) : OptionT (MachineM ε) Unit := do
  let k ← input.next.get
  let size := 4 * (stop - first).toNat
  guard (k + size <= input.bytes.size)
  input.next.set (k + size)
  go first k
where
  go (cell : UInt32) (k : Nat) : Proc ε Unit := proc do
    if cell != stop then
      MachineM.writeCell (ε := ε) cell (intAt input.bytes k)
      go (cell + 1) (k + 4)

/-- Reads the entries of a table from `first` to `last`, of which each takes `width` cells. -/
def table (input : Undump ε) (table : Table ε) (width : UInt32) (first last : Int32) : OptionT (MachineM ε) Unit :=
  input.cells (table.base + width * first.toUInt32) (table.base + width * (last + 1).toUInt32)

end Undump

end Tex
