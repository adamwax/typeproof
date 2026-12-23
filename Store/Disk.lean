/-!
Writing files so that what was written survives a crash and a power failure.

Lean's file handles buffer writes and have no way to sync them, so this module calls the C library,
which is part of every Lean program, by binding its functions with `extern`. A path or a buffer is
passed as the address of the bytes inside the Lean object, whose layout is fixed in `lean.h`.
-/

namespace Store.Disk

open System (FilePath)

@[extern "open"] private opaque openRaw (path : USize) (flags : UInt32) : BaseIO UInt32
@[extern "close"] private opaque closeRaw (file : UInt32) : BaseIO UInt32
@[extern "write"] private opaque writeRaw (file : UInt32) (data size : USize) : BaseIO USize
@[extern "ftruncate"] private opaque truncateRaw (file : UInt32) (size : UInt64) : BaseIO UInt32
@[extern "fsync"] private opaque fsyncRaw (file : UInt32) : BaseIO UInt32
@[extern "fcntl"] private opaque fcntlRaw (file command : UInt32) : BaseIO UInt32
@[extern "getrlimit"] private opaque getLimitRaw (resource : UInt32) (limits : USize) : BaseIO UInt32
@[extern "setrlimit"] private opaque setLimitRaw (resource : UInt32) (limits : USize) : BaseIO UInt32

/-- What the C library returns when a call fails: -1. -/
private def failed : UInt32 := 0xffffffff

/-- The characters of a `lean_string_object` start at byte 32 and end with a zero. -/
@[noinline] private unsafe def openUnsafe (path : @& String) (flags : UInt32) : BaseIO UInt32 :=
  openRaw (ptrAddrUnsafe path + 32) flags

@[implemented_by openUnsafe]
private opaque openPath (path : @& String) (flags : UInt32) : BaseIO UInt32

/-- The bytes of a `lean_sarray_object` start at byte 24. -/
@[noinline] private unsafe def writeUnsafe (file : UInt32) (data : @& ByteArray) (start : USize) :
    BaseIO USize :=
  writeRaw file (ptrAddrUnsafe data + 24 + start) (data.usize - start)

/-- Writes `data` from `start` on. Returns how many bytes were written, which may not be all. -/
@[implemented_by writeUnsafe]
private opaque writeFrom (file : UInt32) (data : @& ByteArray) (start : USize) : BaseIO USize

private def readOnly : UInt32 := 0
private def appendOnly : UInt32 := if System.Platform.isOSX then 0x9 else 0x401
private def closeInChildren : UInt32 := if System.Platform.isOSX then 0x1000000 else 0x80000

/--
Waits until everything written to `file` is on the disk. On macOS `fsync` only hands the data to the
drive, which may keep it in memory, so this asks for `F_FULLFSYNC` where the file system has it.
-/
private def sync (file : UInt32) : BaseIO Bool := do
  if System.Platform.isOSX && (← fcntlRaw file 51) != failed then return true
  return (← fsyncRaw file) == 0

private def syncPathWith (sync : UInt32 → BaseIO Bool) (path : FilePath) : IO Unit := do
  let file ← openPath path.toString (readOnly ||| closeInChildren)
  if file == failed then throw <| .userError s!"cannot open {path} to sync it"
  let synced ← sync file
  discard <| closeRaw file
  unless synced do throw <| .userError s!"cannot sync {path}"

/-- Waits until a file, or the list of names in a directory, is on the disk. -/
def syncPath (path : FilePath) : IO Unit :=
  syncPathWith sync path

/--
Does `syncPath` for each of `paths`. That is faster on macOS, because the drive has to write out what it
keeps in memory only once, for the last of them.
-/
def syncAll (paths : Array FilePath) : IO Unit := do
  for path in paths.pop do
    syncPathWith (fun file => return (← fsyncRaw file) == 0) path
  if let some last := paths.back? then syncPath last

private def directoryOf (path : FilePath) : FilePath :=
  path.parent.getD "."

/-- Removes a file if it is there. -/
def remove (path : FilePath) : IO Unit :=
  try IO.FS.removeFile path
  catch
    | .noFileOrDirectory .. => pure ()
    | error => throw error

/--
Writes a file, or leaves nothing of it if that fails. It is certain to be on the disk only once it is synced.
-/
def write (path : FilePath) (data : ByteArray) : IO Unit := do
  try
    let file ← IO.FS.Handle.mk path .write
    file.write data
    -- Closing the file would write the rest too, but not tell whether that worked.
    file.flush
  catch error =>
    discard <| (IO.FS.removeFile path).toBaseIO
    throw error

/-- Whether something could not be written because there was no room for it: on the disk, in the part of it that one user may
take, for which Linux and macOS have different numbers, or in what one file may have. -/
def isFull : IO.Error → Bool
  | .resourceExhausted _ code _ | .otherError code _ => [28, 122, 69, 27].contains code
  | _ => false

/-- The error for a file that lacks its end. Not every program says so if there was no room for that. -/
def cutOff (path : FilePath) : IO.Error := .resourceExhausted path.toString 28 "the end of the file is missing"

/-- Throws if there is no room left in a folder. -/
def checkRoom (folder : FilePath) : IO Unit := do
  write (folder / "room") (.mk (.replicate 4096 0))
  remove (folder / "room")

/-- Replaces a file as a whole: after a crash it has either its old contents or all of `data`. -/
def replace (path : FilePath) (data : ByteArray) : IO Unit := do
  let next : FilePath := path.toString ++ ".new"
  try
    write next data
    syncPath next
    IO.FS.rename next path
  catch error =>
    discard <| (IO.FS.removeFile next).toBaseIO
    throw error
  syncPath (directoryOf path)

/-- Takes a folder for this program until the handle is unlocked, or returns `none` if another one has it. -/
def lock? (folder : FilePath) : IO (Option IO.FS.Handle) := do
  let lock ← IO.FS.Handle.mk (folder / "lock") .write
  return if ← lock.tryLock then some lock else none

/-- A file that only grows. Only one thread at a time may use it. -/
structure AppendFile where
  private mk ::
  path : FilePath
  private file : UInt32
  /-- The size the file should have, and how much of that is certain to be on the disk. It is `none` once something that went wrong
  could not be undone. -/
  private size : IO.Ref (Option (Nat × Nat))

namespace AppendFile

/-- Opens a file to append after its first `size` bytes, dropping any that follow. -/
def openAt (path : FilePath) (size : Nat) : IO AppendFile := do
  let isNew := !(← path.pathExists)
  if isNew then discard <| IO.FS.Handle.mk path .append
  let file ← openPath path.toString (appendOnly ||| closeInChildren)
  if file == failed then throw <| .userError s!"cannot open {path} to append to it"
  if (← path.metadata).byteSize.toNat != size then
    unless (← truncateRaw file size.toUInt64) == 0 && (← sync file) do
      discard <| closeRaw file
      throw <| .userError s!"cannot cut {path} to {size} bytes"
  if isNew then syncPath (directoryOf path)
  return { path, file, size := ← IO.mkRef (some (size, size)) }

private def writeAll (file : UInt32) (data : ByteArray) : BaseIO Bool := do
  let mut written : USize := 0
  while written < data.usize do
    let count ← writeFrom file data written
    if count == 0 || count > data.usize - written then return false
    written := written + count
  return true

private def sizes (file : AppendFile) : IO (Nat × Nat) := do
  let some sizes ← file.size.get
    | throw <| .userError s!"{file.path} is closed after a write that could not be undone"
  return sizes

/--
Writes `data` at the end, where it is certain to stay once the file is synced. If that fails, whatever part was
written is cut off again, so the file is as it was before, and this throws.
-/
def write (file : AppendFile) (data : ByteArray) : IO Unit := do
  let (size, synced) ← file.sizes
  if ← writeAll file.file data then
    file.size.set (some (size + data.size, synced))
  else
    unless (← truncateRaw file.file size.toUInt64) == 0 do file.size.set none
    throw <| .userError s!"cannot write to {file.path}"

/--
Returns once everything in the file is on the disk. If that fails, whatever was written since the last time is
cut off again, and this throws.
-/
def sync (file : AppendFile) : IO Unit := do
  let (size, synced) ← file.sizes
  if size == synced then return
  if ← Disk.sync file.file then
    file.size.set (some (size, size))
  else
    let undone := (← truncateRaw file.file synced.toUInt64) == 0 && (← Disk.sync file.file)
    file.size.set (if undone then some (synced, synced) else none)
    throw <| .userError s!"cannot write {file.path} to the disk"

/-- Writes `data` at the end and returns once it is on the disk. If that fails, the file is as it was before, and this throws. -/
def append (file : AppendFile) (data : ByteArray) : IO Unit := do
  file.write data
  file.sync

/-- The size of the file, or `none` once a failed write could not be undone. -/
def size? (file : AppendFile) : BaseIO (Option Nat) :=
  return (← file.size.get).map (·.1)

/-- Takes back everything that was appended after the first `size` bytes. -/
def cut (file : AppendFile) (size : Nat) : IO Unit := do
  if (← file.size.get) == some (size, size) then return
  unless (← truncateRaw file.file size.toUInt64) == 0 && (← Disk.sync file.file) do
    file.size.set none
    throw <| .userError s!"cannot cut {file.path} to {size} bytes"
  file.size.set (some (size, size))

/-- Releases the file. It must not be used again. -/
def close (file : AppendFile) : BaseIO Unit :=
  discard <| closeRaw file.file

end AppendFile

/-- The most files a process may have open on macOS, unless the system is set up differently. -/
private def manyFiles : UInt64 := 10240

private unsafe def allowManyFilesUnsafe : IO Unit := do
  let resource : UInt32 := if System.Platform.isOSX then 8 else 7
  -- The C library writes into this array, so it has to be one that nothing else can hold.
  let limits ← IO.getRandomBytes 16
  if (← getLimitRaw resource (ptrAddrUnsafe limits + 24)) == failed then return
  let most := (limits.extract 8 16).toUInt64LE!
  let wanted := min most manyFiles
  if (limits.extract 0 8).toUInt64LE! < wanted then
    let limits := (List.range 8).foldl (init := limits) fun limits i =>
      limits.set! i (wanted >>> (8 * i.toUInt64)).toUInt8
    discard <| setLimitRaw resource (ptrAddrUnsafe limits + 24)

/--
Lets this process have more files and connections open, as far as the system allows. Terminals on macOS
start programs with a limit of 256, and a server that reaches its limit cannot save anything.
-/
@[implemented_by allowManyFilesUnsafe]
opaque allowManyFiles : IO Unit

end Store.Disk
