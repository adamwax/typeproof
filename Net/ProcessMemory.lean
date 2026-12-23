import Std.Data.HashMap

/-! How much memory processes have. A Mac tells that through `ps`, and Linux in `/proc`, because small systems have no `ps`. -/

namespace Net.Sandbox

open System (FilePath)

@[extern "getpagesize"] private opaque pageSize : BaseIO UInt32

/-- The process group and the memory in pages of the process with this line in `/proc/PID/stat`. The name of its program comes before all
that, in brackets, and can have any characters in it. -/
private def groupAndPages? (line : String) : Option (UInt32 × Nat) := do
  let fields := (((line.splitOn ") ").getLastD "").splitOn " ").toArray
  return ((← (← fields[2]?).toNat?).toUInt32, ← (← fields[21]?).toNat?)

private def readProc (groups : Array UInt32) : IO (Std.HashMap UInt32 Nat) := do
  let page := (← pageSize).toNat
  let mut sums := ∅
  for entry in ← FilePath.readDir "/proc" do
    unless entry.fileName.all Char.isDigit do continue
    -- The process may have ended since.
    let .ok line ← (IO.FS.readBinFile (entry.path / "stat")).toBaseIO | continue
    let some (group, pages) := groupAndPages? (String.fromUTF8Lossy line) | continue
    if groups.contains group then sums := sums.alter group fun sum => some (sum.getD 0 + pages * page)
  return sums

private def askPs (groups : Array UInt32) : IO (Std.HashMap UInt32 Nat) := do
  let list := ",".intercalate (groups.map toString).toList
  let listed ← IO.Process.output { cmd := "/bin/ps", args := #["-o", "pgid=,rss=", "-g", list] }
  return (listed.stdout.split '\n').fold (init := ∅) fun sums line => Id.run do
    let [group, size] := ((line.split ' ').filter (!·.isEmpty)).toList.filterMap (·.toNat?) | return sums
    return sums.alter group.toUInt32 fun sum => some (sum.getD 0 + size * 1024)

/-- The memory that each of some process groups occupies, in bytes. -/
def memoryOf (groups : Array UInt32) : IO (Std.HashMap UInt32 Nat) :=
  if System.Platform.isOSX then askPs groups else readProc groups

end Net.Sandbox
