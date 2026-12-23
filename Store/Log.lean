import Store.Bytes
import Store.Disk
import Store.Notes
import Store.Sha256

/-!
Logs: files of records that are only ever added to.

A record is its payload's length in 4 bytes, the first 8 bytes of the payload's SHA-256, and the
payload. A process killed while appending leaves a prefix of what it was writing, so a log is a run
of whole records and at most one cut short.
-/

namespace Store.Log

open System (FilePath)

def headerSize : Nat := 12

def checksum (payload : ByteArray) : ByteArray :=
  (sha256 payload).extract 0 8

def encode (payload : ByteArray) : ByteArray :=
  pushBigEndian .empty payload.size 4 ++ checksum payload ++ payload

/-- Records in the order they are to be read back. -/
def encodeAll (payloads : List ByteArray) : ByteArray :=
  payloads.foldl (fun out payload => out ++ encode payload) .empty

/-- What stands at some position of a log. -/
inductive Item where
  /-- A whole record, which ends at index `stop`. -/
  | record (payload : ByteArray) (stop : Nat)
  /-- The end of the log, or a record whose writing was cut short. -/
  | cut
  /-- Bytes that writing a record cannot leave behind. -/
  | damaged
deriving Inhabited

def next (data : ByteArray) (start : Nat) : Item :=
  if data.size < start + headerSize then .cut
  else
    let stop := start + headerSize + readBigEndian data start 4
    if data.size < stop then .cut
    else
      let payload := data.extract (start + headerSize) stop
      if checksum payload = data.extract (start + 4) (start + headerSize) then .record payload stop
      else .damaged

/-- A record is not empty and lies within the data. -/
theorem next_stop {data : ByteArray} {start stop : Nat} {payload : ByteArray}
    (h : next data start = .record payload stop) : start < stop ∧ stop ≤ data.size := by
  have header : headerSize = 12 := rfl
  revert h
  fun_cases next data start
  case case3 => intro h; injection h; omega
  all_goals intro h; injection h

structure Contents where
  records : Array ByteArray
  /-- Where the last whole record ends. -/
  stop : Nat
  damaged : Bool

/-- What is wrong with a log that has a whole record which means nothing to us. -/
def unknown (path : FilePath) : IO.Error :=
  .userError s!"{path} holds something that this version of Typeproof does not know. A later one has written it."

/-- Reads the records from `start` on, up to the first that is not whole. -/
def scan (data : ByteArray) (start : Nat) (records : Array ByteArray := #[]) : Contents :=
  match _found : next data start with
  | .record payload stop => scan data stop (records.push payload)
  | .cut => { records, stop := start, damaged := false }
  | .damaged => { records, stop := start, damaged := true }
termination_by data.size - start
decreasing_by have := next_stop _found; omega

/-- Where the records after the first `count` begin, or `none` if there are fewer. This does not look at what they hold. -/
def skip (data : ByteArray) (count : Nat) (start : Nat := 0) : Option Nat :=
  match count with
  | 0 => some start
  | count + 1 =>
    let stop := start + headerSize + readBigEndian data start 4
    if data.size < start + headerSize || data.size < stop then none else skip data count stop

/-- The last whole record, found by the lengths of those before it. None of them is checked. -/
def last? (data : ByteArray) : Option ByteArray :=
  let (start, stop) := go 0 0
  if stop = 0 then none else some (data.extract (start + headerSize) stop)
where
  /-- Where the last whole record begins and ends. The one before `start` begins at `last`. -/
  go (start last : Nat) : Nat × Nat :=
    let stop := start + headerSize + readBigEndian data start 4
    if data.size < start + headerSize || data.size < stop then (last, start) else go stop start
  termination_by data.size - start
  decreasing_by have : headerSize = 12 := rfl; simp_all; omega

@[simp]
theorem size_checksum (payload : ByteArray) : (checksum payload).size = 8 := by
  simp [checksum]

theorem size_encode (payload : ByteArray) : (encode payload).size = headerSize + payload.size := by
  simp [encode, headerSize, ByteArray.size_append]

theorem encodeAll_cons (payload : ByteArray) (payloads : List ByteArray) :
    encodeAll (payload :: payloads) = encode payload ++ encodeAll payloads := by
  have go (out : ByteArray) : payloads.foldl (fun out payload => out ++ encode payload) out =
      out ++ encodeAll payloads := by
    induction payloads generalizing out with
    | nil => simp [encodeAll]
    | cons first rest ih =>
      rw [encodeAll, List.foldl_cons, List.foldl_cons, ih, ih, ByteArray.empty_append,
        ByteArray.append_assoc]
  rw [encodeAll, List.foldl_cons, go, ByteArray.empty_append]

theorem encodeAll_append (before after : List ByteArray) :
    encodeAll (before ++ after) = encodeAll before ++ encodeAll after := by
  induction before with
  | nil => simp [encodeAll]
  | cons payload before ih =>
    rw [List.cons_append, encodeAll_cons, encodeAll_cons, ih, ByteArray.append_assoc]

private theorem readLength (before payload rest : ByteArray) (small : payload.size < 2 ^ 32) :
    readBigEndian (before ++ (pushBigEndian .empty payload.size 4 ++ rest)) before.size 4 =
      payload.size := by
  rw [← ByteArray.append_assoc, append_pushBigEndian, ByteArray.append_empty,
    readBigEndian_pushBigEndian]
  omega

/-- A record reads back as the payload that was written, wherever it stands. -/
theorem next_encode (before payload after : ByteArray) (small : payload.size < 2 ^ 32) :
    next (before ++ (encode payload ++ after)) before.size =
      .record payload (before.size + (encode payload).size) := by
  have size : (before ++ (encode payload ++ after)).size =
      before.size + (12 + payload.size + after.size) := by
    rw [ByteArray.size_append, ByteArray.size_append, size_encode, headerSize]
  have length : readBigEndian (before ++ (encode payload ++ after)) before.size 4 =
      payload.size := by
    rw [encode, ByteArray.append_assoc, ByteArray.append_assoc]
    exact readLength before payload _ small
  have content : (before ++ (encode payload ++ after)).extract (before.size + 12)
      (before.size + 12 + payload.size) = payload := by
    have := ByteArray.extract_middle
      (before ++ (pushBigEndian .empty payload.size 4 ++ checksum payload)) payload after
    simpa [encode, ByteArray.append_assoc, ByteArray.size_append] using this
  have sum : (before ++ (encode payload ++ after)).extract (before.size + 4) (before.size + 12) =
      checksum payload := by
    have := ByteArray.extract_middle (before ++ pushBigEndian .empty payload.size 4)
      (checksum payload) (payload ++ after)
    simpa [encode, ByteArray.append_assoc, ByteArray.size_append] using this
  simp only [next, headerSize, size, length, content, sum, size_encode]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial, Nat.add_assoc]

/-- A record whose writing was cut short is seen as that, never as damage or as a record. -/
theorem next_cut (before payload : ByteArray) (small : payload.size < 2 ^ 32) {written : Nat}
    (short : written < (encode payload).size) :
    next (before ++ (encode payload).extract 0 written) before.size = .cut := by
  rw [size_encode, headerSize] at short
  have size : (before ++ (encode payload).extract 0 written).size = before.size + written := by
    rw [ByteArray.size_append, ByteArray.size_extract, size_encode, headerSize]; omega
  rw [next, size, headerSize]
  split
  · rfl
  · have whole : (encode payload).extract 0 written =
        pushBigEndian .empty payload.size 4 ++
          (checksum payload ++ payload).extract 0 (written - 4) := by
      rw [encode, ByteArray.append_assoc, ByteArray.extract_append,
        show written = max written (pushBigEndian .empty payload.size 4).size by simp; omega,
        ByteArray.extract_zero_max_size]
      simp
    rw [whole, readLength before payload _ small]
    simp only
    rw [ite_eq_left (by omega)]

theorem scan_record {data payload : ByteArray} {start stop : Nat} (records : Array ByteArray)
    (h : next data start = .record payload stop) :
    scan data start records = scan data stop (records.push payload) := by
  rw [scan]
  split <;> simp_all

theorem scan_cut {data : ByteArray} {start : Nat} (records : Array ByteArray)
    (h : next data start = .cut) :
    scan data start records = { records, stop := start, damaged := false } := by
  rw [scan]
  split <;> simp_all

/--
What a killed append leaves is recovered exactly. If the process stops while it writes `last`, after
any number of its bytes, then reading the log gives every record written before it and nothing else,
and the next append continues right after them.
-/
theorem scan_killed (before : ByteArray) (records : Array ByteArray) (payloads : List ByteArray)
    (last : ByteArray) (written : Nat) (short : written < (encode last).size)
    (small : ∀ payload ∈ last :: payloads, payload.size < 2 ^ 32) :
    scan (before ++ (encodeAll payloads ++ (encode last).extract 0 written)) before.size records =
      { records := records ++ payloads.toArray
        stop := before.size + (encodeAll payloads).size
        damaged := false } := by
  induction payloads generalizing before records with
  | nil =>
    have none : encodeAll [] = .empty := rfl
    rw [none, ByteArray.empty_append, scan_cut _ (next_cut before last (small last (by simp)) short)]
    simp
  | cons payload payloads ih =>
    have rest := ih (before ++ encode payload) (records.push payload)
      (fun p h => small p (by grind))
    rw [encodeAll_cons, ByteArray.append_assoc,
      scan_record _ (next_encode before payload _ (small payload (by simp)))]
    rw [ByteArray.append_assoc, ByteArray.size_append] at rest
    rw [rest]
    simp [ByteArray.size_append, Nat.add_assoc]

/-- Writes a new log with these records. It is certain to be on the disk only once it is synced. -/
def create (path : FilePath) (payloads : List ByteArray) : IO Unit :=
  Disk.write path (encodeAll payloads)

/--
Opens the log at `path`, creating it if there is none, and returns the records from `start` on.

A record that was cut short is dropped: whoever wrote it was never told that it was saved. Damage of
any other kind should not happen, so the file is first copied aside, and then the log goes on after
the last good record.
-/
def openAt (path : FilePath) (start : Nat := 0) : IO (Disk.AppendFile × Array ByteArray) := do
  let data ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
  if data.size < start then
    throw <| .userError s!"{path} is shorter than {start} bytes"
  let contents := scan data start
  if contents.damaged then
    let copy := s!"{path}.damaged-{← IO.monoNanosNow}"
    Disk.replace copy data
    note s!"{path} is damaged after byte {contents.stop}. The whole file is kept as {copy}."
  return (← Disk.AppendFile.openAt path contents.stop, contents.records)

end Store.Log
