import Collab.Codec
import Store.Log

/-!
Adding to several logs at once, so that either all of it gets there or nothing.

What is to come is first written into a file of its own, the note. A server that is killed before that has changed nothing. If it is
killed later, whoever needs the logs next finishes what the note says.
-/

namespace Store.Batch

open System (FilePath)
open Collab (decode encode)

/-- What one log gets. Nobody else may add to that log until it is there. -/
structure Part where
  log : Disk.AppendFile
  records : List ByteArray
  /-- Takes it in, in memory. -/
  settle : BaseIO Unit := return

private def noteIn (folder : FilePath) : FilePath := folder / "batch"

/-- Writes down what some logs in a folder are to get. From then on, it is certain to get there. -/
def announce (folder : FilePath) (parts : Array Part) : IO Unit := do
  let heads : Array (String × Nat × Nat) ← parts.mapM fun { log, records, .. } => do
    let some path := log.path.toString.dropPrefix? s!"{folder}/" | throw <| .userError s!"{log.path} is not in {folder}"
    let some start ← log.size? | throw <| .userError s!"{log.path} cannot be written to"
    return (path.copy, start, records.length)
  Disk.replace (noteIn folder) (Log.encodeAll (encode heads.toList :: parts.toList.flatMap (·.records)))

/-- What each log is to get, by its path, and how long the log was before that. -/
private def read? (note : ByteArray) : Option (List (String × Nat × List ByteArray)) := do
  let head :: records := (Log.scan note 0).records.toList | none
  divide (← decode head) records
where
  divide : List (String × Nat × Nat) → List ByteArray → Option (List (String × Nat × List ByteArray))
    | [], records => if records.isEmpty then some [] else none
    | (path, start, count) :: heads, records => do
      guard (count ≤ records.length)
      return (path, start, records.take count) :: (← divide heads (records.drop count))

/-- Which of the `records` that a log is to get are missing yet, or `none` if what is `there` instead is something else. -/
def missing? (there records : List ByteArray) : Option (List ByteArray) :=
  if there <+: records ∨ records <+: there then some (records.drop there.length) else none

/-- Finishes what was announced for the logs in a folder, if the server was killed since. None of them may be open. -/
def finish (folder : FilePath) : IO Unit := do
  let note := noteIn folder
  unless ← note.pathExists do return
  let some parts := read? (← IO.FS.readBinFile note) | throw (Log.unknown note)
  let mut logs := #[]
  try
    for (path, start, records) in parts do
      let (log, there) ← Log.openAt (folder / path) start
      logs := logs.push (log, missing? there.toList records)
    -- If the power fails, a note can come back that was done with. The logs may have gone on since.
    if logs.all (·.2.isSome) then
      for (log, missing?) in logs do
        if let some (missing@(_ :: _)) := missing? then log.append (Log.encodeAll missing)
  finally
    for (log, _) in logs do log.close
  Disk.remove note

/--
Adds to some logs in a folder, and returns once all of it is on the disk. If that fails, none of it is there, now and after a power
failure, and this returns the error. If not even that is certain, this throws. Then the logs have to be closed, and the next `finish`
finds out.
-/
def append (folder : FilePath) (parts : Array Part) : IO (Except IO.Error Unit) := do
  let sizes ← parts.mapM (·.log.size?)
  try
    announce folder parts
    for { log, records, .. } in parts do log.append (Log.encodeAll records)
  catch error =>
    for { log, .. } in parts, size? in sizes do size?.forM log.cut
    Disk.remove (noteIn folder)
    Disk.syncPath folder
    return .error error
  Disk.remove (noteIn folder)
  for part in parts do part.settle
  return .ok ()

/-- What is there of two pieces, one after the other, once so many bytes are written. -/
private theorem extract_append_zero (one other : ByteArray) (written : Nat) :
    (one ++ other).extract 0 written = one.extract 0 written ++ other.extract 0 (written - one.size) := by
  rw [ByteArray.extract_append, Nat.zero_sub]

private theorem extract_zero_of_le {bytes : ByteArray} {written : Nat} (all : bytes.size ≤ written) : bytes.extract 0 written = bytes := by
  rw [show written = max written bytes.size by omega, ByteArray.extract_zero_max_size]

/-- Records that were not written to the end: the first ones are there as a whole, and the next one may have begun. -/
private theorem encodeAll_cut (records : List ByteArray) (written : Nat) :
    (Log.encodeAll records).extract 0 written = Log.encodeAll records ∨
    ∃ whole last rest inside, records = whole ++ last :: rest ∧ inside < (Log.encode last).size ∧
      (Log.encodeAll records).extract 0 written = Log.encodeAll whole ++ (Log.encode last).extract 0 inside := by
  induction records generalizing written with
  | nil => exact .inl (extract_zero_of_le (Nat.zero_le written))
  | cons first rest ih =>
    rw [Log.encodeAll_cons, extract_append_zero]
    by_cases short : written < (Log.encode first).size
    · refine .inr ⟨[], first, rest, written, rfl, short, ?_⟩
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt short), ByteArray.extract_same, ByteArray.append_empty]
      exact (ByteArray.empty_append ..).symm
    · rw [extract_zero_of_le (Nat.le_of_not_lt short)]
      rcases ih (written - (Log.encode first).size) with all | ⟨whole, last, after, inside, rfl, less, eq⟩
      · exact .inl (by rw [all])
      · exact .inr ⟨first :: whole, last, after, inside, rfl, less, by rw [eq, Log.encodeAll_cons, ByteArray.append_assoc]⟩

/--
Say the server is killed while it adds `records` to a log that has `before`, after any number of their bytes. Then what is missing makes
up for exactly the rest of them.
-/
theorem completes (before : ByteArray) (records : List ByteArray) (written : Nat)
    (small : ∀ record ∈ records, record.size < 2 ^ 32) :
    let log := before ++ (Log.encodeAll records).extract 0 written
    let there := Log.scan log before.size
    ∃ missing, missing? there.records.toList records = some missing ∧
      log.extract 0 there.stop ++ Log.encodeAll missing = before ++ Log.encodeAll records := by
  intro log there
  obtain all | ⟨whole, last, rest, inside, rfl, less, eq⟩ := encodeAll_cut records written
  · have scanned := Log.scan_killed before #[] records .empty 0 (by simp [Log.size_encode, Log.headerSize]) (by simpa using small)
    rw [ByteArray.extract_same, ByteArray.append_empty] at scanned
    have here : log = before ++ Log.encodeAll records := congrArg (before ++ ·) all
    refine ⟨[], ?_, ?_⟩
    · simp [there, here, scanned, missing?]
    · simp only [there, here, scanned]
      rw [← ByteArray.size_append, ByteArray.extract_zero_size]
      exact ByteArray.append_empty
  · have scanned := Log.scan_killed before #[] whole last inside less (by grind)
    have here : log = before ++ (Log.encodeAll whole ++ (Log.encode last).extract 0 inside) := congrArg (before ++ ·) eq
    refine ⟨last :: rest, ?_, ?_⟩
    · simp [there, here, scanned, missing?]
    · simp only [there, here, scanned]
      rw [← ByteArray.append_assoc, ByteArray.extract_append_eq_left (by rw [ByteArray.size_append]), Log.encodeAll_append,
        ByteArray.append_assoc]

end Store.Batch
