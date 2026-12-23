import Collab.Codec
import Collab.Document
import Store.Batch
import Store.Hex

/-!
The files behind one document: a log of every edit ever accepted, and now and then a snapshot of the
document, so that a restart need not replay the whole log.
-/

namespace Collab.Codec

instance : Codec Origin where
  bytes origin := bytes (origin.author, origin.session, origin.time)
  read input position :=
    (read input position).map fun ((author, session, time), position) =>
      ({ author, session, time }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

end Collab.Codec

namespace Store

open System (FilePath)
open Collab

section

variable {α β : Type} [Codec α] [Codec β] [DecidableEq β] [Inhabited β]

/-- What a record holds, with something at its end that there was not when the first logs were written. It is only there if it
says something, so those logs can still be read. -/
def encodeWith (value : α) (more : β) : ByteArray :=
  Codec.bytes value ++ if more = default then .empty else Codec.bytes (some more)

def decodeWith (record : ByteArray) : Option (α × β) := do
  let (value, stop) ← Codec.read record 0
  if stop = record.size then return (value, default)
  let (more, stop) ← Codec.read (α := Option β) record stop
  if stop = record.size then return (value, more.getD default) else none

theorem decodeWith_encodeWith (value : α) (more : β) : decodeWith (encodeWith value more) = some (value, more) := by
  unfold encodeWith
  split
  · next same =>
    have first := Codec.read_bytes value .empty .empty
    simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] at first
    simp [decodeWith, first, same]
  · have first := Codec.read_bytes value .empty (Codec.bytes (some more))
    have second := Codec.read_bytes (some more) (Codec.bytes value) .empty
    simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] at first second
    have isLonger : Codec.bytes (some more) ≠ .empty := fun none => by
      simpa using (Codec.size_tagged 1 (Codec.bytes more)).symm.trans (congrArg ByteArray.size none)
    simp [decodeWith, first, second, isLonger]

end

def encodeEntry (entry : Entry) : ByteArray := encodeWith (entry.origin, entry.op) entry.effect

def decodeEntry (record : ByteArray) : Option Entry :=
  (decodeWith record).map fun ((origin, op), effect) => { origin, op, effect }

theorem decode_encodeEntry (entry : Entry) : decodeEntry (encodeEntry entry) = some entry := by
  rw [decodeEntry, encodeEntry, decodeWith_encodeWith, Option.map_some]

/-- What the first `revision` edits lead to, and where in the log the edits after those begin. -/
structure Snapshot where
  revision : Revision
  offset : Nat
  draft : Draft
deriving Repr, DecidableEq, Inhabited

namespace Snapshot

def encode (snapshot : Snapshot) : ByteArray :=
  encodeWith (snapshot.revision, snapshot.offset, snapshot.draft.text.toString) snapshot.draft.review

def decode (record : ByteArray) : Option Snapshot :=
  (decodeWith record).map fun ((revision, offset, text), review) => { revision, offset, draft := .of (.ofString text) review }

theorem decode_encode (snapshot : Snapshot) : decode (encode snapshot) = some snapshot := by
  rw [decode, encode, decodeWith_encodeWith, Option.map_some]
  simp

/-- Every document starts out empty. -/
def start : Snapshot where
  revision := 0
  offset := 0
  draft := default

/-- A snapshot of a document whose log is `offset` bytes long. -/
def of (document : Document) (offset : Nat) : Snapshot where
  revision := document.revision
  offset
  draft := document.draft

/-- The document that the edits after a snapshot lead to. -/
def replay (snapshot : Snapshot) (records : Array ByteArray) : Option Document := do
  Document.load snapshot.draft (← records.mapM decodeEntry) snapshot.revision

/-- `snapshot` is what some of the first `entries` lead to. -/
structure Of (snapshot : Snapshot) (entries : List Entry) : Prop where
  revision_le : snapshot.revision ≤ entries.length
  offset_eq : snapshot.offset =
    (Log.encodeAll ((entries.take snapshot.revision).map encodeEntry)).size
  draft_eq : Collab.replay default (entries.take snapshot.revision) = some snapshot.draft

theorem start_of (entries : List Entry) : start.Of entries where
  revision_le := Nat.zero_le _
  offset_eq := by simp [start, Log.encodeAll]
  draft_eq := by simp [start, Collab.replay]

end Snapshot

theorem foldlM_accept {doc : Document} {entries : List Entry} {draft : Draft}
    (h : Collab.replay doc.draft entries = some draft) :
    ∃ found, entries.foldlM Document.accept doc = some found ∧
      found.draft = draft ∧ found.revision = doc.revision + entries.length := by
  induction entries generalizing doc with
  | nil => exact ⟨doc, rfl, by simpa [Collab.replay] using h, by simp⟩
  | cons entry entries ih =>
    rw [Collab.replay, Option.bind_eq_some_iff] at h
    obtain ⟨middle, applied, rest⟩ := h
    have accepted : doc.accept entry = some (doc.record entry middle applied) := by
      unfold Document.accept
      split
      · rename_i draft found
        obtain rfl : draft = middle := Option.some.inj (found.symm.trans applied)
        rfl
      · rename_i missing
        exact absurd (missing.symm.trans applied) (by simp)
    obtain ⟨found, folded, draft_eq, revision_eq⟩ := ih (doc := doc.record entry middle applied) rest
    refine ⟨found, ?_, draft_eq, ?_⟩
    · rw [List.foldlM_cons, accepted]
      exact folded
    · rw [revision_eq]
      show doc.start + (doc.log.push entry).size + entries.length =
        doc.start + doc.log.size + (entries.length + 1)
      rw [Array.size_push]
      exact Nat.add_right_comm (doc.start + doc.log.size) 1 entries.length

theorem mapM_decode (entries : List Entry) : (entries.map encodeEntry).toArray.mapM decodeEntry = some entries.toArray := by
  have go : (entries.map encodeEntry).mapM decodeEntry = some entries := by
    induction entries with
    | nil => rfl
    | cons entry entries ih => simp [List.mapM_cons, decode_encodeEntry, ih]
  simp [List.mapM_toArray, go]

/--
A restart brings back every edit that was on the disk, and nothing else. Say the server is killed
while it appends `last` to the log of `entries`, after any number of its bytes. Then replaying the
log from any snapshot that was taken of it gives the text that `entries` lead to and what people
suggest in it, at their revision.
-/
theorem replay_killed {entries : List Entry} {draft : Draft}
    (leads : Collab.replay default entries = some draft)
    (last : Entry) (written : Nat) (short : written < (Log.encode (encodeEntry last)).size)
    (small : ∀ entry ∈ last :: entries, (encodeEntry entry).size < 2 ^ 32)
    {snapshot : Snapshot} (taken : snapshot.Of entries) :
    let log := Log.encodeAll (entries.map encodeEntry) ++ (Log.encode (encodeEntry last)).extract 0 written
    ∃ document, snapshot.replay (Log.scan log snapshot.offset).records = some document ∧
      document.draft = draft ∧ document.revision = entries.length := by
  intro log
  let before := entries.take snapshot.revision
  let after := entries.drop snapshot.revision
  have split : entries = before ++ after := (List.take_append_drop ..).symm
  have scanned : Log.scan log snapshot.offset =
      { records := (after.map encodeEntry).toArray
        stop := snapshot.offset + (Log.encodeAll (after.map encodeEntry)).size
        damaged := false } := by
    have := Log.scan_killed (Log.encodeAll (before.map encodeEntry)) #[] (after.map encodeEntry)
      (encodeEntry last) written short (by
        intro payload member
        rcases List.mem_cons.1 member with rfl | member
        · exact small last (by simp)
        · obtain ⟨entry, inside, rfl⟩ := List.mem_map.1 member
          exact small entry (List.mem_cons_of_mem _ (List.mem_of_mem_drop inside)))
    rw [← ByteArray.append_assoc, ← Log.encodeAll_append, ← List.map_append, ← split,
      ← taken.offset_eq] at this
    simpa using this
  have rest : Collab.replay snapshot.draft after = some draft := by
    rw [split, replay_append, taken.draft_eq] at leads
    simpa using leads
  obtain ⟨document, loaded, draft_eq, revision_eq⟩ :=
    foldlM_accept (doc := .ofDraft snapshot.draft snapshot.revision) rest
  refine ⟨document, ?_, draft_eq, ?_⟩
  · rw [scanned]
    simp only [Snapshot.replay, mapM_decode, Option.bind_eq_bind, Option.bind_some, Document.load]
    simpa using loaded
  · rw [revision_eq]
    show snapshot.revision + 0 + after.length = entries.length
    rw [List.length_drop]
    exact Nat.add_sub_cancel' taken.revision_le

/-- What `DocumentFile.save` writes stays a valid snapshot, whatever is added to the log later. -/
theorem Snapshot.of_of {document : Document} {entries : List Entry} (later : List Entry)
    (leads : Collab.replay default entries = some document.draft)
    (revision : document.revision = entries.length) :
    (Snapshot.of document (Log.encodeAll (entries.map encodeEntry)).size).Of (entries ++ later) := by
  have all : (entries ++ later).take document.revision = entries := by
    rw [revision, List.take_left' rfl]
  refine ⟨?_, ?_, ?_⟩
  · show document.revision ≤ _
    rw [revision, List.length_append]
    exact Nat.le_add_right ..
  · show _ = (Log.encodeAll (((entries ++ later).take document.revision).map encodeEntry)).size
    rw [all]
    rfl
  · show Collab.replay _ ((entries ++ later).take document.revision) = some document.draft
    rw [all, leads]

/-- The files of one document, open for adding to. -/
structure DocumentFile where
  private mk ::
  private log : Disk.AppendFile
  private snapshot : FilePath

namespace DocumentFile

private def logPath (path : FilePath) : FilePath := path.addExtension "log"
private def snapshotPath (path : FilePath) : FilePath := path.addExtension "snapshot"

private def readSnapshot (path : FilePath) : IO Snapshot := do
  unless ← path.pathExists do return .start
  match Log.scan (← IO.FS.readBinFile path) 0 with
  | { records := #[record], .. } => return (Snapshot.decode record).getD .start
  | _ => return .start

private def replay (path : FilePath) (snapshot : Snapshot) (records : Array ByteArray) :
    IO Document := do
  let some document := snapshot.replay records
    | throw <| if records.all (decodeEntry · |>.isSome) then .userError s!"{path} holds an edit that does not apply"
        else Log.unknown path
  return document

/--
Reads a document and opens it. A document that has no files yet is empty. Its edits go back to the
last snapshot.
-/
def openAt (path : FilePath) : IO (Document × DocumentFile) := do
  let snapshot ← readSnapshot (snapshotPath path)
  let (log, records) ← Log.openAt (logPath path) snapshot.offset
  try
    return (← replay path snapshot records, { log, snapshot := snapshotPath path })
  catch error =>
    log.close
    throw error

/-- The same document with its edits from the first on. All that it has must be in the log. -/
def withHistory (file : DocumentFile) (document : Document) : IO Document := do
  let path := file.log.path
  let whole ← replay path .start (Log.scan (← IO.FS.readBinFile path) 0).records
  unless whole.revision = document.revision && whole.draft = document.draft do
    throw <| .userError s!"{path} does not lead to the document as it is"
  return whole

/-- Reads a document without opening it. -/
def read (path : FilePath) : IO Document := do
  unless ← (logPath path).pathExists do return ← replay path .start #[]
  let snapshot ← readSnapshot (snapshotPath path)
  let contents := Log.scan (← IO.FS.readBinFile (logPath path)) snapshot.offset
  replay path snapshot contents.records

/-- The edits after the first `revision`, or `none` if there are not as many. -/
def readSince (path : FilePath) (revision : Revision) : IO (Option (Array Entry)) := do
  let data ← if ← (logPath path).pathExists then IO.FS.readBinFile (logPath path) else pure .empty
  let some start := Log.skip data revision | return none
  let some entries := (Log.scan data start).records.mapM decodeEntry
    | throw <| .userError s!"{path} holds an edit that cannot be read"
  return some entries

def readText (path : FilePath) : IO String :=
  return (← read path).text.toString

/-- Whose edit is the last one in a log, and from when. -/
def readLastOrigin (log : FilePath) : IO (Option Origin) := do
  let last := Log.last? (← IO.FS.readBinFile log)
  return (last.bind decodeEntry).map (·.origin)

/-- Writes a new document that starts out with some edits. Returns the file, which is not synced yet. -/
def create (path : FilePath) (entries : List Entry) : IO FilePath := do
  Log.create (logPath path) (entries.map encodeEntry)
  return logPath path

/-- Whether a document has ever had these files. -/
def existsAt (path : FilePath) : BaseIO Bool :=
  (logPath path).pathExists

/-- Adds an edit. It is certain to stay once the file is synced. If this throws, nothing has changed. -/
def add (file : DocumentFile) (entry : Entry) : IO Unit :=
  file.log.write (Log.encode (encodeEntry entry))

/-- What it takes to add an edit together with something else. -/
def part (file : DocumentFile) (entry : Entry) : Batch.Part :=
  { log := file.log, records := [encodeEntry entry] }

/-- Returns once every edit that was added is on the disk. -/
def sync (file : DocumentFile) : IO Unit :=
  file.log.sync

/-- Writes a snapshot of `document`, all of whose edits must be in the log. They are on the disk before the snapshot is. -/
def save (file : DocumentFile) (document : Document) : IO Unit := do
  file.sync
  if let some offset ← file.log.size? then
    Disk.replace file.snapshot (Log.encode (Snapshot.of document offset).encode)

/-- Closes the files. They must not be used again. -/
def close (file : DocumentFile) : BaseIO Unit :=
  file.log.close

end DocumentFile

end Store
