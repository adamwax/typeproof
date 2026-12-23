import Store.Accounts
import Store.DocumentFile
import Tests.Server.Check

namespace Tests.Server

open Collab
open Store
open System (FilePath)

private def checkReplace (folder : FilePath) : Checks Unit := do
  let path := folder / "whole"
  Disk.replace path "one".toUTF8
  Disk.replace path "two".toUTF8
  checkEq "a file is replaced as a whole" (← IO.FS.readFile path) "two"
  checkEq "and nothing is left beside it" ((← folder.readDir).map (·.fileName)) #["whole"]
  checkThrows "a file in a folder that is not there cannot be replaced"
    (Disk.replace (folder / "missing" / "file") "x".toUTF8)

private def damagedCopies (folder : FilePath) : IO Nat :=
  return (← folder.readDir).filter (fun entry => (entry.fileName.splitOn ".damaged-").length == 2) |>.size

private def checkLog (folder : FilePath) : Checks Unit := do
  let path := folder / "edits.log"
  let payloads := #["first".toUTF8, .empty, "third, a little longer".toUTF8]
  let (file, records) ← Log.openAt path
  check "a new log is empty" records.isEmpty
  for payload in payloads do file.append (Log.encode payload)
  file.close
  let whole ← IO.FS.readBinFile path
  let (file, records) ← Log.openAt path
  file.close
  check "a log gives back its records" (records == payloads)
  check "the last of them can be found by itself" (Log.last? whole == payloads.back? && Log.last? .empty == none)

  let kept := (Log.encodeAll (payloads.toList.take 2)).size
  let mut wrong := 0
  for size in [kept:whole.size] do
    unless Log.last? (whole.extract 0 size) == payloads[1]? do wrong := wrong + 1
    IO.FS.writeBinFile path (whole.extract 0 size)
    let (file, records) ← Log.openAt path
    let cut := (← path.metadata).byteSize.toNat
    file.append (Log.encode "next".toUTF8)
    file.close
    let (file, after) ← Log.openAt path
    file.close
    let first := payloads.extract 0 2
    unless records == first && cut == kept && after == first.push "next".toUTF8 do wrong := wrong + 1
  checkEq s!"a last record cut at any of {whole.size - kept} places is dropped, and the log goes on" wrong 0
  checkEq "a record that was cut short does not count as damage" (← damagedCopies folder) 0

  let mut missed := 0
  for index in [kept + 4:whole.size] do
    IO.FS.writeBinFile path (whole.set! index (whole.get! index ^^^ 1))
    let (warning, file, records) ← IO.FS.withIsolatedStreams (Log.openAt path)
    file.close
    unless records == payloads.extract 0 2 && !warning.isEmpty do missed := missed + 1
  checkEq "a changed bit anywhere in a record is noticed" missed 0
  checkEq "a damaged log is first copied aside" (← damagedCopies folder) (whole.size - kept - 4)

private def checkBatch (folder : FilePath) : Checks Unit := do
  let paths : Array FilePath := #[folder / "one.log", folder / "two.log"]
  let read : IO (Array ByteArray) := paths.mapM IO.FS.readBinFile
  let note := folder / "batch"
  let added := #[["first", "", "third, a little longer"], ["fourth"]].map (·.map String.toUTF8)
  for path in paths do Log.create path ["before".toUTF8]
  let before ← read
  let after := (before.zip added).map fun (log, records) => log ++ Log.encodeAll records
  let within {α : Type} (work : Array Batch.Part → IO α) : IO α := do
    let logs ← paths.mapM fun path => return (← Log.openAt path).1
    try work ((logs.zip added).map fun (log, records) => { log, records }) finally for log in logs do log.close
  let restart (logs : Array ByteArray) (noted : ByteArray) : IO (Array ByteArray) := do
    for (path, log) in paths.zip logs do IO.FS.writeBinFile path log
    IO.FS.writeBinFile note noted
    Batch.finish folder
    read
  let noted ← within fun parts => do
    Batch.announce folder parts
    IO.FS.readBinFile note
  let mut wrong := 0
  let places := (Array.range before.size).flatMap fun index =>
    (Array.range (after[index]!.size - before[index]!.size + 1)).map fun written => (index, before[index]!.size + written)
  for (index, size) in places do
    let logs := (Array.range before.size).map fun other =>
      if other < index then after[other]! else if other == index then after[other]!.extract 0 size else before[other]!
    unless (← restart logs noted) == after && !(← note.pathExists) do wrong := wrong + 1
  checkEq s!"what was announced is finished after a stop at any of {places.size} places" wrong 0
  let more := after.map (· ++ Log.encode "later".toUTF8)
  check "if the note comes back later, that changes nothing" ((← restart more noted) == more)
  let other := before.map (· ++ Log.encode "other".toUTF8)
  check "nor does it if the logs have gone on without that" ((← restart other noted) == other)
  for (path, log) in paths.zip before do IO.FS.writeBinFile path log
  let saved ← within (Batch.append folder)
  check "without a stop, all of it is there and the note is gone" <|
    saved matches .ok _ && (← read) == after && !(← note.pathExists)

private def origin : Origin := { author := "ada", session := "s", time := 1 }

private def textOf (path : FilePath) (whole := false) : IO (String × Review × Revision) := do
  let (document, file) ← DocumentFile.openAt path
  try
    let document ← if whole then file.withHistory document else pure document
    return (document.text.toString, document.draft.review, document.revision)
  finally file.close

private def checkDocuments (folder : FilePath) : Checks Unit := do
  let path := folder / "document"
  let (document, file) ← DocumentFile.openAt path
  let mut document := document
  let mut saved := 0
  for i in [0:1200] do
    let length := document.text.length
    let at' ← IO.rand 0 length
    let op : Op := if i % 5 == 4 && at' < length then [.retain at', .delete 1]
      else [.retain at', .insert (if i % 7 == 0 then "é😀" else s!"{i} ")]
    let effect : Effect := if i % 3 == 0 then .made (.suggest s!"{i / 9}" false []) else default
    let some next := document.accept { origin, op, effect } | throw <| .userError "the edit does not apply"
    document := next
    file.add { origin, op, effect }
    if i == 700 then
      file.save document
      saved := document.revision
  file.close
  let expected := (document.text.toString, document.draft.review, document.revision)
  check "people suggest something in it" (document.draft.review.any (·.isStruck))
  let snapshot := path.addExtension "snapshot"
  checkEq "a document comes back from its last snapshot and the edits since" (← textOf path) expected
  checkEq "and the same from all of its edits" (← textOf path (whole := true)) expected
  let (reopened, file) ← DocumentFile.openAt path
  file.close
  checkEq "only the edits since the snapshot are replayed" reopened.start saved
  checkEq "its text can be read without opening it" (← DocumentFile.readText path) expected.1
  IO.FS.writeBinFile snapshot ((← IO.FS.readBinFile snapshot).extract 0 50)
  checkEq "a broken snapshot is not used" (← textOf path) expected
  IO.FS.removeFile snapshot
  checkEq "and none is needed" (← textOf path) expected

  let (last, file) ← DocumentFile.openAt path
  file.save last
  file.close
  let log := path.addExtension "log"
  let whole ← IO.FS.readBinFile log
  IO.FS.writeBinFile log (whole.set! 100 (whole.get! 100 ^^^ 1))
  checkThrows "a history with damage in it is not shown" (textOf path (whole := true))
  checkEq "and that leaves the text as it is" (← textOf path) expected

  let openFiles : IO Nat := return (← FilePath.readDir "/dev/fd").size
  let wrong := folder / "wrong"
  IO.FS.writeBinFile (wrong.addExtension "log") <|
    Log.encode (encodeEntry { origin, op := [.retain 5] })
  let before ← openFiles
  checkThrows "an edit that does not apply is noticed" (textOf wrong)
  checkEq "and the file is closed again" (← openFiles) before

private def checkAccounts (folder : FilePath) : Checks Unit := do
  let path := folder / "accounts.log"
  let openIt := Journal.openAt path ({} : Accounts) Accounts.change
  let accounts ← openIt
  let password ← PasswordHash.make "correct horse"
  check "a password is recognized" (password.accepts "correct horse")
  check "another is not" (!password.accepts "correct horsf" && !password.accepts "")
  check "a name that nobody has accepts nothing" (!PasswordHash.decoy.accepts "")
  let results ← [
    .register "ada" password, .register "ben" password, .register "ada" password,
    .createProject "p" "Thesis" "ada", .createProject "p" "Again" "ben", .createProject "q" "None" "zoe",
    .setRole "p" "ben" .editor, .setRole "p" "zoe" .editor, .setRole "p" "ada" .viewer,
    .removeMember "p" "ada", .setRole "p" "ben" .owner, .removeMember "p" "ada",
    .logIn "one" { user := "ada", time := 0 }, .logIn "none" { user := "zoe", time := 0 },
    .logIn "two" { user := "ben", time := Login.lifetime }].mapM fun change =>
      (accounts.change change : IO Bool)
  checkEq "only changes that make sense are made" results
    [true, true, false, true, false, false, true, false, false, false, true, true, true, false, true]
  accounts.close
  let again ← openIt
  let state ← again.value
  again.close
  checkEq "they are still there after a restart"
    (state.membersOf "p", state.projectsOf "ben", state.projectsOf "ada")
    ([{ user := "ben", role := .owner }], [{ id := "p", name := "Thesis", role := .owner }], [])
  checkEq "a login ends after thirty days" (state.userOf? "two" (2 * Login.lifetime)) none
  checkEq "and not before" (state.userOf? "two" (2 * Login.lifetime - 1)) (some "ben")
  checkEq "logins that ended are forgotten" state.logins.size 1
  check "a grant takes a role that covers it" <|
    (state.grant? "ben" "p" .editor).isSome && (state.grant? "ada" "p" .viewer).isNone
  let log ← IO.FS.readBinFile path
  IO.FS.writeBinFile path (log ++ Log.encode ⟨#[255]⟩)
  checkThrows "what only a later version can have written keeps an older one from starting" openIt
  checkEq "and stays as it is" (← IO.FS.readBinFile path).size (log.size + 13)

/-- Checks what is on the disk after ordinary writes, cut-off writes, and damage. -/
def storage : Checks Unit := do
  for part in [checkReplace, checkLog, checkBatch, checkDocuments, checkAccounts] do
    let folder ← IO.FS.createTempDir
    try part folder finally IO.FS.removeDirAll folder

end Tests.Server
