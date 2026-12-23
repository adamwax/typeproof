import Tests.Web.Focus
import Tests.Web.Refusing
import Tests.Web.Touch

/-! Edits that wait in the browser's storage, when its disk is slow or has no room, and what the page says about them. -/

open Web Collab

namespace WebTests

namespace Session

def withDisk (session : Session) (disk : Disk) : Session := { session with browser := { session.browser with disk } }

/-- What the browser's storage has of a text, as another page would read it. -/
def keeps (session : Session) (doc : DocId := "d1") : Option String :=
  session.browser.stored.findSome? fun (_, data) =>
    (Unsent.ofBytes data).bind fun edits => if edits.client.doc == doc then some edits.client.text.toString else none

/-- Whether the page says that it can be closed, if it says anything about that. -/
def saysKept (session : Session) : Option Bool :=
  if session.says "Your edits are kept." then some true
  else if session.says "Keep this page open." then some false
  else none

end Session

private def slowThesis (backend : Backend := thesis) : Session := (openThesis backend).withDisk .slow

/-- When edits get into the storage, and what the page says until then. -/
private def keepingTests : Check Unit := do
  let first := openThesis.cut.write "a"
  expect "without the server the first letter is stored at once" (first.keeps, first.saysKept) (some ("a" ++ mainText), some true)
  let second := first.write "b"
  expect "the next ones wait for each other" (second.keeps, second.saysKept) (some ("a" ++ mainText), some false)
  expect "half a second" (second.rest.keeps, second.rest.saysKept) (some ("ab" ++ mainText), some true)
  let online := openThesis.write "a"
  expect "with the server the first one waits, too" online.keeps none
  expect "unless the connection is lost" (online.cut.keeps, online.cut.saysKept) (some ("a" ++ mainText), some true)
  expect "without edits nothing is missing" (openThesis.cut.saysKept, openThesis.cut.browser.stored.length) (some true, 0)
  let commenting := (((openThesis.cut.press "ArrowRight" { shift := true }).press "m" { command := true, alt := true }).insert "Hm")
  expect "a comment that is not sent is only on the page" commenting.saysKept (some false)

  let slow := slowThesis.cut.write "a"
  expect "nothing is kept as long as the disk is at it" (slow.keeps, slow.saysKept) (none, some false)
  expect "and then it is" (slow.turn.keeps, slow.turn.saysKept) (some ("a" ++ mainText), some true)
  let more := "bcdefgh".toList.foldl (init := slow) fun session c =>
    let session := (session.write (String.singleton c)).rest
    { session with browser := if session.browser.writing.length == 1 then session.browser else session.browser.mistake "writes queue up" }
  expect "what comes meanwhile waits" (more.keeps, more.saysKept) (none, some false)
  expect "a write that is done has only what there was before" (more.turn.keeps, more.turn.saysKept) (some ("a" ++ mainText), some false)
  expect "but the next one has everything" (more.turn.turn.keeps, more.turn.turn.saysKept) (some ("abcdefgh" ++ mainText), some true)
  expect "and is the last" more.turn.turn.browser.writing.length 0
  let hidden := more.hide
  expect "a page that may go away does not wait" (hidden.browser.writing.length, hidden.turn.saysKept) (2, some false)
  expect "until everything is stored" (hidden.turn.turn.saysKept, hidden.turn.turn.keeps) (some true, some ("abcdefgh" ++ mainText))

  let back := (more.mend.ring .reconnect).settle
  expect "the server can be faster" (back.stored "d1", back.says "Saved") ("abcdefgh" ++ mainText, true)
  let done := back.rest.turnAll
  expect "then nothing stays in the storage" (done.browser.stored.length, done.browser.writing.length) (0, 0)
  let again := ((back.rest.cut.write "x").rest).turnAll
  expect "and the next edit gets there" (again.keeps, again.saysKept) (some ("abcdefghx" ++ mainText), some true)
  for session in [first, second, online, commenting, more, hidden, done, again] do
    expect "no mistakes with the storage" session.browser.mistakes #[]
  for (moment, session, isNeeded) in [("without edits", openThesis, false), ("while an edit is on its way", openThesis.write "a", true),
      ("once the server has it", (openThesis.write "a").settle, false), ("offline once the browser has it", first, false),
      ("offline before it has the last letter", second, true), ("with a comment that is not sent", commenting, true),
      ("while the disk is at it", slow, true), ("and then", slow.turn, false)] do
    expect s!"the browser asks before the page goes away: {moment}" session.host.app.isNeeded isNeeded

/-- A browser that has no room, or may keep nothing. -/
private def fullTests : Check Unit := do
  let full := (openThesis.withDisk .full).cut.write "a"
  expect "what the browser cannot store is only on the page" (full.saysKept, full.host.app.isNeeded) (some false, true)
  let more := (full.write "b").rest
  expect "however often it is asked" (more.saysKept, more.browser.dropped.length) (some false, 2)
  let room := more.withDisk .fast
  expect "once there is room, the next edit finds it" ((room.write "c").rest.keeps, (room.write "c").rest.saysKept)
    (some ("abc" ++ mainText), some true)
  expect "or the next try to reach the server" ((room.ring .reconnect).settle.keeps, (room.ring .reconnect).settle.saysKept)
    (some ("ab" ++ mainText), some true)
  expect "or somebody who closes the page" (room.hide.keeps, room.hide.saysKept) (some ("ab" ++ mainText), some true)
  let back := (more.mend.ring .reconnect).settle
  expect "with the server everything is as ever" (back.stored "d1", back.says "Saved", back.host.app.isNeeded) ("ab" ++ mainText, true, false)

  let old := ((openThesis.withDisk .full).update.write "ab").reconnect.ring .reload
  check "the page does not load itself again then" (!old.isLeaving && old.says staleWords && old.host.app.isNeeded)
  expect "and one can write on" ((old.write "c").text, (old.write "c").saysKept) ("abc|" ++ mainText, some false)
  for session in [more, back, old, (back.withDisk .fast).rest] do
    expect "no mistakes without room" session.browser.mistakes #[]

/-- A server that has no room. The page makes the same promise then as without a connection. -/
private def stalledTests : Check Unit := do
  let stalled := (slowThesis.fillDisk.write "ab").settle
  check "the page does not say that edits are kept because the server cannot save them"
    (stalled.says "The server cannot save. Keep this page open." && stalled.host.app.isNeeded) fun _ => stalled.words
  expect "it stores them at once" (stalled.browser.writing.length, stalled.keeps) (1, none)
  let kept := stalled.turn
  check "and then says so" (kept.says "The server cannot save. Your edits are kept." && !kept.host.app.isNeeded) fun _ => kept.words
  expect "what is stored has everything" kept.keeps (some ("ab" ++ mainText))
  let more := kept.write "c"
  expect "the next letter is not kept yet" (more.saysKept, more.rest.turn.saysKept, more.rest.turn.keeps)
    (some false, some true, some ("abc" ++ mainText))
  let both := (slowThesis.withDisk .full).fillDisk.write "ab" |>.settle
  expect "if the browser has no room either, the page has to stay" (both.saysKept, both.host.app.isNeeded) (some false, true)
  let again := (both.withDisk .fast).ring .sendAgain |>.settle
  expect "until one of them has room" (again.saysKept, again.keeps) (some true, some ("ab" ++ mainText))
  let saved := (kept.clearDisk.ring .sendAgain).settle.turnAll.rest.turnAll
  expect "in the end the server has them" (saved.stored "d1", saved.says "Saved", saved.browser.stored.length) ("ab" ++ mainText, true, 0)
  let left := ((((openThesis twoProjects).withDisk .full).fillDisk.write "ab").settle.click "Typeproof, all projects").settle
  let alone := "Your last edits to “main.tex” are only on this page. Keep it open until they are sent."
  check "whoever leaves the project hears of it, too" (left.says alone && left.host.app.isNeeded) fun _ => left.words
  let room := (left.withDisk .fast).ring .resend |>.settle
  expect "until the browser has room" (room.says alone, room.keeps, room.host.app.isNeeded) (false, some ("ab" ++ mainText), false)
  for session in [more.rest.turnAll, both, again, saved, left, room] do
    expect "no mistakes when nobody has room" session.browser.mistakes #[]

/-- Leaving a project before its edits are stored. -/
private def partingTests : Check Unit := do
  let kept := "Your last edits are kept in this browser, and are sent once you are back online."
  let alone := "Your last edits to “main.tex” are only on this page. Keep it open until they are sent."
  let left := ((slowThesis twoProjects).cut.write "ab").click "Typeproof, all projects"
  check "nobody hears that edits are kept before they are" (!left.says kept && left.host.app.isNeeded)
  check "then they do" (left.turnAll.says kept && !left.turnAll.host.app.isNeeded)
  let fast := left.mend.settle
  check "unless the server has them by then" (!fast.turnAll.says kept && fast.turnAll.says "are saved now" && fast.stored "d1" == "ab" ++ mainText)
  let full := (((openThesis twoProjects).withDisk .full).cut.write "ab").click "Typeproof, all projects"
  check "what is only on the page is said as well" (full.says alone && !full.says kept && full.host.app.isNeeded)
  check "for as long as it is true" ((full.ring .closeNotice).says alone)
  check "in another project, too" ((full.click "Notes").says alone)
  let room := ((full.withDisk .fast).ring .resend).settle
  check "there can be room later" (!room.says alone && !room.host.app.isNeeded && room.keeps == some ("ab" ++ mainText))
  let sent := full.mend.settle
  expect "or the server is back" (sent.stored "d1", sent.says alone, sent.host.app.isNeeded) ("ab" ++ mainText, false, false)
  for session in [left.turnAll, fast.turnAll, full, room, sent] do
    expect "no mistakes when somebody leaves" session.browser.mistakes #[]

/-- Pages that are closed while edits are on their way to the disk. -/
private def closingTests : Check Unit := do
  for disk in [Disk.fast, .slow] do
    let slow := disk == .slow
    let start := openThesis.withDisk disk
    for (how, session) in [("at once", start.cut.write "one two"), ("after a while", ((start.cut.write "one").rest.write " two").rest),
        ("before anybody notices that the connection is gone", { start with isCut := true }.write "one two")] do
      let asked := session.hide
      check s!"two writes are enough {how}, {slow}" (asked.browser.writing.length ≤ 2)
      let next := (session.mend.close).settle
      expect s!"whoever closes the page {how} loses nothing, {slow}" (next.stored "d1", next.browser.mistakes) ("one two" ++ mainText, #[])
    let word := (start.cut.retype 0 "" (kinds := [.compositionStart])).retype 0 "né"
    expect s!"not even a word that a keyboard is still composing, {slow}" (word.mend.close.settle.stored "d1") ("né" ++ mainText)

/-- The text without anything that people suggest in it. -/
private def original (session : Session) : String :=
  String.ofList ((session.backend.docs["d1"]?).getD default).draft.original

/-- What people suggest is stored like everything else that they write, and stays a suggestion. -/
private def suggestedTests : Check Unit := do
  let start := (openThesis twoProjects).click "Suggest"
  let typed := (start.cut.write "one two").rest
  expect "what somebody suggests offline is kept" (typed.keeps, typed.saysKept, typed.host.app.isNeeded)
    (some ("one two" ++ mainText), some true, false)
  for (place, fragment) in [("in the same project", "#p1"), ("in another one", "#p2"), ("in the list of projects", "")] do
    let next := (typed.mend.close fragment).settle
    expect s!"and the next page sends it as a suggestion {place}" (next.stored "d1", original next, next.browser.mistakes)
      ("one two" ++ mainText, mainText, #[])
  let struck := ((start.cut.press "Delete").rest.mend.close).settle
  expect "so it does with what they strike out" (struck.stored "d1", original struck) ((mainText.drop 1).copy, mainText)

/-- Whether the page promises that nothing of a text is lost any more. -/
private def promises (session : Session) : Bool := session.host.app.page.workspace?.any fun workspace =>
  match workspace.connection with
  | .online => !workspace.hasUnsaved || workspace.isStalled && workspace.isKept
  | .offline _ => workspace.isKept
  | .connecting => false

/-- Whatever the disk and the connection do: everything that somebody has written arrives once, if they close their pages as people do.
If a page breaks down, only what it has not promised to keep can be missing. -/
private def promiseTests : Check Unit := do
  for round in [0:200] do
    let breaks := round % 2 == 1
    let mut session := slowThesis twoProjects
    let mut written := ""
    let mut suggested : List Char := []
    let mut promised : List Char := []
    for _ in [0:(← random 10 80)] do
      let { source, .. } := session.workspace
      let canWrite := source.shown?.any (·.doc == "d1") && source.canWrite && session.browser.focused.isSome
      match ← random 0 25 with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        if canWrite then
          let c := Char.ofNat (0x4E00 + written.length)
          session := session.write (String.singleton c)
          written := written.push c
          if source.suggests then suggested := c :: suggested
      | 6 | 7 => session := session.rest
      | 8 | 9 | 10 => session := session.turn
      | 11 => session := if session.isCut then session.mend else session.cut
      | 12 => session := (session.ring .reconnect).ring .resend
      | 13 => if (← random 0 2) == 0 then
          let fragment ← pick #["", "#p1", "#p2"]
          session := if breaks then session.restart fragment else session.close fragment
      | 14 => if (← random 0 2) == 0 && session.host.app.page.workspace?.isSome then
          session := session.click "Typeproof, all projects"
      | 15 => if session.host.app.page.projects?.isSome && session.says "Thesis" then session := session.click "Thesis"
      | 16 | 17 | 18 | 19 => session := session.serve
      | 20 =>
        let wasFull := session.backend.isFullFor none
        session := (session.fillDisk fun _ => !wasFull).ring .sendAgain
      | 21 => if canWrite then session := session.click (if source.suggests then "Edit" else "Suggest")
      | _ => session := session.hear
      if promises session then
        promised := (promised ++ (session.text.toList.filter (0x4E00 ≤ ·.toNat))).eraseDups
      if let some isKept := session.saysKept then
        expect s!"the browser asks if the page has to stay open {round}" session.host.app.isNeeded
          (!isKept || !session.host.app.outbox.isKept)
      let queue := session.browser.writing.map (·.2.1)
      check s!"the storage never has a long way to go {round}" (queue.all fun name => queue.count name ≤ 3) fun _ => reprStr queue
    session := session.mend.clearDisk.withDisk .fast
    session := session.turnAll
    for _ in [0:4] do
      session := (((session.settle.ring .reconnect).settle.ring .sendAgain).settle.ring .resend).settle.ring .closeNotice
    session := session.settle.rest.settle
    let arrived := (session.stored "d1").toList.filter (0x4E00 ≤ ·.toNat)
    let expected := if breaks then written.toList.filter fun c => promised.contains c || arrived.contains c else written.toList
    expect s!"everything arrives once {round}" (arrived.mergeSort (·.toNat ≤ ·.toNat)) expected
    expect s!"as it was written {round}" ((original session).toList.filter (0x4E00 ≤ ·.toNat)) (arrived.filter (!suggested.contains ·))
    expect s!"and the storage is empty {round}" session.browser.stored.length 0
    expect s!"no mistakes {round}" session.browser.mistakes #[]

def storingTests : Check Unit := do
  keepingTests
  fullTests
  stalledTests
  partingTests
  closingTests
  suggestedTests
  promiseTests

end WebTests
