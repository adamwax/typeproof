import Tests.Web.Outbox

/-! What becomes of edits that the server does not take, or that it cannot save yet. -/

open Web Collab

namespace WebTests

namespace Session

/-- The disk of the server gets full, at least for some edits, or has room again. -/
def fillDisk (session : Session) (isFullFor : Option DocId → Bool := fun _ => true) : Session :=
  { session with backend := { session.backend with isFullFor } }

def clearDisk (session : Session) : Session := session.fillDisk fun _ => false

/-- How long an alarm that is set takes to come. -/
def pause? (session : Session) (alarm : Alarm) : Option Nat :=
  if session.browser.timers.contains alarm.timer then session.browser.pauses.lookup alarm.timer else none

/-- Whether the person is asked what to do with their last edits of a file. -/
def asks (session : Session) (file : String := "main.tex") : Bool :=
  session.says s!"Your last edits to “{file}” could not be saved"

def paste (session : Session) (text : String) : Session :=
  session.withNode "Source" fun node => session.dispatch .paste node (.transfer none text #[])

end Session

private def notAllowed : String := "Your role in this project does not allow that."
private def full : String := "The server cannot save. Your edits are kept."

/-- Somebody may do more or less than before while their page is open. -/
private def roleChangeTests : Check Unit := do
  let typing := (openThesis.appoint .viewer).write "a"
  let refused := (typing.serveAll.write "b").settle
  check "whoever may only read by the time an edit arrives hears why it is not there"
    (refused.asks && refused.says "You can only read that project now" && refused.notice == "You can only read this project now.") fun _ => refused.words
  expect "the page does not go on saving" (refused.says "Saving…", refused.workspace.hasUnsaved, refused.text)
    (false, false, "|" ++ mainText)
  let file := refused.click "Save as a file"
  expect "everything that they wrote is in the file for them" file.saved [("main.tex", "ab" ++ mainText)]
  let reader := (file.click "Done").settle
  expect "they are asked once" (reader.asks, reader.stored "d1", (reader.write "c").settle.stored "d1") (false, mainText, mainText)
  let editor := (reader.give .editor).settle
  expect "once they may edit again, that works at once" ((editor.write "d").settle.stored "d1", editor.notice)
    ("d" ++ mainText, "You can edit this project now.")
  let told := (openThesis.give .commenter).settle
  expect "whoever hears of it before they write has nothing to save" ((told.write "x").settle.asks, told.notice, told.says "Saved")
    (false, "You can comment on this project and suggest edits now.", true)
  expect "the same role is no news" ((openThesis.announce (.role .owner)).settle.notice) ""

  let there := ((openThesis.write "a").serveAll.lose.appoint .viewer).reconnect
  expect "an edit that the server had taken before is not refused" (there.stored "d1", there.asks) ("a" ++ mainText, false)
  let gone := ((openThesis.write "ab").click "Typeproof, all projects").appoint .viewer
  let gone := gone.settle
  check "in the list of projects, they hear of it as well" (gone.asks && gone.says notAllowed && !gone.says "are saved now")
    fun _ => gone.words
  let removed := openThesis.write "ab"
  let removed := { removed with backend := { removed.backend with projects := [] }, outgoing := [] }
  let removed := (removed.dismiss "You are not a member of this project any more.").settle
  check "whoever is taken out of the project gets their edits, too" (removed.asks && removed.says "There is no such project.")
    fun _ => removed.words
  expect "in a file" (removed.click "Save as a file").saved [("main.tex", "ab" ++ mainText)]
  expect "no mistakes with other roles" (editor.browser.mistakes ++ told.browser.mistakes ++ there.browser.mistakes ++
    gone.browser.mistakes ++ removed.browser.mistakes) #[]

/-- The server cannot save anything for a while. -/
private def fullDiskTests : Check Unit := do
  let kept := (openThesis.fillDisk.write "ab").settle
  expect "with a full disk, the page says that nothing is saved" (kept.says full, kept.says "Saving…", kept.stored "d1")
    (true, false, mainText)
  expect "the text stays as it is" (kept.text, kept.asks) ("ab|" ++ mainText, false)
  let mut waiting := kept
  let mut pauses : List Nat := []
  for _ in [0:7] do
    pauses := pauses ++ (waiting.pause? .sendAgain).toList
    let asked := waiting.ring .sendAgain
    check "while it asks again, it does not claim to be saving" (asked.says full && !asked.says "Saving…")
    waiting := asked.settle
  expect "it asks again after longer and longer" pauses [1000, 2000, 4000, 8000, 16000, 30000, 30000]
  let written := ((waiting.write "c").remote "grace" "d1" [.retain 1, .insert "G"]).settle
  let saved := (written.clearDisk.ring .sendAgain).settle
  let whole := "abc" ++ (mainText.take 1).copy ++ "G" ++ (mainText.drop 1).copy
  expect "once there is room, everything is there once" (saved.stored "d1", saved.text.replace "|" "") (whole, whole)
  expect "and the page says so" (saved.says "Saved", saved.says full, saved.pause? .sendAgain) (true, false, none)
  let again := (saved.fillDisk.write "d").settle
  expect "the next time, it does not wait longer at first" (again.pause? .sendAgain) (some 1000)

  let one := ((openThesis.fillDisk (· == some "d1")).write "ab").settle
  let two := ((((one.click "chapters").click "intro.tex").settle).write "x").settle
  expect "an edit that cannot be saved holds up no other file" (two.stored "d1", two.stored "d3", two.says full)
    (mainText, "x" ++ introText, true)
  let both := (two.clearDisk.ring .sendAgain).settle
  expect "and has its turn later" (both.stored "d1", both.says "Saved") ("ab" ++ mainText, true)

  for (how, session) in [
      ("over another connection", (kept.lose.reconnect.clearDisk.ring .sendAgain).settle),
      ("when the server is back with room", kept.lose.clearDisk.reconnect),
      ("from the next page", kept.rest.clearDisk.restart.settle)] do
    expect s!"it arrives {how}" (session.stored "d1", session.workspace.hasUnsaved) ("ab" ++ mainText, false)
    expect s!"no mistakes {how}" session.browser.mistakes #[]
  let mut connecting := kept.lose.clearDisk.ring .reconnect
  for step in [0:21] do
    let session := (connecting.ring .sendAgain).settle
    expect s!"it arrives once if the pause ends {step} steps after the page starts to connect again"
      (session.stored "d1", session.text, session.workspace.hasUnsaved) ("ab" ++ mainText, "ab|" ++ mainText, false)
    connecting := if connecting.outgoing.isEmpty then connecting.hear else connecting.serve
  expect "which it has done by then" (connecting.outgoing.length, connecting.incoming.length, connecting.stored "d1") (0, 0, "ab" ++ mainText)

  let left := ((two.fillDisk (· == some "d1")).click "Typeproof, all projects").settle
  let later := (left.ring .resend).settle
  expect "from the list of projects, it is tried after longer and longer, too" (left.pause? .resend, later.pause? .resend)
    (some 1000, some 2000)
  let session := (later.clearDisk.ring .resend).settle
  expect "until it is saved" (session.stored "d1", session.pause? .resend) ("ab" ++ mainText, none)
  let offline := ((openThesis.click "chapters").click "intro.tex").settle.cut.write "x"
  let offline := (((offline.click "main.tex").write "ab").click "Typeproof, all projects").settle
  let sent := ((offline.mend.fillDisk (· == some "d1")).ring .resend).settle
  let sent := (sent.ring .resend).settle
  expect "there, it holds up no other file either" (sent.stored "d1", sent.stored "d3") (mainText, "x" ++ introText)
  let session := (sent.clearDisk.ring .resend).settle
  expect "and arrives in the end" (session.stored "d1", session.browser.stored.length) ("ab" ++ mainText, 0)
  expect "no mistakes with a full disk" (both.browser.mistakes ++ again.browser.mistakes ++ session.browser.mistakes) #[]

/-- What is longer than a file may be. -/
private def sizeTests : Check Unit := do
  let tooLong := "A file can have at most 4194304 characters."
  let pasted := openThesis.paste ("".pushn 'x' (longestText + 1))
  expect "a text that no file has room for does not get into one" (pasted.text, pasted.notice, pasted.outgoing.length)
    ("|" ++ mainText, tooLong, 0)
  let windows := openThesis.paste ("".pushn 'x' 10 ++ "\r\n")
  expect "one from Windows has the line ends of the others" windows.text ("".pushn 'x' 10 ++ "\n|" ++ mainText)
  let line := "".pushn 'x' 79 ++ "\n"
  let text := String.join (List.replicate (longestText / 80) line) ++ "".pushn 'y' (longestText % 80)
  let session := openThesis { thesis with docs := thesis.docs.insert "d1" (.ofText (.ofString text)) }
  let held (session : Session) : Option String := session.browser.focused.map session.value
  let typed := session.write "z"
  expect "nor does another letter get into a file that is as long as it can be"
    (typed.workspace.hasUnsaved, typed.notice, held typed) (false, tooLong, held session)
  let shorter := ((typed.press "Delete").write "z").settle
  check "until something goes" ((shorter.stored "d1").startsWith "zxx" && (shorter.stored "d1").length == longestText)
  let twice := (shorter.paste "ab").settle
  expect "a paste that is a little too long changes nothing either" ((twice.stored "d1").length, twice.notice)
    (longestText, tooLong)
  expect "no mistakes with long texts" (pasted.browser.mistakes ++ twice.browser.mistakes) #[]

  let store (doc : DocId) (fileName inserted : String) : Option (String × ByteArray) := do
    let base ← thesis.docs[doc]?
    let client ← Client.ofPending doc "ada" base.revision base.draft [{ op := [.insert inserted] }]
    let edits : Unsent := { user := "ada", project := "p1", projectName := "Thesis", fileName, session := "s9", client }
    return (edits.key, edits.toBytes)
  let huge := "".pushn 'x' (largestMessage + 1)
  let left := (store "d1" "main.tex" huge).toList ++ (store "d3" "intro.tex" "ab").toList
  let session := (Session.start { thesis with user := some "ada" } "#p1" (left := left)).settle
  expect "what an earlier page has left and no connection takes holds up nothing" (session.stored "d1", session.stored "d3")
    (mainText, "ab" ++ introText)
  check "the person hears of it" (session.asks && session.says tooLong)
  let file := session.click "Save as a file"
  check "and can save it as a file" (file.saved == [("main.tex", huge ++ mainText)])
  expect "which is the end of it" ((file.click "Done").browser.stored.length, (file.click "Done").browser.mistakes) (0, #[])

/-- Whatever a person may do from one moment to the next, all that they write is on the server once, or they get it as a file. -/
private def exchangeTests : Check Unit := do
  for round in [0:150] do
    let mut session := openThesis
    let mut written := ""
    let mut files := ""
    for _ in [0:(← random 10 80)] do
      let { source, .. } := session.workspace
      match ← random 0 14 with
      | 0 | 1 | 2 | 3 | 4 =>
        if source.takesText && source.shown?.isSome && session.browser.focused == session.called "Source" then
          let c := Char.ofNat (0x4E00 + written.length)
          session := session.write (String.singleton c)
          written := written.push c
      | 5 =>
        let position ← random 0 (session.stored "d1").length
        session := session.remote "grace" "d1" [.retain position, .insert "g"]
      | 6 =>
        session := session.give (← pick #[Role.viewer, .commenter, .editor, .owner])
      | 7 => if (← random 0 2) == 0 then session := session.lose.ring .reconnect
      | 8 => session := session.fillDisk (fun _ => session.backend.isFullFor none == false)
      | 9 => session := session.ring .sendAgain
      | 10 => if (session.called "Save as a file").isSome then
          let saved := session.click "Save as a file"
          files := files ++ String.join (saved.saved.map (·.2))
          session := saved.click "Done"
      | 11 | 12 => session := session.serve
      | _ => session := session.hear
    for _ in [0:3] do
      session := (((session.clearDisk.settle.ring .reconnect).settle).ring .sendAgain).settle
    while (session.called "Save as a file").isSome do
      let saved := session.click "Save as a file"
      files := files ++ String.join (saved.saved.map (·.2))
      session := saved.click "Done"
    let arrived := (session.stored "d1").toList.filter (0x4E00 ≤ ·.toNat)
    expect s!"nothing arrives twice {round}" arrived.length arrived.eraseDups.length
    let missing := written.toList.filter fun c => !arrived.contains c && !files.contains c
    expect s!"what does not arrive is in a file {round}" missing []
    expect s!"and nothing is left to be saved {round}" (session.workspace.hasUnsaved, session.browser.mistakes) (false, #[])

def refusingTests : Check Unit := do
  roleChangeTests
  fullDiskTests
  sizeTests
  exchangeTests

end WebTests
