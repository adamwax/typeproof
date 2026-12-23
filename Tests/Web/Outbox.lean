import Tests.Web.Client

/-! Edits that the server has not confirmed when the page goes away or its project is closed. -/

open Web Collab

namespace WebTests

namespace Session

/-- Another page opens in the same browser, in a window of its own or in this one. -/
private def reopen (session : Session) (fragment : String) (note : Option ByteArray := none) (isHere : Bool := false) : Session :=
  let { browser, backend, left, isCut, .. } := session
  let next := Session.start { backend with visitors := [] } fragment (left := browser.stored ++ left) (note := note)
    (settings := browser.kept)
  let { disk, remembered, own, .. } := browser
  { next with isCut, browser := { next.browser with disk, remembered, own := if isHere then own else none } }

/-- The page is gone at once, and another one opens. The storage ends what it was at, and nothing more. -/
def restart (session : Session) (fragment : String := "#p1") : Session :=
  { session with browser := session.browser.turn.1 }.reopen fragment

/-- The browser tells the page that it is about to go away. The page can still ask for something. -/
def hide (session : Session) : Session :=
  [EventKind.beforeUnload, .pageHide].foldl (init := session) fun session kind =>
    session.happen (.dom kind NodeId.window NodeId.document .none)

/-- The person closes the page and opens another one. -/
def close (session : Session) (fragment : String := "#p1") : Session := session.hide.turnAll.reopen fragment

/-- The person has the browser load the page again. -/
def reload (session : Session) (fragment : String := "#p1") : Session := session.hide.turnAll.reopen fragment (isHere := true)

/-- A server with another build of the client takes the place of the one before. -/
def update (session : Session) : Session :=
  { session with backend := { session.backend with build := session.backend.build + 1 } }.lose

/-- Whether the browser was asked to load the page again. -/
def isLeaving (session : Session) : Bool := session.browser.note.isSome

/-- The browser loads the page again if it was asked to, once everything is stored. Something on the way can keep the old page. -/
def renew (session : Session) (isKept : Bool := false) : Session :=
  let session := session.turnAll
  match session.browser.note with
  | none => session
  | some note =>
    let fragment := (session.host.destination.map (·.fragment)).getD ""
    { session.reopen fragment (note := some note) (isHere := true) with
      build := if isKept then session.build else session.backend.build }

def cut (session : Session) : Session := { session with isCut := true }.lose

def mend (session : Session) : Session := { session with isCut := false }

/-- An alarm comes, if it is set. -/
def ring (session : Session) (alarm : Alarm) : Session :=
  if session.browser.timers.contains alarm.timer then
    let timers := session.browser.timers.erase alarm.timer
    { session with browser := { session.browser with timers } }.happen (.timer alarm.timer)
  else session

/-- Waits long enough for the browser's storage to have every edit. -/
def rest (session : Session) : Session := session.ring .storeEdits

def notice (session : Session) : String := session.host.app.notice.getD ""

/-- What was saved as files on the person's computer. -/
def saved (session : Session) : List (String × String) :=
  session.browser.other.toList.filterMap fun
    | .download name _ data => some (name, String.fromUTF8Lossy data)
    | _ => none

end Session

/-- What the page says when loading it again did not help. -/
def staleWords : String := "Typeproof was updated, but this page is still the old one."

def twoProjects : Backend := { thesis with
  projects := [{ id := "p1", name := "Thesis", role := .owner }, { id := "p2", name := "Notes", role := .owner }] }

/-- Edits as a page of an earlier build stored them. Every later build has to read them. -/
def storedBefore : ByteArray := ⟨#[4, 110, 195, 169, 10, 2, 100, 49, 172, 2, 2, 2, 0, 1, 1, 2, 195, 169, 3, 0, 2, 1, 1, 10, 2,
  1, 3, 97, 100, 97, 2, 112, 49, 6, 84, 104, 101, 115, 105, 115, 8, 109, 97, 105, 110, 46, 116, 101, 120, 2, 115, 49]⟩

/-- What a later one stored behind that: an answer to a comment. -/
def saidBefore : ByteArray := ⟨#[1, 4, 115, 49, 45, 49, 1, 99, 1, 4, 87, 104, 121, 63, 0, 0, 0, 1, 110, 1]⟩

/-- What the page stores can be read by the next one, whichever build that is. -/
def storageTests : Check Unit := do
  let fields : Unsent → List String × List Unsaid × Client := fun { user, project, projectName, fileName, session, client, unsaid } =>
    ([user, project, projectName, fileName, session], unsaid, client)
  -- Nobody knows any more what the second edit has deleted.
  let client : Client := {
    doc := "d1", user := "ada", revision := 300, base := { text := .ofString "n\uFFFD" }, text := .ofString "né\n"
    pending := [{ op := [.retain 1, .insert "é"] }, { op := [.retain 2, .insert "\n", .delete 1] }] }
  let names := ["ada", "p1", "Thesis", "main.tex", "s1"]
  let unsaid : Unsaid := { id := "s1-1", comment := "c", deed := .answer "Why?", words := "n" }
  expect "what an earlier build stored can be read" ((Unsent.ofBytes storedBefore).map fields) (some (names, [], client))
  expect "also with a comment" ((Unsent.ofBytes (storedBefore ++ saidBefore)).map fields) (some (names, [unsaid], client))
  let id : SuggestionId := { author := "ben", name := "1" }
  let base : Collab.Draft := .of (.ofString "One two.") [.here 4 none, .struck "and " { id, time := 5 } none, .here 3 (some { id, time := 5 })]
  let suggest (op : Op) (name : String) : Submission := { op, manner := .suggest name false [] }
  let client := Client.ofPending "d1" "ada" 7 base [suggest [.retain 4, .delete 3] "s1-2", suggest [.insert "é"] "s1-3"]
  let edits : Option Unsent := client.map fun client =>
    { user := "ada", project := "p1", projectName := "Thesis", fileName := "main.tex", session := "s1", client, unsaid := [unsaid] }
  check "suggestions are there to store" (edits.any (·.client.review.ids.eraseDups.length == 3))
  expect "and they can be read as well" ((edits.bind fun edits => Unsent.ofBytes edits.toBytes).map fields) (edits.map fields)

/-- What survives when the page goes away. -/
def survivalTests : Check Unit := do

  let offline := ((openThesis twoProjects).cut.write "ab").rest.write "c"
  expect "half a second after an edit it is stored" offline.browser.stored.length 1
  let expected := "ab" ++ mainText
  for (where_, fragment) in [("in the same project", "#p1"), ("in another project", "#p2"), ("in the list of projects", "")] do
    let session := (offline.mend.restart fragment).settle
    expect s!"what was stored arrives after a reload {where_}" (session.stored "d1") expected
    expect s!"which the person hears {where_}" session.notice "Your last edits to “main.tex” in “Thesis” are saved now."
    expect s!"and nothing is left in the storage {where_}" (session.browser.stored.length, session.host.sockets.length)
      (0, if fragment.isEmpty then 0 else 1)
    expect s!"no mistakes {where_}" session.browser.mistakes #[]
  let session := (offline.rest.mend.restart).settle
  expect "all of it, after another half second" (session.stored "d1") ("abc" ++ mainText)
  expect "and it is on screen" (session.text.replace "|" "") ("abc" ++ mainText)

  let session := (((openThesis.write "ab").serveAll.cut.write "c").rest.mend.restart).settle
  expect "an edit whose answer got lost is not made twice" (session.stored "d1") ("abc" ++ mainText)
  let session := ((openThesis.write "ab").rest.settle.write "c").serveAll.mend.restart.settle
  expect "nor is one that the storage did not hear about any more" (session.stored "d1") ("abc" ++ mainText)

  let session := offline.rest.remote "grace" "d1" [.retain 1, .insert "GRACE"]
  let session := session.mend.restart.settle
  expect "edits of others stay" (session.stored "d1") ("abc" ++ (mainText.take 1).copy ++ "GRACE" ++ (mainText.drop 1).copy)

  let session := (((openThesis.click "chapters").click "intro.tex").settle.cut.write "x").click "main.tex"
  let session := (session.write "y").rest.mend.restart.settle
  expect "several files" (session.stored "d1", session.stored "d3") ("y" ++ mainText, "x" ++ introText)

  let still := (((openThesis.cut.write "a").rest.restart).settle.ring .resend).settle
  check "without the server they stay stored" (still.browser.stored.length == 1 && still.stored "d1" == mainText)
  let again := (still.mend.ring .reconnect).settle
  expect "until it is back" (again.stored "d1", again.browser.stored.length) ("a" ++ mainText, 0)
  let later := still.restart.settle.mend.restart.settle
  expect "and through any number of reloads" (later.stored "d1") ("a" ++ mainText)

  let online := (openThesis.write "ab").settle.rest
  expect "what the server confirms in time is not stored" online.browser.stored.length 0
  let slow := (openThesis.write "ab").rest
  expect "what takes longer is" slow.browser.stored.length 1
  expect "until it is confirmed" (slow.settle.rest.browser.stored.length, slow.settle.rest.browser.mistakes) (0, #[])

/-- Leaving a project, or Typeproof, with edits that the server does not have. -/
def leavingTests : Check Unit := do
  let left := ((openThesis twoProjects).cut.write "ab").click "Typeproof, all projects"
  check "leaving offline is possible" (left.host.app.page.projects?.isSome && left.browser.stored.length == 1)
  expect "with a word about the edits" left.notice
    "Your last edits are kept in this browser, and are sent once you are back online."
  let left := (left.settle.ring .resend).settle
  expect "they wait" (left.stored "d1") mainText
  let elsewhere := ((left.mend.click "Notes").settle).ring .resend |>.settle
  expect "and are sent from another project" (elsewhere.stored "d1", elsewhere.workspace.project.name) ("ab" ++ mainText, "Notes")
  let session := (left.mend.ring .resend).settle
  expect "or from the list" (session.stored "d1") ("ab" ++ mainText)
  expect "then the person hears of it" session.notice "Your last edits to “main.tex” in “Thesis” are saved now."
  expect "no mistakes while leaving" (elsewhere.browser.mistakes ++ session.browser.mistakes) #[]

  let asked := (openThesis.write "a").signOut
  check "signing out with edits under way asks first" (asked.says "Sign out without saving?")
  let stayed := (asked.press "Escape").settle
  check "Escape stays" (!stayed.says "Sign out without saving?" && stayed.says "You are signed in as ada.")
  expect "and the edit arrives" (stayed.stored "d1") ("a" ++ mainText)
  let gone := stayed.signOut.settle
  check "once everything is saved it does not ask" (gone.says "Create an account")
  let offline := (openThesis.cut.write "a").rest.signOut.click "Sign out anyway"
  let offline := offline.settle
  check "without the server nobody can sign out" (offline.says "The server cannot be reached." &&
    !offline.says "Sign out without saving?" && offline.browser.stored.length == 1)
  let dropped := (offline.mend.signOut.click "Sign out anyway").settle
  expect "signing out anyway drops the edits" (dropped.stored "d1", dropped.browser.stored.length, dropped.host.sockets.length)
    (mainText, 0, 0)
  let waiting := ((openThesis.cut.write "a").click "Typeproof, all projects").signOut
  check "edits from a project that was left count too" (waiting.says "Sign out without saving?")

  -- The login ends while the person is offline.
  let expired := (openThesis.cut.write "a").mend
  let expired := { expired with backend := { expired.backend with user := none } }
  let expired := ((expired.ring .reconnect).serve.hear.happen (.socketClosed 1 1006 "")).settle
  check "someone who has to sign in again hears that the edits are safe" (expired.says "Create an account" &&
    expired.notice == "Your last edits are kept in this browser, and are sent once you have signed in.")
  let signIn (session : Session) (name : String) : Session :=
    (((session.fill "name" name).fill "password" "engine").click "Sign in").settle
  let other := signIn expired "grace"
  expect "nobody else sends them" (other.stored "d1", other.browser.stored.length) (mainText, 1)
  let back := signIn other.signOut.settle "ada"
  expect "they are sent once their author is back" (back.stored "d1", back.browser.stored.length) ("a" ++ mainText, 0)
  expect "no mistakes while signing in and out" (dropped.browser.mistakes ++ back.browser.mistakes) #[]

/-- Edits that the server does not take. -/
def refusedEditsTests : Check Unit := do
  let without (session : Session) (doc : DocId) : Session :=
    match session.backend.tree.change (.delete doc) with
    | some tree => { session with backend := { session.backend with tree } }
    | none => session
  let isAsked (session : Session) : Bool := session.says "Your last edits to “main.tex” could not be saved" &&
    session.says "You wrote them in “Thesis”."
  let written := (openThesis.cut.write "ab").rest
  let left := (written.click "Typeproof, all projects").settle.mend
  for (how, session, reason) in [
      ("after a reload", (without written "d1").mend.restart, "That file is not in this project."),
      ("from the list of projects", (without left "d1").ring .resend, "That file is not in this project."),
      ("in the open project", (without written "d1").mend.ring .reconnect, "That file has been deleted."),
      ("once the project is gone", { left with backend := { left.backend with projects := [] } }.ring .resend,
        "There is no such project.")] do
    let session := session.settle
    check s!"the person hears that a file is gone {how}" (isAsked session && session.says reason) fun _ => session.words
    let pressed := session.press "Escape"
    check s!"Escape does not drop the text {how}" (isAsked pressed)
    let kept := session.click "Save as a file"
    expect s!"the text can be saved {how}" kept.saved [("main.tex", "ab" ++ mainText)]
    let done := kept.click "Done"
    expect s!"and then it is gone {how}" (isAsked done, done.browser.stored.length, done.host.app.isNeeded) (false, 0, false)
    let discarded := session.click "Discard them"
    expect s!"it can be dropped {how}" (isAsked discarded, discarded.browser.stored.length, discarded.saved) (false, 0, [])
    expect s!"no mistakes {how}" (done.browser.mistakes ++ discarded.browser.mistakes) #[]
  let again := ((without written "d1").mend.restart.settle).restart.settle
  check "until then, a reload asks again" (isAsked again)
  let removed := (openThesis.write "ab").announce (.treeChanged "grace" (.delete "d1"))
  check "a file can go while its edits are on their way" (isAsked { removed with outgoing := [] }.settle)

  let long := (openThesis.write "ab").announce (.snapshot "d1" 7 "Shorter." [])
  let long := { long with outgoing := [] }.settle
  check "edits that are too long, say, come back to the person" (isAsked long && long.text == "|Shorter.")
  check "who is asked before the page goes away" long.host.app.isNeeded

/-- What a page of a newer build has left, which this one cannot read. -/
private def unreadableTests : Check Unit := do
  let newer := storedBefore ++ saidBefore ++ ⟨#[1]⟩
  check "nobody can read what has something new behind it" (Unsent.ofBytes newer).isNone
  let open_ (doc : DocId) (fragment : String := "#p1") : Session :=
    (Session.start { twoProjects with user := some "ada" } fragment (left := [(s!"s9 {doc}", newer)])).settle
  let isIncomplete (session : Session) : Bool := session.says "Some changes are missing." && !session.says "Saved"
  let session := open_ "d1"
  check "the person hears of it" (session.says Unsent.newerWords)
  check "and never that all is saved" (isIncomplete session)
  expect "it stays in the storage, for any page" (session.browser.stored.map (·.1), session.browser.other.contains (.release "s9 d1"))
    (["s9 d1"], true)
  let written := (session.ring .closeNotice).write "ab"
  check "edits are saved as ever" (written.says "Saving…")
  let written := (written.settle.rest).settle
  expect "which does not bring the others back" (written.stored "d1", isIncomplete written, written.browser.stored.map (·.1))
    ("ab" ++ mainText, true, ["s9 d1"])
  check "the person can read again what is missing" (!written.says Unsent.newerWords && (written.click "Why?").says Unsent.newerWords)
  let renewed := (written.update.reconnect.ring .reload).renew.settle
  check "the next page says so, too" (isIncomplete renewed && renewed.says Unsent.newerWords)
  let list := open_ "d1" ""
  check "the list of projects does as well" (list.says Unsent.newerWords)
  check "and then the project" (isIncomplete (list.click "Thesis").settle)
  let other := open_ "x7"
  check "a project that has no such file has everything" (other.says "Saved" && other.says Unsent.newerWords)
  let gone := session.signOut.settle
  expect "signing out leaves it there" (gone.says "Create an account", gone.browser.stored.map (·.1)) (true, ["s9 d1"])
  expect "no mistakes with what nobody can read"
    (written.browser.mistakes ++ renewed.browser.mistakes ++ list.browser.mistakes ++ gone.browser.mistakes) #[]

/-- Whatever happens to the page and the connection, everything that was written arrives exactly once. If the page can
go away right after an edit, the last ones can be missing, but still none comes twice. -/
def deliveryTests : Check Unit := do
  for round in [0:200] do
    let isPatient := round % 2 == 0
    let mut session := openThesis twoProjects
    let mut written := ""
    for _ in [0:(← random 10 80)] do
      let { source, .. } := session.workspace
      let canWrite := source.shown?.any (·.doc == "d1") && source.canWrite && session.browser.focused.isSome
      match ← random 0 25 with
      | 0 | 1 | 2 | 3 | 4 =>
        if canWrite then
          let c := Char.ofNat (0x4E00 + written.length)
          session := session.write (String.singleton c)
          written := written.push c
      | 5 =>
        let position ← random 0 (session.stored "d1").length
        session := session.remote "grace" "d1" [.retain position, .insert "g"]
      | 6 => session := session.rest
      | 7 => session := if session.isCut then session.mend else session.cut
      | 8 => session := (session.ring .reconnect).ring .resend
      | 9 => if (← random 0 2) == 0 then
          session := (if isPatient then session.rest else session).restart (← pick #["", "#p1", "#p2"])
      | 10 => if (← random 0 2) == 0 && session.host.app.page.workspace?.isSome then
          session := session.click "Typeproof, all projects"
      | 11 => if session.host.app.page.projects?.isSome && session.says "Thesis" then session := session.click "Thesis"
      | 12 | 13 | 14 | 15 => session := session.serve
      | 16 => if (← random 0 3) == 0 then session := session.update
      | 17 | 18 =>
        let isKept := (← random 0 3) == 0
        session := if session.isLeaving then session.renew isKept else session.ring .reload
      | 19 => if session.says staleWords then session := session.click "Reload"
      -- The disk of the server gets full, or has room again.
      | 20 =>
        let wasFull := session.backend.isFullFor none
        session := { session with backend := { session.backend with isFullFor := fun _ => !wasFull } }
      | 21 => session := session.ring .sendAgain
      | _ => session := session.hear
    session := { session.mend with backend := { session.backend with isFullFor := fun _ => false } }
    for _ in [0:4] do
      session := (((session.settle.ring .reconnect).settle.ring .resend).settle.ring .sendAgain).settle.ring .closeNotice
      if session.says staleWords then session := session.click "Reload"
      session := (if session.isLeaving then session else session.ring .reload).renew
    session := session.settle.rest.settle
    let arrived := (session.stored "d1").toList.filter (0x4E00 ≤ ·.toNat)
    let expected := if isPatient then written.toList else written.toList.filter arrived.contains
    expect s!"everything arrives once {round}" (arrived.mergeSort (·.toNat ≤ ·.toNat)) expected
    expect s!"and the storage is empty {round}" session.browser.stored.length 0
    expect s!"no mistakes {round}" session.browser.mistakes #[]

/-- A connection that says nothing any more. -/
def silenceTests : Check Unit := do
  let asked := openThesis.ring .silence
  check "a silent server is asked for a sign of life" (asked.says "Saved" && asked.outgoing.length == 1)
  let answered := asked.settle
  check "after its answer all is well" (answered.workspace.connection == .online && !answered.workspace.isDoubted)
  let lost := asked.ring .silence
  check "without one the connection is lost" (lost.says "Offline")
  let session := (({ lost with outgoing := [] }.write "a").remote "grace" "d1" [.insert "g"]).reconnect
  expect "and another one brings everything" (session.stored "d1", session.text) ("ga" ++ mainText, "ga|" ++ mainText)

/-- The first moments of a connection, when the server does not know yet who is back. -/
def rejoiningTests : Check Unit := do
  let joining := (openThesis.lose.ring .reconnect).serve.hear
  let session := (joining.write "x").settle
  expect "an edit made while joining again is made once" (session.stored "d1", session.text) ("x" ++ mainText, "x|" ++ mainText)

/-- What the page says while packages are installed for a compile. -/
def installingTests : Check Unit := do
  let session := ((openThesis { thesis with isSlow := true }).write "x").settle
  check "a compile shows" (session.says "Compiling…")
  let session := (session.announce (.installing (some "cleveref"))).hear
  check "a package that has to be installed first has its name there" (session.says "Installing cleveref…" && !session.says "Compiling…")
  let next := (session.announce (.installing none)).hear
  check "then the compile goes on" (next.says "Compiling…" && !next.says "Installing")
  let done := (session.announce (.compiled true "" none)).hear
  check "and the result ends it in any case" (!done.says "Installing" && done.says "No problems")
  check "the next compile starts without it" ((done.click "Compile").settle.says "Compiling…")

def outboxTests : Check Unit := do
  storageTests
  survivalTests
  leavingTests
  refusedEditsTests
  unreadableTests
  deliveryTests
  silenceTests
  rejoiningTests
  installingTests

end WebTests
