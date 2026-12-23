import Tests.Web.Commenting

/-! What people suggest: how they write it, how it shows, and how somebody accepts it, rejects it, or takes that back. -/

open Web Collab

namespace WebTests

open Letter

/-- A text with what people suggest in it. `[ada+words]` would be new, and `[ada-words]` would go. -/
private def withReview (text : String) (review : Review) : String :=
  let (shown, left) := review.foldl (init := ("", text)) fun (shown, left) part => match part with
    | .here count added =>
      let words := (left.take count).copy
      (shown ++ added.elim words fun { id, .. } => s!"[{id.author}+{words}]", (left.drop count).copy)
    | .struck words { id, .. } _ => (shown ++ s!"[{id.author}-{words}]", left)
  shown ++ left

private def draftOf (session : Session) : Collab.Draft := ((session.backend.docs["d1"]?).getD default).draft

/-- A line of the letter as the server has it. -/
private def line (session : Session) (number : Nat) : String :=
  let { text, review, .. } := draftOf session
  ((withReview text.toString review).splitOn "\n")[number - 1]?.getD ""

/-- The letter without anything that people suggest. -/
private def original (session : Session) : String := String.ofList (draftOf session).original

/-- Whether the page has exactly what the server has, and waits for nothing. -/
private def isSame (session : Session) : Bool :=
  let { text, .. } := draftOf session
  session.workspace.source.shown?.any fun { editor, client, rulings, .. } =>
    editor.sheet.buffer.toString == text.toString && editor.draft == draftOf session && client.pending.isEmpty && rulings.isEmpty

private def suggesting (session : Session) : Session := session.click "Suggest"

/-- Shows the list, or hides it. -/
private def list (session : Session) : Session :=
  ((session.press "k" command).fill "Go to a file or run a command" "Show or hide the comments").press "Enter"

private def redo : Modifiers := { command := true, shift := true }

private def accept : Modifiers := { command := true, alt := true }

private def reject : Modifiers := { command := true, alt := true, shift := true }

/-- Grace suggests something else in place of some words. -/
private def suggest (session : Session) (words others : String) (name : String := others) : Session :=
  (swap session words others (manner := .suggest name false [])).settle

/-- What the page marks as struck out or as new, from the top down. -/
private def marked_ (session : Session) (tag : String) : List (String × String) :=
  (session.elements fun _ element => element.tag == tag && (element.settings.lookup "title").any (·.contains "suggests")).map
    fun node => (session.words node, ((session.browser.nodes[node]?).bind (·.settings.lookup "title")).getD "")

private def makingTests : Check Unit := do
  let session := suggesting (openThesis post)
  let after (words : String) : Session := (find session words).press "ArrowRight"
  let back (session : Session) (count : Nat) : Session := count.fold (init := session) fun _ _ session => session.press "Backspace"
  for (name, session, number, result) in ([
      ("what somebody types is a suggestion", (after "hard").write " to prove", 3, "The second lemma was hard[ada+ to prove]."),
      ("what they erase only goes if others agree", (find session "hard").press "Backspace", 3, "The second lemma was [ada-hard]."),
      ("so does what they put something else in place of", (find session "first theorem").insert "main result", 2,
        "we prove the [ada-first theorem][ada+main result] here."),
      ("letters that go one after the other go as one", back (after "hard") 4, 3, "The second lemma was [ada-hard]."),
      ("their own words are simply gone", back ((after "hard").write " to prove") 9, 3, "The second lemma was hard."),
      ("both can happen at once", back ((after "hard").write " to") 5, 3, "The second lemma was ha[ada-rd]."),
      ("a line break can go", back ((after "second").press "Home") 1, 2, "we prove the first theorem here.[ada-"),
      ("with Edit, it is there for good", ((after "hard").click "Edit").write " to prove", 3, "The second lemma was hard to prove.")]
        : List (String × Session × Nat × String)) do
    let session := session.settle
    expect name (line session number) result
    check s!"{name}, and the page has the same" (isSame session)
    expect s!"{name}, without mistakes" session.browser.mistakes #[]
  let typed := ((after "hard").write " to prove").settle
  expect "all letters together are one suggestion" (cards (list typed)) ["You suggest adding “to prove”"]
  let more := ((find typed "first").insert "main").settle
  expect "what is elsewhere is another one" (cards (list more))
    ["You suggest “main” instead of “first”", "You suggest adding “to prove”"]
  let more := ((((find more "prove.").press "ArrowRight").press "ArrowLeft").write " it").settle
  expect "what somebody adds to their own belongs to it" (cards (list more))
    ["You suggest “main” instead of “first”", "You suggest adding “to prove it”"]
  let word := (typed.press "z" command).settle
  expect "Ctrl+Z takes back what somebody suggests, word by word" (line word 3, isSame word) ("The second lemma was hard[ada+ to].", true)
  let undone := (word.press "z" command).settle
  expect "until nothing of it is left" (line undone 3, isSame undone) ("The second lemma was hard.", true)
  let struck := ((find session "first theorem").press "Backspace").settle
  let undone := (struck.press "z" command).settle
  expect "and brings back what they have struck out" (line undone 2, isSame undone) ("we prove the first theorem here.", true)
  let again := (undone.press "Z" redo).settle
  expect "until they do that again" (line again 2, isSame again) ("we prove the [ada-first theorem] here.", true)
  let start := suggest (openThesis post) " hard" ""
  let typed := (((find start "was").press "ArrowRight").write " so easy").settle
  expect "new words stay together beside what is struck out" (line typed 3, isSame typed) ("The second lemma was[grace- hard] so easy.", true)
  let undone := ((typed.press "z" command).press "z" command).settle
  expect "which stays when they are taken back" (line undone 3, isSame undone) (line start 3, true)
  let copied := ((session.press "ArrowDown" { alt := true, shift := true }).press "d" command).press "d" command
  let changed := (((copied.press "/" command).insert "word").settle.press "z" command).settle
  expect "a word that they have replaced in two lines comes back in both" (line changed 1, line changed 2, isSame changed)
    ("[ada+% ][ada+Dear editor,", "][ada+% ]Dear editor,", true)

private def grace : String := "grace suggests “main result” instead of “first theorem”"

private def showingTests : Check Unit := do
  let heard := suggest (openThesis post) "first theorem" "main result"
  expect "what goes and what is new show in the text" (marked_ heard "del", marked_ heard "ins")
    ([("first theorem", "grace suggests to delete this")], [("main result", "grace suggests to add this")])
  check "and the button counts them" ((heard.called "Show or hide the comments and suggestions, 1 on this file").isSome)
  let before := (find heard "prove the ").press "ArrowRight"
  expect "beside it, the line below says what that is" (before.says grace) true
  let typed := ((before.press "ArrowRight").write "x").settle
  expect "a caret goes past what is struck out in one step" (line typed 2) "we prove the [grace-first theorem]x[grace+main result] here."
  let typed := ((((before.press "ArrowRight").press "ArrowLeft").press "ArrowLeft").write "x").settle
  expect "and back" (line typed 2) "we prove thex [grace-first theorem][grace+main result] here."
  let whole := suggest (openThesis post) "we prove the first theorem here.\n" ""
  expect "a whole line can be struck out" (marked_ whole "del").length 1
  check "which has no number, because TeX does not count it" (((find whole "second").says "Line 2")) fun _ => whole.words
  let reader := suggest (openThesis (post .viewer)) "first theorem" "main result"
  expect "whoever only reads has the text with it, and no marks" (reader.text, marked_ reader "del", marked_ reader "ins")
    ("|" ++ letter.replace "first theorem" "main result", [], [])
  expect "no mistakes with what shows" (heard.browser.mistakes ++ typed.browser.mistakes ++ whole.browser.mistakes ++
    reader.browser.mistakes) #[]

private def decidingTests : Check Unit := do
  let heard := suggest (suggest (openThesis post) "first theorem" "main result") "hard" "easy"
  let listed := list heard
  let other := "grace suggests “easy” instead of “hard”"
  expect "the list has them in the order of the text" (cards listed) [grace, other]
  let accepted := (listed.click "Accept").settle
  expect "what is accepted is there for good" (line accepted 2, line accepted 3, isSame accepted)
    (line heard 2, "The second lemma was easy.", true)
  let both := (hearGrace heard "Dear" "Hm").settle
  let both := (hearGrace both "lemma" "Which?" (id := "h")).settle
  expect "comments are among them" (cards (list both)) ["grace on “Dear”: Hm", grace, "grace on “lemma”: Which?", other]
  let go (session : Session) (key : String) (modifiers : Modifiers := {}) : Session := (session.press key modifiers).settle
  let first := go (go listed "ArrowDown") "Home"
  for (name, modifiers, words) in [("accepting", accept, "main result"), ("rejecting", reject, "first theorem")] do
    let one := go (listed.click "Close") "ArrowDown"
    let one := go ((find one "main").press "ArrowRight") "Enter" modifiers
    expect s!"{name} with a key in the text" (line one 2, isSame one) (s!"we prove the {words} here.", true)
    let back := go one "z" command
    expect s!"{name} can be taken back" (line back 2, isSame back) (line heard 2, true)
    let again := go back "Z" redo
    expect s!"and done again" (line again 2, isSame again) (s!"we prove the {words} here.", true)
    let inList := go (go (first.click "Close") "k" command) "Escape"
    let whole := go ((list inList).click (if words == "main result" then "Accept all" else "Reject all")) "a" command
    expect s!"{name} everything" (whole.stored "d1", isSame whole)
      (if words == "main result" then (letter.replace words words).replace "first theorem" words |>.replace "hard" "easy" else letter, true)
    let back := go whole "z" command
    expect s!"{name} everything is one step" (line back 2, line back 3, isSame back) (line heard 2, line heard 3, true)
  let selected := go (go heard "a" command) "Enter" accept
  expect "all that is selected is accepted at once" (withReview (draftOf selected).text.toString (draftOf selected).review)
    ((letter.replace "first theorem" "main result").replace "hard" "easy")
  let nothing := go (go heard "Home" command) "Enter" accept
  check "where nobody suggests anything, it says so" (nothing.says "Nobody suggests anything here.")
  let many := (((find heard "Dear").insert "Hi").press "ArrowDown")
  let many := go ((find many "main").press "ArrowRight") "Enter" reject
  let many := ((many.press "End").write "!").settle
  let taken := go (go many "z" command) "z" command
  expect "edits and decisions are taken back in turn" (line taken 1, line taken 2, isSame taken) ("Hi editor,", line heard 2, true)
  expect "and then the rest" (line (go taken "z" command) 1) "Dear editor,"
  let hasty := (List.range 3).foldl (init := many) fun session _ => session.press "z" command
  expect "nobody has to wait for the server before that" (line hasty.settle 1, line hasty.settle 2, isSame hasty.settle)
    ("Dear editor,", line heard 2, true)
  let foreign := (((listed.click "Accept").serveAll.ask "grace" "d1" (.reject "d1" [{ author := "grace", name := "main result" }])).settle)
  expect "two people can decide at the same moment" (foreign.stored "d1", isSame foreign) (letter.replace "hard" "easy", true)
  let late := heard.ask "grace" "d1" (.accept "d1" [{ author := "grace", name := "main result" }])
  let late := ((find late "main").press "ArrowRight").press "Enter" reject
  let late := ((find late "Dear").insert "Hi").settle
  expect "whoever is too late hears that, and goes on with what they are writing"
    (late.says "Somebody has decided about that already.", line late 1, line late 2, isSame late)
    (true, "Hi editor,", "we prove the main result here.", true)
  expect "which can be taken back as before" (line (go late "z" command) 1) "Dear editor,"
  expect "no mistakes with decisions" (accepted.browser.mistakes ++ both.browser.mistakes ++ selected.browser.mistakes ++
    taken.browser.mistakes ++ foreign.browser.mistakes ++ late.browser.mistakes) #[]

/-- What becomes of comments on words that somebody suggests to add or to delete. -/
private def commentedTests : Check Unit := do
  let said := (hearGrace (openThesis post) "first theorem" "Which one?").click "Show or hide the comments, 1 on this file"
  let struck := suggest said "the first theorem here" "it"
  expect "a comment on words that may go says who wants that" (struck.says "grace suggests deleting this text.",
    struck.says "This text is gone.") (true, false)
  let at_ := (find struck "it.").press "ArrowLeft"
  let rejected := (at_.press "Enter" reject).settle
  expect "once that is rejected, it is on its words again" (rejected.under "tint", rejected.says "deleting this text") (["first theorem"], false)
  let accepted := (at_.press "Enter" accept).settle
  expect "once it is accepted, they are gone" (accepted.says "This text is gone.", accepted.says "deleting this text") (true, false)
  let new := (hearGrace (suggest (openThesis post) "first theorem" "main result") "main result" "Is it?").settle
  let gone := (((find new "main").press "ArrowRight").press "Enter" reject).settle
  expect "a comment on a suggestion stays when that is rejected" ((cards (list gone)), (list gone).says "This text is gone.")
    (["grace on “main result”: Is it?"], true)
  let back := (gone.press "z" command).settle
  expect "and finds its words when they are back" (back.under "tint" ++ back.under "tint here") ["main result"]
  expect "no mistakes with comments on suggestions" (rejected.browser.mistakes ++ accepted.browser.mistakes ++ back.browser.mistakes) #[]

private def onlyEditors : String := "Only people who can edit this project decide about what others suggest."

private def suggestingRoleTests : Check Unit := do
  let heard := suggest (openThesis (post .commenter)) "first theorem" "main result"
  expect "whoever can only comment has no choice" ((heard.called "Edit").isSome, (heard.called "Suggesting").isSome) (false, true)
  let typed := (((find heard "hard").insert "easy")).settle
  expect "what they write is a suggestion" (line typed 3, original typed, isSame typed)
    ("The second lemma was [ada-hard][ada+easy].", letter, true)
  let listed := list typed
  expect "they can take back their own, and not accept anything" ((listed.elements fun _ element =>
    ["Accept", "Reject", "Take back"].contains ((element.settings.lookup "aria-label").getD "")).length) 1
  let back := (listed.click "Take back").settle
  expect "then it is gone" (line back 3, cards back, isSame back) ("The second lemma was hard.", [grace], true)
  let again := (back.press "z" command).settle
  expect "until Ctrl+Z brings it back" (line again 3, isSame again) (line typed 3, true)
  let refused := (((find typed "main").press "ArrowRight").press "Enter" accept).settle
  expect "about others they do not decide" (refused.says onlyEditors, line refused 2) (true, line heard 2)
  let both := ((find typed "Dear").insert "Hi").settle
  let none_ := ((list both).click "Take all back").settle
  expect "all of their own can go at once" (line none_ 1, line none_ 3, original none_, isSame none_)
    ("Dear editor,", "The second lemma was hard.", letter, true)
  let all := (none_.press "z" command).settle
  expect "which is one step" (line all 1, line all 3, isSame all) (line both 1, line both 3, true)
  let gone := (all.press "Z" redo).settle
  expect "in both directions" (line gone 1, line gone 3, isSame gone) ("Dear editor,", "The second lemma was hard.", true)
  expect "no mistakes with roles" (again.browser.mistakes ++ refused.browser.mistakes ++ gone.browser.mistakes) #[]

/-- What somebody writes before the server has heard of a decision that they have just made. -/
private def hastyTests : Check Unit := do
  let typed := (((find (suggesting (openThesis post)) "hard").press "ArrowRight").write " to prove").settle
  for (name, modifiers, words) in [("accepted", accept, "hard to prove"), ("rejected", reject, "hard")] do
    let more := ((typed.press "Enter" modifiers).write "x").settle
    expect s!"what follows a suggestion that was just {name} is another one" (line more 3, isSame more)
      (s!"The second lemma was {words}[ada+x].", true)
    let back := ((more.press "z" command).settle.press "z" command).settle
    expect s!"and both can be taken back, {name}" (line back 3, isSame back) (line typed 3, true)

/-- Suggestions while the connection is gone, and decisions that get lost on their way. -/
private def awayTests : Check Unit := do
  let heard := suggest (openThesis post) "first theorem" "main result"
  let typed := ((find (suggesting heard).cut "hard").insert "easy")
  let sent := (typed.mend.ring .reconnect).settle
  expect "what somebody suggests offline goes out later" (line sent 3, isSame sent) ("The second lemma was [ada-hard][ada+easy].", true)
  let back := ((((find sent.cut "easy").press "ArrowRight").press "Enter" reject).mend.ring .reconnect).settle
  expect "one's own can be taken back there" (line back 3, isSame back) ("The second lemma was hard.", true)
  let refused := (((find heard.cut "main").press "ArrowRight").press "Enter" accept)
  check "about others only the server can decide" (refused.says Source.offlineDecisions)
  expect "so nothing happens" (line (refused.mend.ring .reconnect).settle 2) (line heard 2)
  let decided := ((find heard "main").press "ArrowRight").press "Enter" reject
  expect "a decision is on its way like an edit" (decided.says "Saving…", decided.host.app.isNeeded, decided.settle.host.app.isNeeded)
    (true, true, false)
  let losing : List (String × (Session → Session)) :=
    [("before the server has it", Session.lose), ("before the page hears of it", (·.serveAll.lose))]
  for (name, lose) in losing do
    expect s!"it is only on this page if the connection breaks {name}" ((lose decided).says "Offline. Keep this page open.",
      (lose decided).host.app.isNeeded) (true, true)
    let again (session : Session) : Session := ((lose session).ring .reconnect).settle
    let after := again decided
    expect s!"a decision is not lost if the connection breaks {name}" (line after 2, isSame after, after.says "already")
      ("we prove the first theorem here.", true, false)
    let back := (after.press "z" command).settle
    expect s!"and can be taken back after that, {name}" (line back 2, isSame back) (line heard 2, true)
    let hasty := again (decided.press "z" command)
    expect s!"or right away, {name}" (line hasty 2, isSame hasty, hasty.says "already") (line heard 2, true, false)
    let reopened := again (after.press "z" command)
    expect s!"which is not lost either {name}" (line reopened 2, isSame reopened, reopened.says "any more") (line heard 2, true, false)
    let offline := (lose decided).press "z" command
    expect s!"without a connection it cannot be taken back, {name}" (offline.says Source.offlineDecisions,
      line (offline.ring .reconnect).settle 2) (true, "we prove the first theorem here.")
    expect s!"no mistakes with lost decisions, {name}" (after.browser.mistakes ++ back.browser.mistakes ++ hasty.browser.mistakes ++
      reopened.browser.mistakes ++ offline.browser.mistakes) #[]
  let kept := (suggesting (openThesis { twoProjects with docs := (post).docs })).settle.restart.settle
  expect "a page still suggests when it opens again" (line ((kept.write "x").settle) 1) "[ada+x]Dear editor,"
  let other := (kept.restart "#p2").settle
  expect "and other projects are not touched by that" other.workspace.source.suggests false

/-- Somebody goes somewhere else right after they have decided something. -/
private def departingTests : Check Unit := do
  let heard := suggest (openThesis { twoProjects with docs := (post).docs }) "first theorem" "main result"
  let decide (session : Session) : Session := ((find session "main").press "ArrowRight").press "Enter" accept
  let visit (fragment : String) (session : Session) : Session :=
    session.happen (.moved { origin := "http://localhost", path := "/", fragment })
  let isDone (session : Session) : Bool := line session 2 == "we prove the main result here."
  let isHere (session : Session) : Bool := session.host.app.page.workspace?.any (·.project.name == "Thesis")
  let ways : List (String × (Session → Session) × String) := [
    ("to the list of projects", (·.click "Typeproof, all projects"), "New project"),
    ("to the account", (·.click "Account"), "You are signed in as ada."),
    ("back in the browser", visit "", "New project"), ("to another address", visit "#account", "You are signed in as ada.")]
  for (way, go, words) in ways do
    let going := go (decide heard)
    check s!"whoever goes {way} waits until a decision is there" (isHere going) fun _ => going.words
    let there := going.settle
    check s!"and comes {way} then" (isDone there && !isHere there && there.says words) fun _ => there.words
    let typed := (go (decide ((find heard "hard").insert "easy"))).settle
    expect s!"{way}, an edit before it goes first" (isDone typed, line typed 3, isHere typed) (true, "The second lemma was easy.", false)
    let late := (going.ring .depart)
    check s!"but nobody waits for long {way}" (!isHere late && late.settle.says words)
    let cut := go (decide heard).lose
    check s!"or without a connection {way}" (!isHere cut && !cut.browser.timers.contains Alarm.depart.timer)
    let lost := going.lose
    check s!"or if it breaks {way}" (!isHere lost)
    check s!"without a decision, nobody waits {way}" !(isHere (go ((find heard "hard").insert "easy")))
    for session in [there, typed, late.settle, cut.settle, lost.settle] do
      expect s!"no mistakes {way}" (session.browser.mistakes, session.browser.timers.contains Alarm.depart.timer) (#[], false)
  let turning := visit "#p1" (visit "" (decide heard))
  check "whoever comes back while they wait stays" (isHere turning.settle && isDone turning.settle && isHere (turning.ring .depart).settle)
  let moves (session : Session) : Nat := (session.browser.other.filter (· matches .setLocation ..)).size
  expect "the address is left alone" (moves turning.settle) (moves heard)

/-- Waits for the server if it still has to do what somebody has decided. Whoever types over words right after rejecting something in
them gets some of them back twice when they take that back before the server has answered. -/
private def patient (session : Session) : Session :=
  if session.workspace.source.shown?.any (!·.rulings.isEmpty) then session.settle else session

/-- Whatever people do, in whatever order they hear of it: in the end, the page has what the server has. When nobody else has done
anything, taking back everything leaves what was there. -/
private def suggestingTogetherTests : Check Unit := do
  for round in [0:250] do
    let role ← pick #[Role.owner, .editor, .commenter]
    let isAlone := round % 3 == 0
    let mut session := openThesis (post role)
    for word in ["first", "hard"] do
      if (← random 0 1) == 0 then session := suggest session word (word ++ "er")
    let before := draftOf session
    let mut steps := 0
    for turn in [0:(← random 5 40)] do
      let word ← pick #["Dear", "editor", "prove", "first", "theorem", "here", "second", "lemma", "hard", "The"]
      match ← random 0 (if isAlone then 12 else 26) with
      | 0 | 1 => session := session.write (← pick #["a", " b", "c\n", "{", "x y"])
      | 2 => session := (← random 1 4).fold (init := session) fun _ _ session => session.press "Backspace"
      | 3 => if (session.stored "d1").contains word && session.text.contains word then session := find session word
      | 4 => session := session.press (← pick #["ArrowLeft", "ArrowRight", "ArrowDown", "ArrowUp", "Home", "End"])
      | 5 => session := session.press (← pick #["ArrowLeft", "ArrowRight", "End"]) { shift := true }
      | 6 => session := session.press "Enter" (← pick #[accept, reject])
      | 7 => session := session.press "z" command
      | 8 => session := session.press "Z" redo
      | 9 => if role != .commenter then
          let suggests := session.workspace.source.suggests
          session := session.click (if suggests then "Edit" else "Suggest")
      | 10 => session := session.press "a" command
      | 11 => session := session.press "Delete"
      | 12 => session := session.insert "word"
      | 13 | 14 =>
        let length := (session.stored "d1").length
        let start ← random 0 length
        let gone ← random 0 (min 5 (length - start))
        let name := s!"g{← random 0 3}"
        let manner := if (← random 0 2) == 0 then Manner.edit [] else .suggest name false []
        session := session.remote "grace" "d1" [.retain start, .insert (← pick #["", "G", "g g"]), .delete gone] manner
      | 15 =>
        let ids := (draftOf session).review.ids
        if !ids.isEmpty then
          let id := ids[← random 0 (ids.length - 1)]?.getD default
          session := session.ask "grace" "d1" (if turn % 2 = 0 then .accept "d1" [id] else .reject "d1" [id])
      | 16 => session := session.ask "grace" "d1" (.reopen "d1" (((session.backend.docs["d1"]?).map (·.revision)).getD 0))
      | 17 => if !isAlone then session := (session.lose.ring .reconnect)
      | 18 | 19 | 20 => session := session.serve
      | 21 => session := session.press "ArrowDown" { command := true, alt := true }
      | 22 => session := session.press "d" command
      | _ => session := session.hear
      if isAlone then session := if (← random 0 5) == 0 then session.settle else patient session
      steps := steps + 1
    session := ((session.settle.ring .reconnect).settle.ring .resend).settle
    check s!"the page has what the server has {round}" (isSame session) fun _ =>
      let { text, review, .. } := draftOf session
      s!"\n  server {repr (withReview text.toString review)}\n  page   {repr (session.workspace.source.shown?.map fun file =>
        withReview file.editor.sheet.buffer.toString file.editor.draft.review)}\n  after {steps} steps"
    if role == .commenter && isAlone then
      expect s!"whoever can only comment changes nothing for good {round}" (original session) (String.ofList before.original)
    expect s!"no mistakes together {round}" session.browser.mistakes #[]
    if isAlone then
      let press (start : Session) (key : String) (modifiers : Modifiers) : Session :=
        (List.range 100).foldl (init := start) fun now _ => (now.press key modifiers).settle
      let last := press session "Z" redo
      let undone := press last "z" command
      let again := press undone "Z" redo
      for (name, result, wanted) in [("taking back everything leaves what was there", undone, before),
          ("doing it again brings all of it back", again, draftOf last)] do
        check s!"{name} {round}" (isSame result && draftOf result == wanted) fun _ =>
          let { text, review, .. } := draftOf result
          s!"\n  expected {repr (withReview wanted.text.toString wanted.review)}\n  actual   {repr (withReview text.toString review)}"

/-- Whether the page has the text that the server has and nothing that people suggest in it, and waits for nothing. -/
private def isRead (session : Session) : Bool :=
  session.workspace.source.shown?.any fun { editor, client, rulings, comments, .. } =>
    editor.sheet.buffer.toString == session.stored "d1" && editor.draft.review.isEmpty && client.review.isEmpty &&
      client.pending.isEmpty && rulings.isEmpty && comments.suggestions == 0

/-- Waits until everything has arrived, with a connection. -/
private def caughtUp (session : Session) : Session := (session.settle.ring .reconnect).settle

private def become (session : Session) (role : Role) : Session := caughtUp (session.give role)

private def refusal : String := "could not be saved"

/-- What becomes of an editor's page when they may only comment from now on. -/
private def demotedTests : Check Unit := do
  let start := openThesis (post .editor)
  let typed := (find start "hard").insert "easy"
  let onItsWay := become typed .commenter
  expect "an edit that is on its way when an editor becomes a commenter is a suggestion then"
    (line onItsWay 3, original onItsWay, isSame onItsWay) ("The second lemma was [ada-hard][ada+easy].", letter, true)
  expect "they can only suggest from then on" ((onItsWay.called "Edit").isSome, (onItsWay.called "Suggesting").isSome) (false, true)
  check "and nothing is given back to them" !(onItsWay.says refusal)
  let taken := become typed.serveAll.lose .commenter
  expect "what the server has already stays for good" (line taken 3, isSame taken, taken.says refusal)
    ("The second lemma was easy.", true, false)
  let apart := become ((find typed.cut "Dear").insert "Hi").mend .commenter
  expect "each place is a suggestion of its own" (line apart 1, line apart 3, (cards (list apart)).length, isSame apart)
    ("[ada-Dear][ada+Hi] editor,", "The second lemma was [ada-hard][ada+easy].", 2, true)
  let back := ((apart.press "z" command).settle.press "z" command).settle
  expect "that can be taken back" (line back 1, line back 3, isSame back) ("Dear editor,", "The second lemma was hard.", true)
  let again := ((back.press "Z" redo).settle.press "Z" redo).settle
  expect "and made again" (line again 1, line again 3, isSame again) (line apart 1, line apart 3, true)
  let kept := become typed.settle .commenter
  let undone := (kept.press "z" command).settle
  expect "what they wrote for good before, they only suggest to take back" (line kept 3, line undone 3, isSame undone)
    ("The second lemma was easy.", "The second lemma was [ada-easy][ada+hard].", true)
  let redone := (undone.press "Z" redo).settle
  expect "until they do that again" (line redone 3, isSame redone) (line kept 3, true)
  let half := (find (suggesting start) "hard").insert "easy"
  let onlySuggested := become half .commenter
  expect "what an editor has only suggested goes on its way" (line onlySuggested 3, isSame onlySuggested) (line onItsWay 3, true)
  let heard := suggest typed.settle "first theorem" "main result"
  let deciding := ((find heard "main").press "ArrowRight").press "Enter" accept
  let refused := become deciding .commenter
  expect "a decision that the server does not take any more is none" (line refused 2, cards (list refused), isSame refused)
    (line heard 2, [grace], true)
  let decided := become deciding.settle .commenter
  let before := (decided.press "z" command).settle
  expect "one that it has taken stays, and Ctrl+Z goes past it" (line before 2, line before 3, isSame before, before.says "allow")
    ("we prove the main result here.", "The second lemma was [ada-easy][ada+hard].", true, false)
  for session in [onItsWay, taken, again, redone, onlySuggested, refused, before] do
    expect "no mistakes when an editor becomes a commenter" session.browser.mistakes #[]

/-- What becomes of a page when its person may only read from now on, and what comes back when they may do more again. -/
private def onlyReadingTests : Check Unit := do
  let heard := hearGrace (suggest (openThesis (post .commenter)) "first theorem" "main result") "Dear" "Who?"
  let own := (((find heard "hard").insert "easy")).settle
  let reading := become own .viewer
  let marks (session : Session) : Nat := (marked_ session "ins").length + (marked_ session "del").length
  expect "whoever may only read does not see what people suggest" (marks own, marks reading, isRead reading) (4, 0, true)
  expect "nor what they say" (reading.workspace.source.comments.all.size, (reading.called "Suggesting").isSome) (0, false)
  expect "they cannot write" ((find reading "Dear").insert "Hi").settle.text (find reading "Dear").text
  let accepted := (reading.ask "grace" "d1" (.accept "d1" [{ author := "grace", name := "main result" }])).settle
  let rejected := (accepted.ask "grace" "d1" (.reject "d1" [{ author := "ada", name := (((draftOf own).review.ids.find?
    (·.author == "ada")).getD default).name }])).settle
  expect "but follow everything that others do" (line rejected 2, line rejected 3, isRead accepted, isRead rejected)
    ("we prove the main result here.", "The second lemma was hard.", true, true)
  for role in [Role.commenter, .editor] do
    let back := become reading role
    expect s!"with the role {role.name}, all of that is there again" (line back 2, isSame back, cards (list back))
      (line own 2, true, cards (list own))
    let typed := ((find back "Dear").insert "Hi").settle
    expect s!"and they still only suggest, {role.name}" (line typed 1, isSame typed) ("[ada-Dear][ada+Hi] editor,", true)
    expect s!"no mistakes with the role {role.name}" typed.browser.mistakes #[]
  let new := ((find (become (openThesis (post .viewer)) .editor) "Dear").insert "Hi").settle
  expect "whoever could never suggest anything writes for good as an editor" (line new 1, isSame new) ("Hi editor,", true)
  let early := caughtUp ((((find (openThesis (post .editor)) "Dear").insert "Hi").give .viewer).hear.give .editor)
  expect "what an editor has written survives that they could only read for a moment" (line early 1, isSame early, early.says refusal)
    ("Hi editor,", true, false)
  let typing := (find own "Dear").insert "Hi"
  for (name, session) in [("on its way", typing), ("while they are offline", typing.cut.mend)] do
    let refused := become session .viewer
    expect s!"what they have only suggested {name} is given back" (refused.says refusal, refused.says "You can only read that project now",
      isRead refused) (true, true, true)
  let answering := (own.press "m" newComment).insert "I think"
  let returned := (become answering .viewer).click "Save as a file"
  check "and so is what they were writing about a comment" (returned.saved.any (·.2.contains "I think")) fun _ => returned.words
  let more := become own .editor
  expect "a commenter who becomes an editor still only suggests, until they choose" (more.workspace.source.suggests,
    line ((find more "Dear").insert "Hi").settle 1, line ((find (more.click "Edit") "Dear").insert "Hi").settle 1)
    (true, "[ada-Dear][ada+Hi] editor,", "Hi editor,")
  let owner := openThesis post
  expect "an owner who becomes an editor stays connected" (become owner .editor).socket owner.socket

/-- Whatever people do while somebody changes what they may do: in the end, the page has what the server has, as far as they may know it.
What an editor has written is still there when they become a commenter. -/
private def rolesTogetherTests : Check Unit := do
  for round in [0:200] do
    let isAlone := round % 2 == 0
    let mut role ← pick #[Role.editor, .commenter, .viewer]
    let mut session := openThesis (post role)
    for word in ["first", "hard"] do session := suggest session word (word ++ "er")
    for _ in [0:(← random 5 40)] do
      let word ← pick #["Dear", "editor", "prove", "theorem", "here", "second", "lemma", "The"]
      match ← random 0 (if isAlone then 11 else 17) with
      | 0 | 1 => session := session.write (← pick #["a", " b", "c\n", "x y"])
      | 2 => session := (← random 1 4).fold (init := session) fun _ _ session => session.press "Backspace"
      | 3 | 4 => if session.text.contains word then session := find session word
      | 5 => session := session.insert "word"
      | 6 => session := session.press "z" command
      | 7 => session := session.press "Z" redo
      | 8 => session := session.press "Enter" (← pick #[accept, reject])
      | 9 =>
        let other := if session.workspace.source.suggests then "Edit" else "Suggest"
        if (session.called other).isSome then session := session.click other
      | 10 | 11 =>
        let next ← pick #[Role.editor, .commenter, .viewer]
        let isKept := isAlone && role == .editor && next == .commenter
        let shown := (session.workspace.source.shown?.map (·.editor.sheet.buffer.toString)).getD ""
        let isDeciding := session.workspace.source.shown?.any (!·.rulings.isEmpty)
        role := next
        session := session.give role
        if isKept then
          session := caughtUp session
          unless isDeciding do expect s!"nothing that an editor has written is lost {round}" (session.stored "d1") shown
        else if isAlone then session := session.hear
      | 12 =>
        let length := (session.stored "d1").length
        let start ← random 0 length
        let gone ← random 0 (min 5 (length - start))
        let name := s!"g{← random 0 3}"
        let manner := if (← random 0 1) == 0 then Manner.edit [] else .suggest name false []
        session := session.remote "grace" "d1" [.retain start, .insert (← pick #["", "G", "g g"]), .delete gone] manner
      | 13 =>
        let ids := (draftOf session).review.ids
        if !ids.isEmpty then
          let id := ids[← random 0 (ids.length - 1)]?.getD default
          session := session.ask "grace" "d1" (← pick #[.accept "d1" [id], .reject "d1" [id]])
      | 14 => session := session.lose
      | 15 => session := session.ring .reconnect
      | 16 => session := session.serve
      | _ => session := session.hear
    session := caughtUp (caughtUp session)
    let isRight := if role == .viewer then isRead session else isSame session
    check s!"the page has what this role may know {round}" isRight fun _ =>
      let { text, review, .. } := draftOf session
      s!" {role.name}\n  server {repr (withReview text.toString review)}\n  page   {repr (session.workspace.source.shown?.map fun file =>
        (withReview file.editor.sheet.buffer.toString file.editor.draft.review, file.client.pending.length, file.rulings.length))}"
    expect s!"no mistakes while roles change {round}" session.browser.mistakes #[]

def suggestingTests : Check Unit := do
  makingTests
  showingTests
  decidingTests
  commentedTests
  suggestingRoleTests
  hastyTests
  awayTests
  departingTests
  suggestingTogetherTests
  demotedTests
  onlyReadingTests
  rolesTogetherTests

end WebTests
