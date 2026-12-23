import Tests.Web.Commenting
import Tests.Web.Versions

/-! What pages do that have seen more than the server has, because somebody has brought back a backup of it. -/

open Web Collab

namespace WebTests

namespace Session

/-- The server ends, and starts with what it had `then_`. Nobody goes on with a session that it has given to somebody since. -/
def setBack (session then_ : Session) : Session :=
  let { user, sessions, .. } := session.backend
  { session with backend := { then_.backend with user, sessions } }.lose

/-- Whether the person hears that the server has another text of this file. -/
def isTold (session : Session) (file : String := "main.tex") : Bool :=
  session.says s!"The server has a different version of “{file}”"

/-- Whether they have to decide about anything. -/
def isAsked (session : Session) : Bool := (session.called "Save as a file").isSome

/-- Goes on until the server has answered with something like this, and the page has not heard it yet. -/
partial def hearUntil (session : Session) (isIt : ServerMessage → Bool) : Session :=
  match session.incoming with
  | .socketMessage _ data :: _ =>
    if (decode data : Option ServerMessage).any isIt then session else session.hear.hearUntil isIt
  | _ :: _ => session.hear.hearUntil isIt
  | [] => if session.outgoing.isEmpty then { session with browser := session.browser.mistake "the server says no such thing" }
    else session.serve.hearUntil isIt

end Session

open Letter

/-- The server has lost what ada and others have written since the backup. -/
private def lostTests : Check Unit := do
  let then_ := (openThesis.write "One. ").settle
  let now := (then_.write "Two. ").settle
  let (old, new) := ("One. " ++ mainText, "One. Two. " ++ mainText)
  expect "ada has written more since the backup" (now.stored "d1") new
  let back := (now.setBack then_).reconnect
  expect "the page shows what the server has" (back.text.replace "|" "", back.stored "d1") (old, old)
  check "and says so" (back.isTold && back.says "“Thesis” now shows the server's version, not the one that you had.") fun _ => back.words
  expect "what it had is there for them" (back.click "Save as a file").saved [("main.tex", new)]
  check "until they are done with it" ((back.click "Save as a file").isTold && !((back.click "Save as a file").click "Done").isAsked)
  check "or do not want it" (!(back.click "Discard it").isAsked)
  check "the browser asks before the page goes away with it" (back.host.app.isNeeded && !(back.click "Discard it").host.app.isNeeded)
  let others := ["a", "b", "c", "d", "e", "f", "g", "h"].foldl (·.remote "grace" "d1" [.insert ·]) (now.setBack then_)
  let late := others.reconnect
  expect "that is so as well once others have written past what the page has seen" (late.text.replace "|" "", late.stored "d1", late.isTold)
    ("hgfedcba" ++ old, "hgfedcba" ++ old, true)
  expect "with the same copy" (late.click "Save as a file").saved [("main.tex", new)]
  let on := ((late.point "Source").write "Three. ").settle
  expect "and they can go on from there" (on.text.replace "|" "") (on.stored "d1")

  let offline := now.cut.write "Three. "
  let sent := ((offline.setBack then_).mend).reconnect
  expect "what the server lacked anyway is in the copy, too" ((sent.click "Save as a file").saved, sent.stored "d1")
    ([("main.tex", "One. Two. Three. " ++ mainText)], old)
  expect "and nothing of it stays in the storage" (sent.browser.stored.length, sent.workspace.hasUnsaved) (0, false)

  let same := (now.remote "grace" "d1" [.retain 5, .delete 5]).settle
  let quiet := (same.setBack then_).reconnect
  expect "if the texts are the same, nobody hears anything" (quiet.isAsked, quiet.notice, quiet.text.replace "|" "") (false, "", old)
  let known := (then_.setBack then_).reconnect
  expect "nor if nothing is lost" (known.isAsked, known.notice, known.text) (false, "", then_.text)
  let typed := ((then_.cut.write "Two. ").setBack then_).mend.reconnect
  expect "what was written while the server was gone goes on as always" (typed.stored "d1", typed.isAsked) (new, false)

  let reader := openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  let read := (reader.remote "grace" "d1" [.insert "New. "]).settle
  let read := (read.setBack reader).reconnect
  expect "whoever only reads gets back what they have seen" (read.click "Save as a file").saved [("main.tex", "New. " ++ mainText)]
  for session in [back, late, on, sent, quiet, known, typed, read] do
    expect "no mistakes after a backup" session.browser.mistakes #[]

/-- What somebody types while the page finds out. -/
private def typingTests : Check Unit := do
  let then_ := ((openThesis.point "Source").write "One. ").settle
  let now := (then_.write "Two. ").settle
  let old := "One. " ++ mainText
  let connecting := (now.setBack then_).ring .reconnect
  let early := (connecting.hearUntil (· matches .differs _)).typeBlindly "ab"
  let answered := (early.hearUntil (· matches .differs _)).hear
  expect "the page asks for the text of the server" (answered.workspace.source.files.map (·.differs), answered.isAsked) (#[true], false)
  let waiting := answered.typeBlindly "cd"
  let back := waiting.settle
  expect "what is typed meanwhile does not get to the server" (back.stored "d1", back.text.replace "|" "") (old, old)
  expect "but into the copy" (back.click "Save as a file").saved [("main.tex", "One. Two. abcd" ++ mainText)]
  let on := (back.typeBlindly "ef gh").settle
  expect "and so does what they go on typing" ((on.click "Save as a file").saved, on.stored "d1")
    ([("main.tex", "One. Two. abcdef gh" ++ mainText)], old)
  let clicked := ((on.point "Source").typeBlindly "Three. ").settle
  check "until they go to the text" ((clicked.stored "d1").length == old.length + 7 && clicked.text.replace "|" "" == clicked.stored "d1")
  expect "which leaves the copy alone" (clicked.click "Save as a file").saved [("main.tex", "One. Two. abcdef gh" ++ mainText)]
  let lost := (waiting.lose.reconnect)
  expect "a connection that breaks in between changes nothing" ((lost.click "Save as a file").saved, lost.stored "d1")
    ([("main.tex", "One. Two. abcd" ++ mainText)], old)
  check "and the page has to stay open until then" (waiting.lose.host.app.isNeeded)
  let elsewhere := ((now.setBack then_).reconnect.point "New file").typeBlindly "new"
  expect "a field for something else keeps the keys" (elsewhere.stored "d1", elsewhere.called "Name" |>.map elsewhere.value) (old, some "new")
  for session in [back, on, clicked, lost, elsewhere] do expect "no mistakes while typing" session.browser.mistakes #[]

/-- What somebody says about a text that the server does not have. -/
private def sayingTests : Check Unit := do
  let then_ := hearGrace (openThesis post) "first theorem" "Which one?"
  let now := (swap then_ "second lemma" "third lemma").settle
  let offline := (now.click "Show or hide the comments, 1 on this file").cut
  let answered := (((find offline "first").press "ArrowLeft").fill "Answer to grace" "The first.").click "Answer"
  let back := ((say answered "third lemma" "That one.").setBack then_).mend.reconnect
  let texts := (back.backend.discussions.toList.flatMap fun (_, { comment, .. }) => comment.remarks.map (·.text)).mergeSort
  expect "an answer arrives, and a comment on what the server does not have reaches nobody" texts ["The first.", "Which one?"]
  check "but comes back to its writer" (back.says "That one." && back.says "The text that this is about is gone.") fun _ => back.words
  check "along with the text" back.isTold
  let same := ((swap (swap then_ "second lemma" "third lemma") "third lemma" "second lemma")).settle
  let same := ((say same.cut "second lemma" "That one.").setBack then_).mend.reconnect
  let marks := (same.backend.places.all.toList.filterMap (·.2.2)).map fun mark => letter.toList.drop mark.span.start |>.take mark.span.length
  check "if the text is the same, the comment finds its words" (marks.contains "second lemma".toList && !same.isAsked) fun _ => same.words
  let started := (Letter.start now.cut "third lemma" "Hm").setBack then_ |>.mend.reconnect
  expect "what is still being written stays in its field" ((started.called "New comment on “third lemma”").map started.value) (some "Hm")
  let sent := (started.withNode "New comment on “third lemma”" fun node =>
    started.dispatch .keyDown node (.key { key := "Enter", code := "", modifiers := command })).settle
  check "and needs other words before it is sent" (sent.says "Select something else for it" && sent.backend.discussions.size == 1)
  for session in [back, same, sent] do expect "no mistakes with comments after a backup" session.browser.mistakes #[]

/-- A version of a text that is not the one that the page has shown. -/
private def otherVersionTests : Check Unit := do
  let first := ((openVersions (openThesis paper)).click "10:12ada").settle
  let before := compared first
  let start := rewrite (Document.ofText (.ofString "")) { author := "ada", session := "", time := 0 } "" "Another paper.\n"
  let document := (List.range 9).foldl (init := start) fun document index =>
    rewrite document { author := "grace", session := s!"{index}", time := morning - 3600000 } "" s!"Line {index}.\n"
  let other := { paper with docs := paper.docs.insert "d1" document }
  let connecting := ((first.setBack (openThesis other)).ring .reconnect).hearUntil (· matches .history ..)
  let isEnabled (session : Session) : Bool := !(session.elements fun node element => element.tag == "button" &&
    session.words node == "Restore this version" && !element.settings.contains (".disabled", "true")).isEmpty
  check "a version can be brought back" (isEnabled first)
  check "but not before the page has it from the server as it is now" (!isEnabled connecting && compared connecting == before)
    fun _ => connecting.words
  let back := connecting.settle
  let chosen := (back.workspace.versions.bind (·.compared)).getD default
  let restored := (back.click "Restore this version").settle
  check "then it is the one on the page that comes back" (isEnabled back && restored.stored "d1" == chosen.2 && chosen.2.startsWith "Another")
    fun _ => back.words
  let gone := ((((openVersions (openThesis paper)).setBack (openThesis { paper with docs := thesis.docs })).reconnect))
  check "a version that is gone gives way to another choice" (gone.workspace.versions.any fun versions => versions.complaint.isNone)
  for session in [back, restored, gone] do expect "no mistakes with versions after a backup" session.browser.mistakes #[]

/-- Several files, and pages that are gone. -/
private def leftTests : Check Unit := do
  let then_ := ((openThesis.click "chapters").click "intro.tex").settle
  let one := (then_.write "x").settle
  let two := ((one.click "main.tex").settle.write "y").settle
  let back := (two.setBack then_).reconnect
  check "each file has a note of its own" (back.isTold && !back.isTold "intro.tex" && back.says "Another file comes after this one.")
    fun _ => back.words
  let first := back.click "Save as a file"
  expect "and is saved by itself" first.saved [("main.tex", "y" ++ mainText)]
  let second := first.click "Done"
  check "then comes the next one" (second.isTold "intro.tex" && !second.isTold) fun _ => second.words
  let last := second.click "Save as a file"
  expect "with its own text" last.saved [("intro.tex", "x" ++ introText)]
  check "after which there is nothing left to decide" (!(last.click "Done").isAsked &&
    !((back.click "Discard it").click "Discard it").isAsked)

  let then_ := openThesis
  let now := (then_.write "One. ").settle
  let offline := (now.cut.write "Two. ").rest
  let copy := [("main.tex", "One. Two. " ++ mainText)]
  for (where_, fragment) in [("in the project", "#p1"), ("in the list of projects", "")] do
    let next := (offline.setBack then_).mend.restart fragment |>.settle
    expect s!"what an earlier page has left comes back to them {where_}" (next.isTold, next.stored "d1") (true, mainText)
    expect s!"as a file {where_}" (next.click "Save as a file").saved copy
    expect s!"and then nothing is stored any more {where_}" ((next.click "Save as a file").click "Done").browser.stored.length 0
    expect s!"no mistakes {where_}" next.browser.mistakes #[]
  let closed := (offline.click "Typeproof, all projects").setBack then_ |>.mend
  let closed := (closed.ring .resend).settle
  expect "so do edits whose project was closed" ((closed.click "Save as a file").saved, closed.stored "d1") (copy, mainText)
  expect "no mistakes with what was left" (back.browser.mistakes ++ closed.browser.mistakes) #[]

/-- Ada and Grace write marks that occur nowhere else, each beside others and never inside one, and the server is set back again and
again. A mark that is broken is one that was meant for another text. -/
private def anyTests : Check Unit := do
  let marksIn (text : String) : List String := ((text.splitOn "<").drop 1).map fun rest => "<" ++ (rest.splitOn ">").headD "" ++ ">"
  let isWhole (text : String) : Bool := String.join (marksIn text) == text
  for round in [0:150] do
    let empty := { thesis with docs := thesis.docs.insert "d1" (.ofText (.ofString "")) }
    let mut session := (openThesis empty).point "Source"
    let mut earlier := #[session]
    let mut made : List String := []
    let mut seen : List String := []
    for step in [0:(← random 20 120)] do
      let mark := s!"<{step}>"
      match ← random 0 15 with
      | 0 | 1 | 2 | 3 =>
        session := session.typeBlindly mark
        made := mark :: made
      | 4 | 5 | 6 =>
        let places := (0 :: (session.stored "d1").toList.zipIdx.filterMap fun (c, index) => if c == '>' then some (index + 1) else none).toArray
        let place ← pick places
        session := session.remote "grace" "d1" ((if place = 0 then [] else [.retain place]) ++ [.insert mark])
        made := mark :: made
      | 7 =>
        if session.workspace.rest.isSome then
          session := (session.point "Source").press "ArrowUp" command
      | 8 => session := session.ring .storeEdits
      -- A backup can have the beginning of a mark, but then nobody could tell what has broken it.
      | 9 => if isWhole (session.stored "d1") then earlier := earlier.push session
      | 10 | 11 | 12 => session := session.serve
      | _ => session := session.hear
      if (← random 0 20) == 0 then session := session.lose.ring .reconnect
      if (← random 0 25) == 0 then
        let then_ := earlier[← random 0 (earlier.size - 1)]?.getD session
        session := (session.setBack then_).ring .reconnect
      seen := seen ++ (marksIn (((session.workspace.source.shown?.map (·.client.text.toString))).getD "")).filter (!seen.contains ·)
    session := session.settle
    let copies := session.host.app.outbox.refused.map (·.edits.client.text.toString)
    let texts := session.stored "d1" :: copies
    expect s!"the page and the server have the same text {round}" (session.text.replace "|" "") (session.stored "d1")
    for text in texts do
      let marks := marksIn text
      check s!"no mark is broken {round}" (isWhole text && marks.all made.contains) fun _ => s!"{texts}"
      check s!"or there twice {round}" (marks.eraseDups.length == marks.length) fun _ => text
    let all := texts.flatMap marksIn
    check s!"and whatever ada has seen is there or with her {round}" (seen.all all.contains) fun _ =>
      s!"{seen.filter (!all.contains ·)} are not in {texts}"
    expect s!"no mistakes {round}" session.browser.mistakes #[]

def backupTests : Check Unit := do
  lostTests
  typingTests
  sayingTests
  otherVersionTests
  leftTests
  anyTests

end WebTests
