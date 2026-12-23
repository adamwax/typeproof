import Tests.Web.Refusing
import Tests.Web.Touch

/-! What people say about the text: how they write and read it, and what comes of it when the text, the connection or the page
goes. -/

open Web Collab

namespace WebTests

/-! What the tests of comments and of suggestions share. -/
namespace Letter

def letter : String := "Dear editor,\nwe prove the first theorem here.\nThe second lemma was hard.\n"

/-- A project with a letter, a minute after the start of time. -/
def post (role : Role := .owner) : Backend := { thesis with
  docs := thesis.docs.insert "d1" (.ofText (.ofString letter)), now := 60000
  projects := [{ id := "p1", name := "Thesis", role }] }

def newComment : Modifiers := { command := true, alt := true }

def find (session : Session) (words : String) : Session :=
  ((session.press "f" command).fill "Find" words).press "Escape"

/-- Starts a comment on the next such words, up to the point where it could be sent. -/
def start (session : Session) (words said : String) : Session :=
  ((find session words).press "m" newComment).insert said

def say (session : Session) (words said : String) : Session := (start session words said).press "Enter" command

def spanOf (text words : String) : Span :=
  let start := ((text.splitOn words).headD "").length
  { start, stop := start + words.length }

/-- Grace says something about some words, as the server has them. -/
def hearGrace (session : Session) (words said : String) (id : CommentId := "g") (doc : DocId := "d1") : Session :=
  let document := (session.backend.docs[doc]?).getD default
  (session.comment "grace" id id (.start doc document.revision (spanOf document.text.toString words) said)).settle

/-- Grace puts something else in place of some words. -/
def swap (session : Session) (words others : String) (doc : DocId := "d1") (manner : Manner := .edit []) : Session :=
  session.remote "grace" doc [.retain (spanOf (session.stored doc) words).start, .insert others, .delete words.length] manner

/-- What the list says of each comment and suggestion. -/
def cards (session : Session) (p : Element → Bool := fun _ => true) : List String :=
  (session.elements fun _ element => element.tag == "article" && p element).map fun node =>
    ((session.browser.nodes[node]?).bind (·.settings.lookup "aria-label")).getD ""

/-- The card that the person is at. -/
def chosen (session : Session) : List String := cards session (·.settings.contains ("aria-current", "true"))

/-- What has the focus. -/
def focused (session : Session) : String :=
  ((session.browser.focused.bind (session.browser.nodes[·]?)).bind (·.settings.lookup "aria-label")).getD ""

end Letter

open Letter

/-- What the server has: the words that each comment is on by now, or nothing if they are gone, and all that was said. -/
private def kept (session : Session) : List (String × List (UserId × String)) :=
  let { discussions, places, docs, .. } := session.backend
  let all := places.all.toList.filterMap fun (id, doc, mark) => do
    let { comment, .. } ← discussions[id]?
    let { span, isGone } ← mark
    let document ← docs[doc]?
    return (if isGone then "" else document.text.slice span, comment.remarks.map fun { author, text, .. } => (author, text))
  all.mergeSort (·.1 ≤ ·.1)

private def newField : String := "New comment on “first theorem”"

private def newCommentTests : Check Unit := do
  let writing := start (openThesis post) "first theorem" "Which one?"
  expect "the words are tinted while someone writes about them" (writing.under "tint here", writing.under "tint") (["first theorem"], [])
  expect "nobody hears of it yet" (kept writing) []
  let sent := writing.press "Enter" command
  expect "it is in the list at once, and the text has the focus" (cards sent, focused sent)
    (["ada on “first theorem”: Which one?"], "Source")
  let said := sent.settle
  expect "the server has it" (kept said) [("first theorem", [("ada", "Which one?")])]
  check "with the time" (said.says "01:01")
  let again := (say said "second" "Really?").settle
  let again := (say again "Dear" "Hm").settle
  expect "comments are listed in the order of the text" (cards again)
    ["ada on “Dear”: Hm", "ada on “first theorem”: Which one?", "ada on “second”: Really?"]
  let inner := (say again "theorem" "What is that?").settle
  expect "the caret finds the innermost one" (chosen inner) ["ada on “theorem”: What is that?"]
  let word := (((openThesis post).press "ArrowDown").press "m" newComment).insert "Who?"
  expect "without a selection it is about the word at the caret" (kept (word.press "Enter" command).settle)
    [("we", [("ada", "Who?")])]
  let empty := (openThesis { thesis with docs := thesis.docs.insert "d1" default }).press "m" newComment
  check "about nothing there is nothing to say" (empty.says "Select what you want to say something about.")
  let moved := (find writing "second").press "m" newComment
  expect "until it is sent, it can go to other words" (kept (moved.press "Enter" command).settle)
    [("second", [("ada", "Which one?")])]
  let left := writing.press "Escape"
  expect "Escape goes back to the text and keeps what is written" (focused left, (left.called newField).map left.value)
    ("Source", some "Which one?")
  let closed := ((start (openThesis post) "first theorem" "").press "Escape")
  expect "but closes a field with nothing in it" (focused closed, (closed.called newField).isSome) ("Source", false)
  let cancelled := left.click "Cancel"
  expect "it can be cancelled" (cancelled.under "tint here", (cancelled.called newField).isSome) ([], false)
  let pointless := (start (openThesis post) "first theorem" " \n").press "Enter" command
  expect "blanks are no comment" (kept pointless.settle, focused pointless) ([], newField)
  expect "no mistakes with new comments" (inner.browser.mistakes ++ moved.browser.mistakes ++ cancelled.browser.mistakes ++
    closed.browser.mistakes) #[]

private def grace : String := "grace on “first theorem”: Which one?"

private def answeringTests : Check Unit := do
  let heard := hearGrace (openThesis post) "first theorem" "Which one?"
  expect "the text shows what others comment on" (heard.under "tint", heard.under "tint here") (["first theorem"], [])
  check "and the button how many comments there are" ((heard.called "Show or hide the comments, 1 on this file").isSome)
  let here := find heard "theorem"
  expect "at the words, the line below says it" (here.under "tint here", here.says "grace: Which one?") (["first theorem"], true)
  let opened := here.click "grace: Which one?"
  expect "which leads to the list" (cards opened, chosen opened, focused opened) ([grace], [grace], grace)
  let field := "Answer to grace"
  let answering := (opened.fill field "The one").comment "grace" "g2" "g" (.answer "I mean the last.")
  let answered := ((answering.withNode field fun node =>
    answering.dispatch .keyDown node (.key { key := "Enter", code := "", modifiers := command }))).settle
  expect "two people can answer at the same moment" (kept answered)
    [("first theorem", [("grace", "Which one?"), ("grace", "I mean the last."), ("ada", "The one")])]
  expect "and see both answers" (cards answered) [grace ++ " · 2 answers"]
  let done := answered.click "Done"
  expect "what is done leaves the list and the text" (cards done, done.under "tint", done.under "tint here") ([], [], [])
  check "for everyone" ((done.settle.backend.discussions["g"]?).any (·.comment.done.isSome))
  let listed := done.settle.click "Show those that are done"
  check "it is listed elsewhere, with whoever said so" (cards listed == [grace ++ " · 2 answers"] && listed.says "Done, says ada")
  let again := (listed.click "Open again").settle.click "Show those that are not done"
  expect "from where it can come back" (cards again, again.under "tint here") ([grace ++ " · 2 answers"], ["first theorem"])
  let foreign := done.settle.comment "grace" "g3" "g" (.answer "Not yet!") |>.settle
  expect "an answer opens it again" (cards foreign) [grace ++ " · 3 answers"]
  expect "no mistakes with answers" (again.browser.mistakes ++ foreign.browser.mistakes) #[]

private def changingTests : Check Unit := do
  let said := (say (hearGrace (openThesis post) "first theorem" "Oh?") "second lemma" "Which one?").settle
  let fields (session : Session) : List String := (session.elements fun _ element => element.tag == "textarea" &&
    element.settings.contains ("class", "field")).map session.value
  let changing := said.click "Change this comment"
  expect "a remark can be changed in its place" (fields changing) ["Which one?", ""]
  let changed := ((changing.fill "Change what you said" "Which of them?").click "Save").settle
  expect "and then everyone has the other words" (kept changed)
    [("first theorem", [("grace", "Oh?")]), ("second lemma", [("ada", "Which of them?")])]
  check "with a word about it" (changed.says "changed")
  let asked := changed.click "Delete this comment"
  check "before something is deleted, the page asks" (asked.says "Delete this comment?" && asked.says "This cannot be undone.")
  expect "Escape keeps it" (kept (asked.press "Escape").settle).length 2
  let deleted := (asked.click "Delete").settle
  expect "then it is gone, and the one before it has the focus" (kept deleted, cards deleted, focused deleted)
    ([("first theorem", [("grace", "Oh?")])], ["grace on “first theorem”: Oh?"], "grace on “first theorem”: Oh?")
  let editor := (hearGrace (openThesis (post .editor)) "first theorem" "Oh?")
  let editor := find (editor.click "Show or hide the comments, 1 on this file") "first"
  expect "only the owner can delete what others said"
    ((editor.called "Delete this comment").isSome, (said.called "Delete this comment").isSome) (false, true)
  expect "no mistakes with changes" (deleted.browser.mistakes ++ editor.browser.mistakes) #[]

/-- Going through the list with the keys. -/
private def keyTests : Check Unit := do
  let session := ["Dear", "first theorem", "second"].foldl (init := openThesis post) fun session words =>
    hearGrace session words "Hm" (id := words)
  let card (words : String) : String := s!"grace on “{words}”: Hm"
  let listed := ((session.press "k" command).fill "Go to a file or run a command" "go to the comments").press "Enter"
  expect "a command goes to the list" (focused listed) (card "Dear")
  let down := listed.press "ArrowDown"
  expect "the arrows go through it, and the text comes along" (focused down, chosen down, down.under "tint here")
    (card "first theorem", [card "first theorem"], ["first theorem"])
  let last := down.press "End"
  expect "End and Home go to its ends" (focused last, focused (last.press "Home")) (card "second", card "Dear")
  expect "which are the ends" (focused (last.press "ArrowDown"), focused (listed.press "ArrowUp")) (card "second", card "Dear")
  let back := down.press "Escape"
  expect "Escape leads back to the text" (focused back) "Source"
  let answering := back.press "m" newComment
  expect "from the words, the key for a comment leads to an answer" (focused answering) "Answer to grace"
  let answering := (answering.insert "Yes").press "ArrowDown"
  expect "in a field, the arrows stay there" (focused answering) "Answer to grace"
  let answered := answering.press "Enter" command
  expect "after an answer the comment has the focus" (focused answered) (card "first theorem" ++ " · 1 answer")
  let elsewhere := find answered "hard"
  expect "elsewhere the caret is at no comment" (chosen elsewhere) []
  let pushed := (swap (find answered "first") "Dear" "My very dear").settle
  expect "edits of others do not take the person anywhere" (chosen pushed) (chosen answered)
  let onto := (session.remote "grace" "d1" [.delete 4]).settle
  expect "nor to a comment" (chosen onto) []
  expect "no mistakes with keys" (answered.browser.mistakes ++ pushed.browser.mistakes ++ onto.browser.mistakes) #[]

/-- Where comments go when the text changes. -/
private def followingWordsTests : Check Unit := do
  let session := (hearGrace (openThesis post) "first theorem" "Which one?").click "Show or hide the comments, 1 on this file"
  let typed := find session "theorem"
  let typed := ((typed.press "ArrowLeft").write "great ").settle
  expect "words in between belong to it" (typed.under "tint here", kept typed)
    (["first great theorem"], [("first great theorem", [("grace", "Which one?")])])
  let gone := (swap session "first theorem" "").settle
  check "once the words are gone, the list says so" (gone.says "This text is gone." && gone.under "tint" == [])
  let back := (swap gone "prove the " "prove the first theorem").settle
  expect "until they are back" (back.says "This text is gone.", back.under "tint") (false, ["first theorem"])
  let own := (find session "first theorem").press "Backspace"
  check "one's own edits count at once" (own.says "This text is gone.")
  expect "and so does undoing them" ((own.press "z" command).settle.under "tint here") ["first theorem"]
  let cut := (swap session "we prove the first theorem here.\n" "").settle
  let moved := (swap cut "Some " "we prove the first theorem here.\nSome " (doc := "d3")).settle
  expect "words that move to another file take it along" (cards moved, moved.says "In other files", moved.says "chapters/intro.tex")
    ([], true, true)
  let there := (moved.click "chapters/intro.tex").settle
  expect "where it is a click away" (cards there, there.under "tint") ([grace], ["first theorem"])
  expect "no mistakes when words move" (typed.browser.mistakes ++ back.browser.mistakes ++ own.browser.mistakes ++
    there.browser.mistakes) #[]

/-- What the person gets back that nobody else can see. -/
private def returnedTests : Check Unit := do
  let isBack (session : Session) (reason : String) : Bool :=
    session.says "Nobody else can see what you wrote" && session.says reason
  let words (session : Session) : List (String × List (UserId × String)) := kept session
  let gone := (swap (start (openThesis post) "first theorem" "Which one?") "first theorem" "lemma").settle
  let tried := gone.press "Enter" command
  check "a comment on words that somebody has deleted is not sent"
    (tried.says "The text that this is about is gone." && (tried.called newField).map tried.value == some "Which one?")
  let again := (find tried "lemma").press "m" newComment
  expect "but what is written can go to others" (words (again.press "Enter" command).settle) [("lemma", [("ada", "Which one?")])]
  let written := (((openThesis post).cut.press "End").write " x new")
  let lost := (say written "new" "Good?").press "Backspace"
  let lost := (lost.mend.ring .reconnect).settle
  check "words that the server never had have no comments" (isBack lost "The text that this is about is gone.") fun _ => lost.words
  let copied := lost.click "Copy it"
  expect "the person can copy the text" (copied.browser.clipboard, isBack copied "") (some "Good?", false)
  let heard := (hearGrace (openThesis post) "first theorem" "Which one?").click "Show or hide the comments, 1 on this file"
  let answering := ((find heard "first").press "ArrowLeft").fill "Answer to grace" "This one"
  let deleted := (answering.comment "grace" "g2" "g" (.withdraw "g")).settle
  check "an answer to a comment that is deleted meanwhile" (isBack deleted "Somebody has deleted that comment.") fun _ => deleted.words
  let sent := (answering.click "Answer").comment "grace" "g2" "g" (.withdraw "g")
  check "also if it is on its way" (isBack sent.settle "Somebody has deleted that comment.") fun _ => sent.settle.words
  let demoted := { answering with backend := { answering.backend with projects := [{ id := "p1", name := "Thesis", role := .viewer }] } }
  let demoted := (demoted.click "Answer").settle
  check "or if the person may not comment any more" (isBack demoted "Your role in this project does not allow that.")
  let dropped := (((find heard "second").press "m" newComment).insert "Hm").announce (.treeChanged "grace" (.delete "d1"))
  check "or once the file is gone" (isBack dropped.settle "That file has been deleted.") fun _ => dropped.settle.words
  let dropped := (answering.announce (.treeChanged "grace" (.delete "d1"))).settle
  check "also in an answer" (isBack dropped "That file has been deleted." && dropped.says "This one") fun _ => dropped.words
  expect "no mistakes with what comes back" (copied.browser.mistakes ++ deleted.browser.mistakes ++ demoted.browser.mistakes ++
    dropped.settle.browser.mistakes) #[]

/-- Comments while the connection is gone, and pages that go before the server has them. -/
private def offlineTests : Check Unit := do
  let offline := say (((openThesis post).cut.press "End").write " and friends") "friends" "Who?"
  check "it says that it waits" (offline.says "Is sent once you are back online." && offline.host.app.isNeeded)
  let whole : List (String × List (UserId × String)) := [("friends", [("ada", "Who?")])]
  let back := (offline.mend.ring .reconnect).settle
  expect "it goes out after the words that it is about" (kept back, back.says "Is sent once") (whole, false)
  let stored := offline.rest
  expect "meanwhile the storage has it" (stored.browser.stored.length, stored.host.app.isNeeded) (1, false)
  let renewed := stored.mend.restart.settle
  expect "if the page goes, the next one sends it" (kept renewed, renewed.browser.stored.length) (whole, 0)
  let elsewhere := (stored.mend.restart "").settle
  expect "also from the list of projects" (kept elsewhere, elsewhere.browser.stored.length) (whole, 0)
  let online := (say (openThesis post) "first theorem" "Which one?").serveAll
  expect "a comment that arrived just before the connection broke is there once"
    (kept (online.lose.ring .reconnect).settle) [("first theorem", [("ada", "Which one?")])]
  let only := ((say (openThesis post).cut "first theorem" "Which one?").rest.mend.restart "").settle
  expect "without any edit, the person hears of comments" only.notice "Your last comments on “main.tex” in “Thesis” are saved now."
  let answered := hearGrace (openThesis post) "first theorem" "Which one?"
  let answered := (((find answered "first").press "ArrowLeft").press "m" newComment).insert "This"
  let answered := answered.settle.cut.press "Enter" command
  let late := (answered.rest.comment "grace" "g2" "g" (.withdraw "g")).mend.restart ""
  let late := late.settle
  check "an answer that comes too late can be saved as a file" (late.says "Your last comments on “main.tex” could not be saved" &&
    late.says "Somebody has deleted that comment.") fun _ => late.words
  expect "with the words that it is about" (late.click "Save as a file").saved [("Comments on main.tex.txt", "“first theorem”: This\n")]
  expect "no mistakes offline" (back.browser.mistakes ++ renewed.browser.mistakes ++ late.browser.mistakes) #[]

  let writing := (start (openThesis post) "first theorem" "Which one?").update.reconnect.ring .reload
  check "a page that loads itself again" writing.isLeaving
  let isLocked (session : Session) : Bool := (session.called newField).any fun field =>
    ((session.browser.nodes[field]?).bind (·.settings.lookup "readonly")).isSome
  expect "takes nothing more in a field, unless it has to stay" (isLocked writing, isLocked (writing.ring .reload)) (true, false)
  let leaving := (hearGrace (openThesis post) "first theorem" "Which one?").click "Show or hide the comments, 1 on this file"
  let leaving := leaving.update.reconnect.ring .reload
  let answering := ((find leaving "first").press "ArrowLeft").press "m" newComment
  for (what, late) in [("a comment", say leaving "second" "Really?"), ("an answer", (answering.insert "This").press "Enter" command),
      ("that something is done", leaving.click "Done")] do
    expect s!"{what} that the next page would not have does not show" (cards late, late.browser.mistakes) ([grace], #[])
  let next := writing.renew.settle
  expect "goes on with a comment that someone is writing" (focused next, (next.called newField).map next.value, next.under "tint here")
    (newField, some "Which one?", ["first theorem"])
  expect "which can be sent from there" (kept (next.press "Enter" command).settle) [("first theorem", [("ada", "Which one?")])]
  let changed := (swap writing "Dear" "Hi").renew.settle
  check "unless the text is another one by then" ((changed.press "Enter" command).says "The text that this is about is gone.")
  let answer := (hearGrace (openThesis post) "first theorem" "Which one?")
  let answer := (((find answer "first").press "ArrowLeft").press "m" newComment).insert "This"
  let answer := (answer.update.reconnect.ring .reload).renew.settle
  expect "or with an answer" (focused answer, (answer.called "Answer to grace").map answer.value) ("Answer to grace", some "This")
  expect "no mistakes with new pages" (next.browser.mistakes ++ changed.browser.mistakes ++ answer.browser.mistakes) #[]

private def roleTests : Check Unit := do
  let open_ (role : Role) : Session := hearGrace (openThesis (post role)) "first theorem" "Which one?"
  let reader := open_ .viewer
  let pressed := (find reader "second").press "m" newComment
  expect "whoever only reads sees nothing of comments" (reader.under "tint", (reader.called "Show or hide the comments").isSome,
    (pressed.elements fun _ element => element.tag == "textarea").length) ([], false, 1)
  let commenter := (find (open_ .commenter) "second").press "m" newComment
  let commenter := ((commenter.insert "Really?").press "Enter" command).settle
  expect "whoever may comment can do so" (kept commenter)
    [("first theorem", [("grace", "Which one?")]), ("second", [("ada", "Really?")])]
  expect "but changes nothing for good"
    (((commenter.write "x").settle.backend.docs["d1"]?).map (String.ofList ·.draft.original)) (some letter)
  expect "no mistakes with roles" (pressed.browser.mistakes ++ commenter.browser.mistakes) #[]

/-- What somebody is writing when they may not comment any more. -/
private def unfinishedTests : Check Unit := do
  let writing := start (openThesis post) "first theorem" "Which one?"
  let answering := ((find (hearGrace (openThesis post) "second lemma" "Hm?") "second").press "ArrowLeft").press "m" newComment
  let answering := (find (answering.insert "Yes") "first theorem").press "m" newComment
  let sorry_ := "You are not a member of this project any more."
  for (how, session, words) in [
      ("by a reader", ((writing.appoint .viewer).announce (.role .viewer)).settle, "“first theorem”: Which one?\n"),
      ("by someone who is taken out", (writing.dismiss sorry_).settle, "“first theorem”: Which one?\n"),
      ("in an answer", (answering.dismiss sorry_).settle, "“second lemma”: Yes\n")] do
    check s!"an unfinished comment is offered as a file {how}" (session.says "Your last comments on “main.tex” could not be saved")
      fun _ => session.words
    let file := session.click "Save as a file"
    expect s!"with the words that it is about {how}" file.saved [("Comments on main.tex.txt", words)]
    expect s!"once {how}" ((file.click "Done").says "could not be saved", (file.click "Done").browser.mistakes) (false, #[])
  let reader := ((writing.appoint .viewer).announce (.role .viewer)).settle.click "Discard them"
  let again := ((reader.appoint .commenter).announce (.role .commenter)).settle
  expect "and nothing of it is left if they may comment again" ((again.called newField).isSome, again.under "tint here")
    (false, [])
  let editor := ((writing.appoint .commenter).announce (.role .commenter)).settle
  expect "whoever may still comment goes on with it" ((editor.called newField).map editor.value) (some "Which one?")

/-- What people say while the server cannot save anything. -/
private def fullDiskTests : Check Unit := do
  let full := "The server cannot save. Your edits are kept."
  let said := (say (openThesis post).fillDisk "first theorem" "Which one?").settle
  expect "a comment that cannot be saved is still in the list" (kept said, cards said) ([], ["ada on “first theorem”: Which one?"])
  check "which says so" (said.says full && said.says "The server cannot save this yet.")
  let answered := ((((find said "first").press "ArrowLeft").press "m" newComment).insert "This one").press "Enter" command
  let answered := answered.settle.ring .sendAgain |>.settle
  expect "the person can go on with it" (kept answered, answered.says "Nobody else can see") ([], false)
  let whole := [("first theorem", [("ada", "Which one?"), ("ada", "This one")])]
  let saved := (answered.clearDisk.ring .sendAgain).settle
  expect "once there is room, the server has everything in its order" (kept saved) whole
  check "and the page says so" (saved.says "Saved" && !saved.says "yet." && (saved.pause? .sendAgain).isNone)
  let left := (answered.click "Typeproof, all projects").settle
  let elsewhere := (left.clearDisk.ring .resend).settle
  expect "also from the list of projects" (kept elsewhere, elsewhere.browser.stored.length) (whole, 0)
  let both := ((((openThesis post).fillDisk.press "End").write " and friends").settle)
  let both := (say both "friends" "Who?").settle
  let both := (both.clearDisk.ring .sendAgain).settle
  expect "a comment on words that are not saved either comes after them" (kept both) [("friends", [("ada", "Who?")])]
  expect "no mistakes when nothing can be saved" (saved.browser.mistakes ++ elsewhere.browser.mistakes ++
    both.browser.mistakes) #[]

/-- Fingers on a phone, where the list and the keyboard take room from the text, and nobody has a key for comments. -/
private def fingerTests : Check Unit := do
  let heard := (hearGrace (phone post) "first theorem" "Which one?").showText
  let word (session : Session) (column : Nat) : Session := session.tap (inText session 2 column) 2
  expect "the keys have nothing to comment on at first" ((heard.tap (inText heard 2 5)).called "Comment").isSome false
  let started := (word heard 5).click "Comment"
  expect "a word that a finger selects can be commented on" (started.under "tint here", focused started) (["second"], "New comment on “second”")
  let sent := (started.insert "Really?").click "Comment"
  expect "the keyboard goes when that is sent" (sent.browser.focused, sent.shows "keys") (none, false)
  expect "and the list stays" (cards sent.settle) [grace, "ada on “second”: Really?"]
  expect "unless it only came for a comment that is cancelled" (cards (started.click "Cancel")) []
  let listed := (heard.click "Show or hide the comments, 1 on this file").showText
  expect "a list that was there before stays" (cards (((word listed 5).click "Comment").click "Cancel")) [grace]
  let resize (session : Session) (covered : Float) : Session :=
    let session := { session with browser := { session.browser with other := #[] } }
    session.happen (.dom .resize NodeId.window NodeId.window (.view (windowOf 390 664 covered)))
  let writing := listed.tap (inText listed 1 14)
  let covered := resize writing 290
  let back := resize (covered.click "Hide the keyboard") 0
  let isRevealed (session : Session) : Bool := (session.called grace).any fun card =>
    session.browser.other.any fun | .reveal node .. => node == card | _ => false
  expect "the comment at the caret is in view again when the keyboard is gone" (isRevealed covered, isRevealed back) (false, true)
  let elsewhere := heard.showTab "PDF"
  let shown := (((elsewhere.press "k" command).fill "Go to a file or run a command" "Show or hide the comments").press "Enter").settle
  expect "a list that cannot show leads to where it can" (shown.workspace.tab, cards shown) (.source, [grace])
  let reader := (hearGrace (phone (post .viewer)) "first theorem" "Which one?").showText
  expect "there is no such key for whoever only reads" 
    (((word reader 5).called "Copy").isSome, ((word reader 5).called "Comment").isSome) (true, false)
  expect "no mistakes with fingers" (sent.browser.mistakes ++ back.browser.mistakes ++ shown.browser.mistakes) #[]

/-- Whatever happens to the page and the connection, every comment arrives exactly once, and on the words that it was made on. -/
private def arrivingTests : Check Unit := do
  for round in [0:150] do
    let mut session := (openThesis post).write "\n" |>.press "ArrowUp"
    let mut words : List (String × List (UserId × String)) := []
    for turn in [0:(← random 10 60)] do
      let { source, .. } := session.workspace
      let canWrite := source.shown?.isSome && focused session == "Source"
      match ← random 0 16 with
      | 0 | 1 | 2 =>
        if canWrite then
          let name := s!"w{turn}w"
          session := session.write s!" {name}"
          if (← random 0 1) == 0 then
            session := ((session.press "m" newComment).insert name).press "Enter" command
            -- A page that loads itself again takes neither the words nor a comment.
            if source.canWrite then words := (name, [("ada", name)]) :: words
      | 3 =>
        let place := if (← random 0 1) == 0 then 0 else (session.stored "d1").length
        session := session.remote "grace" "d1" [.retain place, .insert (if place = 0 then "\ng\n" else "g")]
      | 4 => session := session.rest
      | 5 => session := if session.isCut then session.mend else session.cut
      | 6 => session := (session.ring .reconnect).ring .resend
      | 7 => if (← random 0 2) == 0 then session := session.rest.restart
      | 8 => if (← random 0 3) == 0 then session := session.update
      | 9 | 10 => session := if session.isLeaving then session.renew else session.ring .reload
      | 11 | 12 | 13 => session := session.serve
      | _ => session := session.hear
    session := session.mend
    for _ in [0:4] do
      session := ((session.settle.ring .reconnect).settle.ring .resend).settle.ring .closeNotice
      if session.says staleWords then session := session.click "Reload"
      session := (if session.isLeaving then session else session.ring .reload).renew
    session := session.settle.rest.settle
    expect s!"every comment arrives once {round}" (kept session) (words.mergeSort (·.1 ≤ ·.1))
    expect s!"and nothing else is left {round}" (session.browser.stored.length, session.browser.mistakes) (0, #[])

def commentingTests : Check Unit := do
  newCommentTests
  answeringTests
  changingTests
  keyTests
  followingWordsTests
  returnedTests
  offlineTests
  roleTests
  unfinishedTests
  fullDiskTests
  fingerTests
  arrivingTests

end WebTests
