import Tests.Web.Focus
import Tests.Web.Touch

/-! What comes up by itself while somebody is writing. It takes neither their keys nor what they write. -/

open Web Collab

namespace WebTests

private def isRefused (session : Session) (name : String := "main.tex") : Bool :=
  session.says s!"Your last edits to “{name}” could not be saved"

private def hasFocus (session : Session) (name : String) : Bool :=
  session.browser.focused.isSome && session.browser.focused == session.called name

/-- The introduction in a project without its main file. -/
private def writing : Session :=
  let session := openThesis { thesis with tree := (thesis.tree.change (.delete "d1")).getD ∅ }
  ((session.click "chapters").click "intro.tex").settle.point "Source"

/-- Another page goes away that has edits of the main file, which the server refuses. -/
private def refuse (session : Session) : Session :=
  let { stored, .. } := (openThesis.cut.write "ab").rest.browser
  let session := { session with browser := { session.browser with stored } }
  (stored.foldl (init := session) fun session (name, data) => session.happen (.inherited name data)).settle

private def openTextTests : Check Unit := do
  let written := writing.typeBlindly "cd"
  let asked := refuse written
  check "the person hears that the server has refused something" (isRefused asked) fun _ => asked.words
  let on := (asked.typeBlindly " ef\ng h").settle
  expect "and goes on writing, with spaces and Enter" (on.stored "d3", on.isInText) ("cd ef\ng h" ++ introText, true)
  expect "which answers nothing" (isRefused on, on.browser.stored.length) (true, 1)
  let saved := asked.point "Save as a file"
  expect "a click saves the text" saved.saved [("main.tex", "ab" ++ mainText)]
  let done := ((saved.typeBlindly " e").point "Done").typeBlindly "f\n"
  expect "and leaves the keys where they are" (done.settle.stored "d3", isRefused done) ("cd ef\n" ++ introText, false)

  let tab (session : Session) : Session := (session.press "Escape").press "Tab"
  let there := tab asked
  check "Escape and Tab lead to it" (hasFocus there "Save as a file")
  expect "without a change to the text" (there.settle.stored "d3") ("cd" ++ introText)
  let back := there.press "Escape"
  check "Escape leads back" (back.isInText && isRefused back)
  let kept := there.typeBlindly " "
  let answered := (kept.moveFocus (kept.called "Done")).typeBlindly "\n"
  expect "and so does an answer" (isRefused answered, (answered.typeBlindly "e").settle.stored "d3") (false, "cde" ++ introText)
  let indented := (asked.press "Tab").settle
  check "Tab by itself indents" (indented.isInText && indented.stored "d3" != "cd" ++ introText)
  let indented := (tab written).settle
  check "also after Escape if there is nothing to decide about" (!isRefused indented && indented.isInText &&
    indented.stored "d3" != "cd" ++ introText)

  let naming := refuse ((writing.point "New file").typeBlindly "no")
  let named := ((naming.typeBlindly "te").point "Discard them").typeBlindly "s.tex\n"
  check "a field for a name keeps the keys, too" (!isRefused named && named.settle.workspace.files.leaves.any (·.node.name == "notes.tex"))
    fun _ => named.settle.words
  let other := { there with backend := { there.backend with docs := there.backend.docs.insert "other" (.ofText (.ofString "New.\n")) } }
  let other := (((other.rearrange "grace" (.replace "d3" "other")).settle.moveFocus (there.called "Discard them")).typeBlindly "\nxy").settle
  expect "another text that has come meanwhile gets no keys" (isRefused other, other.stored "other") (false, "New.\n")
  for session in [on, done, back, answered, named, other] do
    expect "no mistakes while something waits for an answer" session.browser.mistakes #[]

/-- Texts that somebody closes while the person is writing in them. -/
private def closedTextTests : Check Unit := do
  let start := (((openThesis.click "chapters").click "intro.tex").settle.typeBlindly "ab").settle
  let start := { start with backend := { start.backend with docs := start.backend.docs.insert "other" (.ofText (.ofString "New.\n")) } }
  let texts (session : Session) : List String := ["d1", "d3", "other"].map session.stored
  let savedFrom (session : Session) : List (String × String) := (session.point "Save as a file").saved
  for (how, change) in [("deleted", TreeChange.delete "d3"), ("deleted with its folder", .delete "d2"), ("replaced", .replace "d3" "other")] do
    let closed := ((start.typeBlindly " c").rearrange "grace" change).settle
    let typed := (closed.typeBlindly " d\ne").settle
    expect s!"what is typed after a text is {how} gets into no other one" (texts typed) (texts closed)
    expect s!"but into what can be saved" (isRefused typed "intro.tex", savedFrom typed) (true, [("intro.tex", "ab c d\ne" ++ introText)])
    let more := (typed.point "Save as a file").typeBlindly "f"
    expect "also after that" (savedFrom more) [("intro.tex", "ab c d\nef" ++ introText)]
    let closed := (start.rearrange "grace" change).settle
    check s!"there is nothing to save if the server has everything of a text that is {how}" !(isRefused (closed.typeBlindly " \n") "intro.tex")
    let late := closed.typeBlindly "x y"
    expect "until somebody types more" (isRefused late "intro.tex", savedFrom late) (true, [("intro.tex", "abx y" ++ introText)])
    let dropped := (late.point "Discard them").typeBlindly "z"
    check "it can be dropped" !(isRefused dropped "intro.tex")
    let away := ((late.point "main.tex").settle.typeBlindly "m n").settle
    expect "whoever goes to another file writes there" (away.stored "d1", savedFrom away) ("m n" ++ mainText, [("intro.tex", "abx y" ++ introText)])
    for session in [more, dropped, away] do expect s!"no mistakes once a text is {how}" session.browser.mistakes #[]

  let composing := (start.retype 0 "" (kinds := [.compositionStart])).retype 0 "wor"
  let closed := (composing.rearrange "grace" (.delete "d3")).settle
  expect "a word that is being composed is saved as well" (savedFrom closed) [("intro.tex", "abwor" ++ introText)]
  let there := (closed.typeBlindly "d").press "Tab"
  check "Tab leads from there to the answer" (hasFocus there "Save as a file")

/-- Comments that nobody else gets to see. -/
private def returnedCommentTests : Check Unit := do
  let chosen := (((openThesis.cut.write "new").press "f" command).fill "Find" "new").press "Escape"
  let sent := ((chosen.press "m" { command := true, alt := true }).insert "Why?").press "Enter" command
  let isBack (session : Session) : Bool := session.says "Nobody else can see what you wrote" && session.says "Why?"
  let back := ((sent.press "Backspace").mend.ring .reconnect).settle
  check "a comment comes back" (isBack back) fun _ => back.words
  let on := back.typeBlindly "x \ny"
  check "while the person goes on writing" (isBack on && on.isInText && on.text.startsWith "x \ny|") fun _ => on.text
  let copied := on.point "Copy it"
  expect "a click copies it" (copied.browser.clipboard, isBack copied, copied.isInText) (some "Why?", false, true)
  let answered := (((back.press "Escape").press "Tab").typeBlindly " ")
  expect "and so does a key after Escape and Tab" (answered.browser.clipboard, isBack answered, answered.isInText) (some "Why?", false, true)
  expect "no mistakes when a comment comes back" (copied.browser.mistakes ++ answered.browser.mistakes) #[]

def asideTests : Check Unit := do
  openTextTests
  closedTextTests
  returnedCommentTests

end WebTests
