import Tests.Web.Outbox
import Tests.Web.Pages
import Tests.Web.Touch

/-! A project opens where the person was the last time. -/

open Web Collab

namespace WebTests

/-- A chapter that is longer than the window. -/
private def longChapter : String := String.join ((List.range 100).map fun line => s!"Line {line + 1} of the chapter.\n")

private def longThesis : Backend := { twoProjects with docs := thesis.docs.insert "d3" (.ofText (.ofString longChapter)) }

namespace Session

/-- The browser tells how much of the text shows. It is scrolled as far as the client has asked for, or as the person has done. -/
private def scrollText (session : Session) (top? : Option Float := none) : Session :=
  let editor := (session.withClass "editor").getD 0
  let top := (top? <|> (session.browser.scrolls.filter (·.1 == editor)).back?.map (·.2)).getD 0
  session.dispatch (if top?.isSome then .scroll else .resize) editor (.view {
    left := 0, top, width := 700, height := 440, contentWidth := 700, contentHeight := 3000 })

private def clickText (session : Session) (row column : Nat) : Session :=
  let { node, pointed, .. } := inText session row column
  (session.dispatch .mouseDown node (.pointer { pointed with buttons := 1 })).dispatch .pointerUp node (.pointer pointed)

private def scrollPdf (session : Session) (top : Float) : Session :=
  session.dispatch .scroll (pdfPane session) (.view {
    left := 0, top, width := 636, height := 700, contentWidth := 636, contentHeight := 2472 })

private def goBack (session : Session) : Session := (session.click "Typeproof, all projects").settle

private def goIn (session : Session) : Session := (session.click "Thesis").settle.scrollText

/-- An address leads the page somewhere else. -/
private def visit (session : Session) (fragment : String) : Session :=
  (session.happen (.moved { origin := "http://localhost", path := "/", fragment })).settle

/-- The person goes to another window, or comes from there. -/
private def turnAway (session : Session) : Session := session.happen (.dom .blur NodeId.window NodeId.window .none)
private def comeBack (session : Session) : Session := (session.happen (.dom .focus NodeId.window NodeId.window .none)).settle

/-- How far down somebody sees the PDF, from now on until everything has arrived. -/
private partial def showsPdfAt (session : Session) (seen : List Float := []) : List Float :=
  let { shown, book, .. } := session.workspace.viewer
  let seen := if shown.width ≤ 0 || book.sizes.isEmpty || seen.contains shown.top then seen else seen ++ [shown.top]
  if !session.outgoing.isEmpty then session.serve.showsPdfAt seen
  else if !session.incoming.isEmpty then session.hear.showsPdfAt seen
  else seen

/-- The line that the caret is in, and how far that is from the top of the view. -/
private def spot (session : Session) : String × Float :=
  let before := (session.text.splitOn "|").headD ""
  let line := ((session.text.splitOn "\n").find? (·.contains '|')).getD ""
  (line, 22 * ((before.splitOn "\n").length - 1).toFloat - session.workspace.source.frame.top)

end Session

/-- The chapter with the caret in its fiftieth line, 178 pixels below the top of the view. -/
private def reading : Session :=
  let session := ((openThesis longThesis).scrollText.click "chapters").click "intro.tex"
  (session.settle.scrollText.scrollText (some 900)).clickText 49 10

private def here : String × Float := ("Line 50 of| the chapter.", 178)

private def placeTests : Check Unit := do
  let there := reading
  expect "somebody reads a chapter" there.spot here
  let away := there.goBack
  let back := away.goIn
  expect "a project opens with the file that they had open, at the same place" (back.workspace.current, back.spot) (some "d3", here)
  expect "and nothing is wrong" (back.notice, back.browser.mistakes) ("", #[])

  let caret := ((there.text.splitOn "|").headD "").length
  let others (op : Op) (session : Session := away) : Session := (session.remote "grace" "d3" op).goIn
  for (name, op, expected) in [
      ("above it", [Step.insert "% by grace\n% again\n"], here), ("and taken lines away", [.delete 38], here),
      ("right behind it", [.retain caret, .insert " all"], ("Line 50 of| all the chapter.", 178)),
      ("the words around it", [.retain (caret - 3), .delete 7], ("Line 50| chapter.", 178))] do
    expect s!"it is the same place if others have changed something: {name}" (others op).spot expected
  let looking := (there.scrollText (some 220)).goBack
  expect "without the caret in view, that is what was at the top" (others [.insert "% by grace\n"] looking).workspace.source.frame.top 242

  let writing := (there.write "ten").goBack
  expect "what was still on its way is before the caret" (writing.stored "d3" == longChapter, writing.goIn.spot)
    (false, ("Line 50 often| the chapter.", 178))
  let unsent := (((there.cut.write "ten").goBack.mend.ring .resend).settle).goIn
  expect "also if it took longer" unsent.spot ("Line 50 often| the chapter.", 178)

  let newer := (there.remote "grace" "d3" [.insert "% by grace\n"]).settle.goBack
  let restored := { newer with backend := { newer.backend with
    docs := newer.backend.docs.insert "d3" (.ofText (.ofString ("% by grace\n" ++ longChapter))) } }.goIn
  expect "a server that does not know what has changed leaves it at the line" (restored.spot, restored.notice) (here, "")
  let gone := { away with backend := { away.backend with tree := (away.backend.tree.change (.delete "d3")).getD ∅ } }.goIn
  expect "a file that is gone makes room for the main file" (gone.text, gone.workspace.gone.isNone) ("|" ++ mainText, true)
  let garbled := { away with browser := { away.browser with remembered := [("ada p1", ⟨#[1, 2, 3]⟩)] } }.goIn
  expect "what nobody can read does no harm" garbled.text ("|" ++ mainText)

  for steps in [1, 4, 8, 12] do
    let half := steps.fold (init := away.click "Thesis") fun _ _ session => session.serve.hear
    expect s!"a connection that breaks after {steps} steps changes nothing" half.lose.reconnect.scrollText.spot here

  let two := ((there.click "main.tex").settle.scrollText.clickText 1 8).goBack.goIn
  expect "each file has its own place" (two.spot, (two.click "intro.tex").settle.scrollText.spot) (("\\begin{d|ocument}", 22), here)
  let notes := there.visit "#p2"
  expect "and so has each project" (notes.workspace.project.name, notes.text) ("Notes", "|" ++ mainText)
  expect "also if a link leads from one to the other" (notes.visit "#p1").scrollText.spot here

/-- Which windows and people share what the browser remembers. -/
private def windowTests : Check Unit := do
  let there := reading
  let step := there.press "ArrowDown"
  expect "the browser does not hear of every step" (step.browser.remembered.length, step.restart.settle.text) (0, "|" ++ mainText)
  let told := step.ring .remember
  expect "but every few seconds" told.restart.settle.scrollText.spot ("Line 51 of| the chapter.", 200)
  check "and nothing if the person does nothing" (!told.browser.timers.contains Alarm.remember.timer)
  expect "a page that is loaded again is where it was" there.reload.settle.scrollText.spot here
  let renewed := (((there.click "main.tex").settle.update.reconnect.ring .reload).renew.settle.click "intro.tex").settle.scrollText
  expect "also after an update, in every file" renewed.spot here

  let first := there.turnAway
  let second := first.restart.settle.scrollText
  expect "a second window starts where the first is" second.spot here
  let second := ((second.click "main.tex").settle.scrollText.clickText 1 8).turnAway
  let first := { first with browser := { first.browser with remembered := second.browser.remembered } }
  expect "each keeps its own place" (first.reload.settle.scrollText.spot, second.reload.settle.text) (here, second.text)
  expect "the next one starts where the person was last" (first.close.settle.text, second.close.settle.text) (second.text, second.text)
  expect "which is the first if they come back to it" first.comeBack.goBack.goIn.spot here

  let other : String × ByteArray := ("grace p1", .empty)
  let shared := { there with browser := { there.browser with remembered := [other] } }.goBack
  expect "the browser remembers people by their names" (shared.browser.remembered.map (·.1)) ["ada p1", "grace p1"]
  let out := shared.goIn.signOut.settle
  expect "and forgets whoever signs out" (out.browser.remembered.map (·.1), out.browser.own.isNone) (["grace p1"], true)
  let sent := shared.goIn.dismiss "You are not a member of this project any more."
  expect "no mistakes in several windows" (first.browser.mistakes ++ second.browser.mistakes ++ out.browser.mistakes ++ sent.browser.mistakes) #[]

/-- How the page is set up, and the PDF. -/
private def pageTests : Check Unit := do
  let pages := (List.range 4).map fun page => [s!"Page {page + 1}"]
  let start := openThesis { longThesis with pdf := some (paperWith pages) }
  let set := (((start.click "chapters").click "Show or hide the comments").click "Larger").click "Show or hide the files"
  let settings (session : Session) : Bool × Bool × Zoom × List DocId :=
    let { showsSide, source, viewer, files, .. } := session.workspace
    (showsSide, source.comments.isOpen, viewer.zoom, files.openFolders)
  expect "the page is as it was" (settings set.goBack.goIn) (settings set)
  check "which is not how it starts" (settings set != settings start)

  let top (session : Session) : Float := session.workspace.viewer.shown.top
  let away := ((widen start).scrollPdf 1300).goBack
  let back := widen away.goIn
  expect "the PDF is where it was" (top back, (back.browser.scrolls.back?).map (·.2)) (1300, some 1300)
  expect "and nobody sees another page before" (widen (away.click "Thesis")).showsPdfAt [1300]

  let address (name : String) : String := s!"/api/projects/p1/pdfs/{name}.pdf"
  let lone := [("draft", some (paperWith (pages.take 2)), none), ("whole", some (paperWith pages), none)]
  let slow := { away with backend := { away.backend with isSlow := true, lone } }
  let draft := ((widen slow.goIn).announce (.pages (address "draft") true)).settle
  expect "a draft that lacks the page shows its last one" (top draft) 548
  let finish (session : Session) : Float := top (session.announce (.pages (address "whole") false)).settle
  expect "until the whole PDF is there" (finish draft) 1300
  expect "unless the person has gone somewhere else" (finish (draft.scrollPdf 100)) 100
  expect "no mistakes on the way back" (back.browser.mistakes ++ draft.browser.mistakes) #[]

def returningTests : Check Unit := do
  placeTests
  windowTests
  pageTests

end WebTests
