import Tests.Web.Client

/-! Who else is in the project, where they are, and what they hear of this person. -/

open Web Collab

namespace WebTests

def othersTests : Check Unit := do
  let at_ (doc : DocId) (caret : Nat) : Option Presence := some { doc := some doc, caret := some caret }
  let begun := openThesis
  expect "nobody else is here at first" begun.faces []
  let session := (begun.send "grace" (some {})).settle
  expect "whoever opens the project is at the top" session.faces ["grace is here"]
  let session := (session.send "grace" (at_ "d3" 21)).settle
  expect "the letter says which file they are in, although nobody here has that open" (session.faces, session.carets)
    (["grace is in intro.tex"], [])

  let moved := session.remote "heidi" "d3" [.insert "% new\n"]
  let opened := ((moved.click "chapters").click "intro.tex").settle
  expect "whoever opens that file sees their caret at the right word, although they have not moved" opened.carets [("grace", 27)]
  expect "nobody hears of somebody else's caret as their own" (opened.faces, opened.workspace.others.size) (["grace is in intro.tex"], 1)
  let led := (moved.click "Go to where grace is").settle
  expect "a click on the letter goes there" led.text "% new\n\\section{Intro}\nSome |\\foo here.\n"
  let led := ((led.click "main.tex").settle.click "Go to where grace is").settle
  expect "also once the file is open" (led.text, led.browser.focused.isSome) ("% new\n\\section{Intro}\nSome |\\foo here.\n", true)

  let gone := (opened.send "grace" (at_ "d1" 3)).settle
  expect "the letter follows them to another file, and their caret does not stay" (gone.faces, gone.carets) (["grace is in main.tex"], [])
  let back := (gone.click "main.tex").settle
  expect "where it is now" back.carets [("grace", 3)]
  let pictured := (back.send "grace" (some { doc := some "d4" })).settle
  expect "a picture has no caret" (pictured.faces, pictured.carets) (["grace is in plot.png"], [])
  let several := (back.send "heidi" (some {})).settle
  expect "several people are there in the order in which they have come" several.faces ["grace is in main.tex", "heidi is here"]
  let left := (several.send "grace" none).settle
  expect "whoever leaves disappears" (left.faces, left.carets) (["heidi is here"], [])
  let crowd := (List.range 9).foldl (init := begun) fun session index => session.send s!"p{index}" (at_ "d1" index)
  let eight := (crowd.settle.send "p8" none).settle
  expect "eight people have a letter each" (eight.faces.length, eight.faces.getLast?) (8, some "p7 is in main.tex")
  expect "of more, the last ones share a place" (crowd.settle.faces.drop 6) ["p6 is in main.tex", "p7 is in main.tex\np8 is in main.tex"]
  check "which says how many they are" (crowd.settle.says "+2")
  let deleted := (back.announce (.people [("ada", some "d1"), ("grace", some "gone")])).settle
  expect "a file that is not there has no name" deleted.faces ["grace is here"]

  let written := back.write "%x"
  expect "what this person has just written moves the carets of others along" written.carets [("grace", 5)]
  let written := (written.remote "grace" "d1" [.retain 3, .insert "abc"]).settle
  expect "somebody else's caret goes to the end of what they write" written.carets [("grace", 8)]
  let lost := written.lose
  expect "without a connection, nobody knows who is here" (lost.faces, lost.carets) ([], [])
  let found := lost.reconnect
  expect "once it is back, everybody does" (found.faces, found.carets) (["grace is in main.tex"], [("grace", 8)])

  expect "the others hear at once which file this person has opened" begun.linger.presence { doc := some "d1", caret := some 0 }
  let written := (begun.linger.write "%{x").settle
  expect "and where they write, without another word" (written.presence, written.host.app.page.workspace?.any (·.isMoving))
    ({ doc := some "d1", caret := some 3 }, false)
  let between := (begun.linger.write "%{").settle
  expect "a caret that is not where they have written is told of" between.linger.presence { doc := some "d1", caret := some 2 }
  let unsaved := begun.linger.write "%"
  let unsaved := { unsaved with outgoing := [] }.press "ArrowRight" |>.linger
  expect "the server does not hear of a position that it does not know" unsaved.presence { doc := some "d1", caret := some 0 }
  /- They go to a letter and delete it at once, and the server takes in first what somebody else does there. -/
  let deleting := ((List.range 8).foldl (init := begun.linger) fun session _ => session.press "ArrowRight").press "Backspace"
  let deleting := deleting.happen (.timer Alarm.sendPlace.timer)
  let meet (op : Op) : Session := (deleting.remote "grace" "d1" op).settle
  let isTelling (session : Session) : Bool := session.workspace.isMoving
  check "a page does not say where the caret is while the server lacks an edit" (!isTelling deleting)
  for (how, op, heard) in ([("has deleted the same", [.retain 7, .delete 1], 0), ("has written there", [.retain 7, .insert "x"], 8)] :
      List (String × Op × Nat)) do
    let met := meet op
    expect s!"the server does not know where somebody has deleted something if somebody else {how}, so the page tells it"
      (met.presence.caret, isTelling met, met.linger.presence) (some heard, true, { doc := some "d1", caret := some 7 })
    expect s!"no mistakes if somebody else {how}" met.linger.browser.mistakes #[]
  let pictured := ((begun.linger.click "plot.png").settle).linger
  expect "they hear of a picture, too" pictured.presence { doc := some "d4" }
  let returned := ((pictured.click "main.tex").settle).linger
  expect "and of the way back" returned.presence { doc := some "d1", caret := some 0 }
  let again := begun.linger.lose.reconnect.linger
  expect "and on every new connection" again.presence { doc := some "d1", caret := some 0 }
  let slow := (begun.linger.write "%").lose.happen (.timer Alarm.reconnect.timer)
  let slow := (List.range 20).foldl (init := slow) fun session _ =>
    if session.workspace.connection == .online then session else session.serve.hear
  -- The server takes in what was written before it hears where that was.
  let slow := slow.serveAll.linger
  expect "also if they have written something meanwhile, and the server takes its time" (slow.linger.presence, slow.stored "d1")
    ({ doc := some "d1", caret := some 1 }, "%" ++ mainText)
  for session in [opened, led, gone, back, several, left, eight, written, found, between, returned, again, slow] do
    expect "no mistakes with others" session.browser.mistakes #[]

end WebTests
