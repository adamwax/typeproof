import Tests.Web.Outbox

/-! Files that are uploaded in the place of others: what the page asks, what it says meanwhile, and what it shows then. -/

open Web Collab

namespace WebTests

private def file (name : String) (id : Nat := 7) : File := { id, name, size := 3, mediaType := "" }

/-- Chooses files for an upload. -/
private def choose (session : Session) (files : Array File) : Session :=
  session.withNode "Upload files" fun node => session.dispatch .change node (.edit { files })

private def uploads (session : Session) : List String :=
  (session.backend.requests.filter fun request => request.startsWith "PUT" || request.startsWith "POST").reverse

/-- What the page has asked the server for in the project, such as to change its files. -/
private def sent (session : Session) : List ClientMessage :=
  session.outgoing.filterMap fun
    | .send _ data => decode data
    | _ => none

private def withoutPlot : Backend := { thesis with tree := (thesis.tree.change (.delete "d4")).getD ∅ }

private def isUploading (session : Session) (words : String) : Bool := session.says words && !session.says "Saved"

private def askingTests : Check Unit := do
  let asked := (choose openThesis #[file "main.tex"]).settle
  check "a name that is taken leads to a question" (asked.says "Replace “main.tex”?")
  expect "and to nothing else" (uploads asked) []
  for (way, kept) in [("Escape", asked.press "Escape"), ("a button", asked.click "Keep what is here")] do
    let kept := kept.settle
    check s!"{way} keeps what is there" (!kept.says "Replace “main.tex”?" && kept.says "Saved" && kept.backend.tree.nodes.contains "d1" &&
      kept.browser.other.contains (.forgetFile 7))
    expect "still nothing goes up" (uploads kept, kept.browser.mistakes) ([], #[])
  let lost := (asked.lose.click "Replace").settle
  check "nothing is replaced offline" (lost.says "You are offline." && lost.says "Replace “main.tex”?")

  let running := asked.click "Replace"
  expect "nothing is deleted before the upload" (sent running) []
  check "the page says that it runs" (isUploading running "Uploading main.tex…")
  expect "and still has the old text" running.text ("|" ++ mainText)
  check "the browser asks before the page goes away" running.host.app.isNeeded
  let done := running.settle
  expect "there is one request, about the old file" (uploads done) ["PUT /api/projects/p1/files/d1"]
  check "then the page says that all is saved" (done.says "Saved" && !done.host.app.isNeeded)
  check "and the file is let go of" (done.browser.other.contains (.forgetFile 7))

  let both := choose openThesis #[file "main.tex" 7, file "plot.png" 8, file "new.tex" 9]
  check "new files need no question" (both.says "Replace 2 files?" && isUploading both "Uploading new.tex…")
  let both := both.click "Replace"
  check "the page counts them" (isUploading both "Uploading 3 files…")
  expect "each is replaced on its own" (uploads both.settle)
    ["POST /api/projects/p1/files?name=new.tex", "PUT /api/projects/p1/files/d1", "PUT /api/projects/p1/files/d4"]

  let notice := "“main.tex” was not in UTF-8. It was read as Windows-1252, so please check the accents."
  let told := (choose openThesis #[file "main.tex", file "plot.png" 8]).click "Replace"
  let told := { told with backend := { withoutPlot with uploadNotice := some notice } }.settle
  expect "all that the server says about them is on the page" told.notice s!"{notice} plot.png: Someone has deleted this file meanwhile."
  expect "no mistakes when files are replaced"
    (lost.browser.mistakes ++ done.browser.mistakes ++ both.settle.browser.mistakes ++ told.browser.mistakes) #[]

private def failingTests : Check Unit := do
  let running := (choose openThesis #[file "main.tex"]).click "Replace"
  let lost := running.lose.settle
  check "an upload that breaks off is told" (lost.says "main.tex: The server cannot be reached.")
  let back := lost.reconnect
  expect "the old text is still there" (back.text, back.stored "d1", back.workspace.arriving.length) ("|" ++ mainText, mainText, 0)
  let asked := choose openThesis #[file "plot.png"]
  let refused := { asked.click "Replace" with backend := withoutPlot }.settle
  check "so is one that the server refuses" (refused.says "plot.png: Someone has deleted this file meanwhile.")
  let hasty := ({ asked with backend := withoutPlot }.announce (.treeChanged "grace" (.delete "d4"))).settle.click "Replace"
  expect "what someone else has deleted already is a new file" (uploads hasty.settle) ["POST /api/projects/p1/files?name=plot.png"]

  -- A page of an old build loads itself again as soon as that loses nothing.
  let old := running.happen (.socketMessage (running.socket.getD 0) (encode ServerMessage.outdated))
  let waiting := old.ring .reload
  check "the page does not load itself again before it is done" !waiting.isLeaving
  expect "no mistakes when an upload fails"
    (back.browser.mistakes ++ refused.browser.mistakes ++ hasty.browser.mistakes ++ waiting.browser.mistakes) #[]

private def seeingTests : Check Unit := do
  let pictureOf (session : Session) : List String :=
    (session.elements fun _ element => element.settings.any (·.1 == "src")).filterMap fun node =>
      (session.browser.nodes[node]?).bind (·.settings.lookup "src")
  let looking := (openThesis.click "plot.png").settle
  expect "a picture is on screen" (pictureOf looking) ["/api/projects/p1/files/d4"]
  let replaced := ((choose looking #[file "plot.png"]).click "Replace").settle
  expect "and then the new one in its place" (pictureOf replaced) ["/api/projects/p1/files/d4-new"]

  let replace (session : Session) (doc : DocId) : Session :=
    match session.backend.tree.change (.replace doc "other") with
    | some tree =>
      let backend := { session.backend with tree, root := session.backend.root.map fun root => if root == doc then "other" else root }
      ({ session with backend }).announce (.treeChanged "grace" (.replace doc "other"))
    | none => session
  let elsewhere := (replace openThesis "d4").settle
  expect "whoever is in another file stays there" elsewhere.text ("|" ++ mainText)
  let shown := (replace openThesis "d1").settle
  check "whoever had a text open sees what is there now" (shown.says "This file cannot be edited here" &&
    shown.workspace.picture == some "other") fun _ => shown.words
  let written := { replace (openThesis.write "ab") "d1" with outgoing := [] }.settle
  check "and gets back what the server does not have" (written.says "Your last edits to “main.tex” could not be saved" &&
    written.says "That file has been replaced.") fun _ => written.words

  let chosen := (openThesis.announce (.root "d3")).settle
  let other := (replace chosen "d3").settle
  expect "what takes the place of the main file is the main file" (chosen.workspace.files.root, other.workspace.files.root)
    (some "d3", some "other")
  expect "no mistakes when others replace a file"
    (replaced.browser.mistakes ++ elsewhere.browser.mistakes ++ shown.browser.mistakes ++ written.browser.mistakes ++ other.browser.mistakes) #[]

def replacingTests : Check Unit := do
  askingTests
  failingTests
  seeingTests

end WebTests
