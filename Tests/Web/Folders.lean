import Tests.Web.Outbox

/-! Folders that somebody drops on the page: what the browser is asked for, what goes to the server, and what the page says about it. -/

open Web Collab

namespace WebTests

private def file (name : String) (id : Nat) (size : Nat := 3) : File := { id, name, size, mediaType := "" }

private def folder (name : String) (id : Nat) : File := { file name id 0 with isFolder := true }

/-- Drops something on the row of a file or a folder. -/
private def drop (files : Array File) (session : Session := openThesis) (doc : DocId := "d1") : Session :=
  match session.host.page.bind (·.named (Files.leafName doc)) with
  | some node => session.dispatch .drop node (.transfer (some default) "" files)
  | none => { session with browser := session.browser.mistake s!"{doc} is not in the list" }

private def uploads (session : Session) : List String :=
  (session.backend.requests.filter (·.splitOn "/files" |>.length |> (1 < ·))).reverse.map fun request =>
    request.replace "/api/projects/p1/files" ""

/-- What the browser has not been asked to let go of, of the files and folders with these numbers. -/
private def kept (session : Session) (ids : List Nat) : List Nat :=
  ids.filter fun id => !session.browser.other.contains (.forgetFile id)

private def goingUpTests : Check Unit := do
  let dropped := drop #[folder "deep" 1, file "notes.tex" 2]
  check "the browser is asked what is in a folder" (dropped.browser.other.contains (.readFolder 1))
  check "nothing goes up before that is known" (dropped.outgoing.isEmpty && dropped.says "Reading the folder…" && dropped.host.app.isNeeded)
  let read := dropped.happen <| .folderRead 1
    #[file "main.tex" 3, folder "figures" 4, folder ".git" 5, file ".DS_Store" 6, folder "empty" 7] #[]
  let read := (read.happen (.folderRead 4 #[file "a b.png" 8] #[])).happen (.folderRead 7 #[file ".DS_Store" 9] #[])
  let done := read.settle
  expect "then all of it does, by its path, without what nobody misses" (uploads done)
    ["POST ?name=notes.tex", "POST ?name=deep%2fmain.tex", "POST ?name=deep%2ffigures%2fa%20b.png", "POST ?name=deep%2fempty%2f"]
  expect "nothing of it stays behind" (kept done (List.range' 1 9), done.workspace.isTakingIn, done.browser.mistakes) ([], false, #[])

  let inside := ((drop #[folder "deep" 1] (doc := "d2")).happen (.folderRead 1 #[file "a.tex" 2] #[])).settle
  expect "it goes into the folder that it is dropped on" (uploads inside) ["POST ?name=deep%2fa.tex&parent=d2"]
  let over := (drop #[folder "chapters" 1]).happen (.folderRead 1 #[file "intro.tex" 2, file "end.tex" 3] #[])
  check "a file that is there already leads to a question" (over.says "Replace “chapters/intro.tex”?")
  expect "and is replaced then" (uploads (over.click "Replace").settle) ["POST ?name=chapters%2fend.tex", "PUT /d3"]

  let early := (Session.start { thesis with user := some "ada" } "#p1").serve.hear
  let chosen := early.withNode "Upload files" fun node => early.dispatch .change node (.edit { files := #[file "a.tex" 1] })
  expect "it does not wait for the list of files" (early.says "Connecting…", uploads chosen.settle) (true, ["POST ?name=a.tex"])

  let many := (drop #[folder "deep" 0]).happen (.folderRead 0 ((List.range' 1 10).toArray.map fun id => file s!"{id}.tex" id) #[])
  expect "only a few go up at once" (many.outgoing.length, many.serve.hear.outgoing.length) (4, 4)
  expect "until all are there" (uploads many.settle).length 10
  let lost := { many with isCut := true }.settle
  expect "a reason that many have is said once" lost.notice
    "deep/1.tex, deep/2.tex and 8 others: The server cannot be reached."

private def stayingTests : Check Unit := do
  let large (names : List String) : Session := (drop #[folder "deep" 0]).happen <| .folderRead 0
    ((names.toArray.mapIdx fun id name => file name (id + 1) 67108865).push (file "a.tex" 9)) #[]
  for (names, words) in [(["b.mov"], "“deep/b.mov” is"), (["b.mov", "c.mov"], "“deep/b.mov” and “deep/c.mov” are"),
      (["b.mov", "c.mov", "d.mov"], "“deep/b.mov”, “deep/c.mov” and “deep/d.mov” are")] do
    expect s!"{names} are too large" (large names).notice s!"{words} left out, because a file can have up to 64 MB."
  expect "and the rest goes up" (uploads (large ["b.mov"]).settle) ["POST ?name=deep%2fa.tex"]
  let closed := (drop #[folder "deep" 0]).happen (.folderRead 0 #[file "a.tex" 1] #["b.tex"])
  expect "so is what the browser cannot read" closed.notice "“deep/b.tex” is left out, because the browser cannot read that."
  let most := (List.range' 1 Haul.most).toArray.map fun id => file s!"{id}.tex" id
  let much := (drop #[folder "deep" 0]).happen (.folderRead 0 most #[])
  expect "too many files do not go up" (much.notice, much.outgoing.length, kept much (List.range (Haul.most + 1)))
    ("Nothing was uploaded, because these are more than 5000 files and folders.", 0, [])
  let offline := drop #[folder "deep" 1] openThesis.lose
  check "nor does anything offline" (offline.says "You are offline." && kept offline [1] == [])
  let left := ((drop #[folder "deep" 1]).click "Typeproof, all projects").happen (.folderRead 1 #[file "a.tex" 2] #[])
  expect "nor what is read when its project is closed" (uploads left.settle, kept left [2], left.browser.mistakes) ([], [], #[])
  let viewer := openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  expect "a reader cannot drop anything" (uploads (drop #[file "a.tex" 1] viewer).settle) []

private def sourceTests : Check Unit := do
  let session := openThesis
  let dropped := match session.elements fun _ element => element.settings.contains ("class", "paper") with
    | [node] => session.dispatch .drop node (.transfer (some { x := 5, y := 5, offsetX := 80, offsetY := 27 }) "" #[folder "deep" 1])
    | _ => { session with browser := session.browser.mistake "there is no text" }
  let read := (dropped.happen (.folderRead 1 #[file "a.png" 2] #[])).settle
  expect "the pictures of a folder do not all become figures" (uploads read, read.stored "d1") (["POST ?name=deep%2fa.png"], mainText)

def folderTests : Check Unit := do
  goingUpTests
  stayingTests
  sourceTests

end WebTests
