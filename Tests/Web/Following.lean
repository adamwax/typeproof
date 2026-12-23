import Tests.Web.Selecting

/-! A PDF that follows the text without anyone asking for it, and what people set for themselves. -/

open Web Collab

namespace WebTests

def followingTests : Check Unit := do
  let hear (session : Session) (messages : List ServerMessage) : Session := (messages.foldl Session.announce session).settle
  let address (name : String) (kind : String := "pdf") : String := s!"/api/projects/p1/pdfs/{name}.{kind}"
  let fetched (session : Session) : List String := (session.backend.requests.filter (·.endsWith ".pdf")).reverse
  let shown (session : Session) : String := session.workspace.viewer.address
  let paper : Backend := { thesis with pdf := some (paperWith [["Words on paper"]]) }

  let session := openThesis paper
  expect "the server hears which file the PDF is of" (session.backend.followed, session.backend.roots) (some "d1", ["d1"])
  expect "and the PDF is shown" (shown session, fetched session) (address "0", [s!"GET {address "0"}"])
  let again := session.lose.reconnect
  expect "it hears so again on another connection" again.backend.roots ["d1", "d1"]
  let chosen := (session.announce (.root "d3")).settle
  expect "and when the main file is another one" (chosen.backend.followed, chosen.backend.roots) (some "d3", ["d3", "d1"])

  let session := hear session [.compiling, .pages (address "1") false]
  expect "pages are shown before all is said about them" (shown session) (address "1")
  expect "and it is asked where everything on them comes from" session.backend.requests.head? (some s!"GET {address "1" "sources"}")
  let session := hear session [.compiled true "" (some (address "1"))]
  expect "and not fetched a second time" (fetched session).length 2
  let session := hear session [.pages (address "draft") true]
  expect "a draft does not take the place of a PDF" (shown session) (address "1")
  let bare := hear (openThesis { paper with isSlow := true }) [.pages (address "draft") true]
  expect "unless there is none" (shown bare, bare.workspace.isBusy) (address "draft", true)
  let slow := ["2", "3", "4"].foldl (init := session) fun session name => (session.announce (.pages (address name) false)).hear
  expect "over a slow connection only the newest follows the one that is on its way" ((fetched slow.settle).drop 2)
    [s!"GET {address "2"}", s!"GET {address "4"}"]
  expect "and is shown in the end" (shown slow.settle) (address "4")
  let gone := hear { session with backend := { session.backend with pdf := none } } [.pages (address "5") false]
  expect "a PDF that is gone leaves the last one alone" (shown gone, gone.says "That PDF is gone.") (address "1", true)

  let intro := ((session.click "chapters").click "intro.tex").settle
  let intro := hear intro [.compiling]
  let intro := ((intro.remote "grace" "d3" [.insert "% new\n"]).settle.write "x").settle
  let found := hear intro [.compiled false failingLog none]
  check "what is found is counted, but does not come up by itself" (found.says "1 error" && !found.says "Undefined control sequence.")
  let led := ((found.click "1 error").click "Undefined control sequence.").settle
  expect "it leads to the line as it was when the compile started" led.text "x% new\n\\section{Intro}\nSome \\foo| here.\n"

  let noRoom := ServerMessage.compiled false s!"! {Collab.noRoom}" none
  let kept := hear session [noRoom]
  expect "without room on the server's disk, the last PDF stays" (shown kept, kept.says "1 error") (address "1", true)
  let none_ := hear (openThesis { paper with isSlow := true }) [noRoom]
  let words := "The server’s disk is full, so there is no PDF yet"
  check "and if there is none, the page says why" (none_.says words && !kept.says words) fun _ => none_.words
  check "until there is one" (!(hear none_ [.compiled true "" (some (address "1"))]).says words)

  let long := hear session [.compiling, .progress { pass := 2, pages := 19, whole := some 49, making := none }]
  check "a long compile says how far it is" (long.says "Compiling page 19 of 49, pass 2…") fun _ => long.words
  check "but nobody has to stop what they have not asked for" ((long.called "Stop").isNone && !long.workspace.isBusy)
  let over := hear long [.installing none]
  check "it ends without a word" (!over.says "Compiling page" && over.says "No problems")
  let asked := (long.click "Compile").settle
  expect "people can still ask" asked.backend.roots ["d1", "d1"]

  let switch := "The PDF follows the text"
  let off := session.click switch
  check "the browser keeps what was set" (off.browser.kept == some "theme=system follows=false spelling=true comments=false")
  let off := off.settle
  expect "the server compiles nothing by itself any more" (off.backend.followed, off.backend.roots) (none, ["d1"])
  let elsewhere := ((off.click "Typeproof, all projects").settle.click "Thesis").settle
  expect "that holds for every project" (elsewhere.backend.followed, elsewhere.workspace.follows) (none, false)
  let on := (off.click "The PDF waits for Compile").settle
  expect "it can be turned on again" (on.backend.followed, on.backend.roots) (some "d1", ["d1", "d1"])
  let listed := off.press "k" command
  check "the list of commands has it, too" (listed.says "Compile while I write" && (session.press "k" command).says "Compile only when I ask")

  let start (settings : String) : Session :=
    (Session.start { paper with user := some "ada" } "#p1" (settings := some settings)).settle
  let later := start "theme=dark follows=false size=9"
  expect "the next page knows what was set" (later.host.app.settings, later.backend.followed)
    ({ theme := .dark, follows := false }, none)
  expect "a project is still compiled when it opens" (later.backend.roots, shown later) (["d1"], address "0")
  expect "and once is enough" later.lose.reconnect.backend.roots ["d1"]
  expect "words that nobody knows change nothing" (start "theme=pink follows").host.app.settings {}
  expect "no mistakes while following" (found.browser.mistakes ++ slow.settle.browser.mistakes ++ on.browser.mistakes ++
    later.browser.mistakes) #[]

end WebTests
