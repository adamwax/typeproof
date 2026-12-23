import Tests.Web.Touch

/-! Letting people into a project, and seeing who is in it. -/

open Web Collab

namespace WebTests

def peopleTests : Check Unit := do
  let members : List Member := [{ user := "ada", role := .owner }, { user := "grace", role := .commenter }]
  let list := (openThesis { thesis with members }).click "Share" |>.settle
  let names (session : Session) : List String :=
    (session.withClass "members").toList.flatMap fun node =>
      (session.elements (fun _ element => element.settings.contains ("class", "cut grow")) node).map (session.words ·)
  let asked (session : Session) : Nat := session.backend.requests.countP (· == "GET /api/projects/p1/members")

  let address := list.fill "Name of the person" "alan@example.org"
  check "whoever types an e-mail address reads what to do instead" (address.says "Typeproof sends no e-mail. Copy a link for them instead.")
  let led := address.click "Add"
  expect "and is led there" (led.browser.focused, led.outgoing.length) (led.called "Copy a link", 0)
  let link (session : Session) (deed : String) : Option String := (session.called s!"Link to {deed}").map session.value
  let copied := (address.click "Copy a link").settle
  expect "one click makes that link and copies it" (copied.browser.clipboard, copied.says "The link is copied.", copied.backend.links.map (·.role))
    (link copied "edit", true, [.editor])
  let kept := copied.happen .notCopied
  expect "if the browser does not copy it then, the page does not say so" (kept.says "Try once more.", kept.says "The link is copied.") (true, false)
  let again := (copied.click "Copy a link").settle
  expect "a link that is on is not made again" (again.browser.clipboard, again.backend.links) (link copied "edit", copied.backend.links)
  let commenting := ((address.choose "What they may do" "commenter").click "Copy a link").settle
  expect "it lets people do what was chosen beside the address" (commenting.browser.clipboard, commenting.backend.links.map (·.role))
    (link commenting "comment", [.commenter])
  let unknown := ((list.fill "Name of the person" "nobody").click "Add").settle
  check "so does whoever types a name that nobody has" (unknown.says "Nobody has that name. Copy a link for them instead.")
  expect "until they change it" ((unknown.fill "Name of the person" "nobod").called "Copy a link") none
  let failed := ({ address with isCut := true }.click "Copy a link").settle
  let later := ({ failed with isCut := false }.click "Make a link to edit").settle
  expect "without a connection nothing is copied, and not later either" (failed.browser.clipboard, later.browser.clipboard, later.backend.links.length)
    (none, none, 1)
  let added := ((list.fill "Name of the person" " Alan ").click "Add").settle
  expect "capital letters in a name do no harm" added.backend.members.getLast? (some { user := "alan", role := .editor })

  let removed := (list.click "Remove grace").settle
  expect "whoever is removed keeps the row, so that the next click hits nobody else" (names removed, removed.backend.members.map (·.user))
    (["ada (you)", "grace"], ["ada"])
  let back := (removed.click "Undo removing grace").settle
  expect "one click brings them back, with what they could do" (names back, back.backend.members) (names list, members)
  check "and nothing is left of that" (removed.says "Removed" && !back.says "Removed")

  let come (session : Session) : Session :=
    let backend := { session.backend with members := members ++ [{ user := "hopper", role := .viewer }] }
    ({ session with backend }.announce .membersChanged).settle
  expect "whoever comes in shows in the list while it is open" (names (come list)) ["ada (you)", "grace", "hopper"]
  expect "a list that is closed asks for nobody" (asked (come (list.click "Done"))) (asked list)
  expect "after a lost connection the list is current" (asked list.lose.reconnect) (asked list + 1)

  let editor := (openThesis { thesis with projects := [{ id := "p1", name := "Thesis", role := .editor }] }).click "Share" |>.settle
  check "whoever cannot let others in reads who can" (editor.says "Only an owner can let others in." && (editor.called "Name of the person").isNone)
  expect "no mistakes with people" (#[again, commenting, unknown, later, added, back, come list, editor].flatMap (·.browser.mistakes)) #[]

end WebTests
