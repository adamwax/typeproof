import Tests.Web.Client

/-! The page about someone's own account: another password, signing out, and passwords for Git. -/

open Web Collab

namespace WebTests

def accountTests : Check Unit := do
  let hour : Time := 60 * 60 * 1000
  -- The clocks here are an hour ahead of UTC.
  let noon : Time := (20000 * 24 + 11) * hour
  let server : Backend := { thesis with user := some "ada", now := noon }
  let isAsked (session : Session) : Bool := session.says "Create an account"
  let isOpen (session : Session) : Bool := session.says "You are signed in as ada."
  let signIn (session : Session) : Session :=
    (((session.fill "name" "ada").fill "password" session.backend.password).click "Sign in").settle
  let field (session : Session) (name : String) : Option String := (session.called name).map session.value
  let page := ((Session.start server).settle.click "Account").settle
  check "the bar leads to the page about the account" (isOpen page && page.browser.other.contains (.setLocation "#account" true))
  check "from where one can sign out" (isAsked (page.click "Sign out").settle)

  -- How people come and go.
  let address (fragment : String) : Event := .moved { origin := "http://localhost", path := "/", fragment }
  check "its address leads there, too" (isOpen (Session.start server "#account").settle)
  let stranger := (Session.start { server with user := none } "#account").settle
  check "whoever has to sign in first comes there after that" (isAsked stranger && isOpen (signIn stranger))
  let left := ((openThesis.write "ab").click "Account").settle
  expect "whoever comes from a project leaves no edit behind" (isOpen left, left.stored "d1") (true, "ab" ++ mainText)
  expect "and can go back to it" (left.happen (address "#p1")).settle.workspace.project.name "Thesis"
  check "from the list of projects one can go back to the account" (isOpen
    ((page.click "Typeproof, all projects").settle.happen (address "#account")).settle)

  -- Another password.
  let change (session : Session) (current next : String) : Session :=
    ((session.fill "current password" current).fill "new password" next).click "Change password"
  let half := page.click "Change password"
  check "it takes both passwords" (half.says "Enter the password that you have now, and a new one." && half.outgoing.isEmpty)
  let short := change page "engine" "short"
  expect "a new one that is too short leads back to it, and the server is not asked"
    ((short.elements fun _ element => element.settings.contains ("role", "alert")).map (short.words ·), short.browser.focused, short.outgoing.length)
    ([Credentials.passwordRule], short.called "new password", 0)
  let wrong := (change page "difference" "analytical").settle
  expect "a wrong one is refused, and what is in the fields stays"
    (wrong.says "That is not the password that you have now.", field wrong "current password", field wrong "new password")
    (true, some "difference", some "analytical")
  let changing := change wrong "engine" "analytical"
  expect "the server is asked once" (changing.click "Change password").outgoing.length 1
  let changed := changing.settle
  expect "with the right one there is a new password, and the fields are empty"
    (changed.backend.password, changed.says "you are signed out everywhere else", field changed "current password", field changed "new password")
    ("analytical", true, some "", some "")
  let kindOf (session : Session) : Option String := do
    (← session.browser.nodes[← session.called "new password"]?).settings.lookup "type"
  let shown := page.click "Show"
  expect "the new one can be read while it is typed" ([page, shown, shown.click "Hide"].map kindOf)
    [some "password", some "text", some "password"]

  -- Signing out elsewhere.
  check "someone can sign out everywhere else" (((page.click "Sign out everywhere else").settle).says "You are signed out everywhere else.")
  let ended := { page with backend := { page.backend with user := none } }
  let ended := (ended.happen (.dom .focus NodeId.window NodeId.window .none)).settle
  check "whoever was signed out from elsewhere has to sign in again" (isAsked ended && isOpen (signIn ended))
  let cut := ({ page with isCut := true }.click "Sign out everywhere else").settle
  check "without a connection the page says so" (isOpen cut && cut.says "The server cannot be reached.")

  -- Passwords for Git.
  let name := "What the password is for"
  let make (session : Session) (words : String) : Session := (session.fill name words).click "Make a password for Git"
  let list (session : Session) : List String :=
    (session.elements fun _ element => element.settings.contains ("class", "member")).map (session.words ·)
  let made := (make page " laptop ").settle
  let password := made.backend.gitPasswords.head?.map fun { id, .. } => s!"typeproof_{id}"
  expect "a new password for Git can be read once" (field made "Password for Git", field made name) (password, some "")
  expect "it is ready to be copied with a key" (made.browser.focused, some made.browser.selection)
    (made.called "Password for Git", password.map fun password => (0, password.length))
  check "and in view" ((made.called "Password for Git").any fun field => made.browser.other.contains (.reveal field))
  let copied := made.click "Copy"
  expect "or with the button" (copied.browser.clipboard, copied.says "The password is copied.") (password, true)
  expect "the list has it" (list made) ["laptopMade today, never usedTake back"]
  let used := made.backend.gitPasswords.map ({ · with used := some (noon + 24 * hour) })
  let later := { made with backend := { made.backend with now := noon + 48 * hour, gitPasswords := used } }
  let later := (later.happen (.dom .focus NodeId.window NodeId.window .none)).settle
  expect "whoever comes back to the window sees when it was used" (list later)
    ["laptopMade on Friday 4 October, last used yesterdayTake back"]
  let two := (make later "office").settle
  expect "a second one comes before it" ((list two).map (·.startsWith "office")) [true, false]
  check "one that was just made does not stay when the page is left"
    (field ((two.click "Typeproof, all projects").settle.click "Account").settle "Password for Git").isNone
  let one := (two.click "Take back office").settle
  expect "it can be taken back" (one.backend.gitPasswords.map (·.name), (list one).length, field one "Password for Git")
    (["laptop"], 1, none)
  let gone := (({ one with backend := { one.backend with gitPasswords := [] } }).click "Take back laptop").settle
  expect "one that is gone already leaves the list" (gone.says "You have no such password for Git any more.", list gone) (true, [])
  let refused := (make page "").settle
  expect "one without a name is not asked for" refused.backend.requests page.backend.requests
  let long := String.ofList (List.replicate 101 'a')
  let refused := (make page long).settle
  expect "a refused name can be changed" (refused.says "A password for Git has a name of 1 to 100 characters.", field refused name)
    (true, some long)
  expect "no mistakes on the page about the account" (#[page, left, changed, shown, ended, cut, copied, later, gone, refused].flatMap
    (·.browser.mistakes)) #[]

end WebTests
