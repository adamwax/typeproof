import Tests.Web.Client

/-! Making an account and signing in: what the page says about names and passwords, and when. -/

open Web Collab

namespace WebTests

def signUpTests : Check Unit := do
  let password := "difference engine"
  let server := { thesis with password }
  let start := (Session.start server).settle
  let form := start.click "Create an account"
  let submit (form : Session) (name password button : String) : Session :=
    ((form.fill "name" name).fill "password" password).click button
  /- What is wrong, with the name of the note that says so. -/
  let complaints (session : Session) : List (String × String) :=
    (session.elements fun _ element => element.settings.contains ("role", "alert")).map fun node =>
      ((((session.browser.nodes[node]?).bind (·.settings.lookup "id"))).getD "", session.words node)

  let rules := [Credentials.nameRule, Credentials.passwordRule]
  expect "whoever makes an account reads the rules before anything is wrong" (rules.map form.says, complaints form) ([true, true], [])
  expect "whoever signs in does not need them" (rules.map start.says) [false, false]
  for (name, isWrong) in [("anna.m-2_b", false), ("Anna", false), (" anna ", false), ("a", false), ("anna m", true), ("müller", true),
      ("anna@example.org", true)] do
    expect s!"whether “{name}” is wrong as soon as it is typed" (complaints (form.fill "name" name))
      (if isWrong then [("name-note", Credentials.nameRule)] else [])
  let both := (form.fill "name" "müller").fill "password" password
  expect "a wrong name stays wrong while the password is typed" (complaints both) [("name-note", Credentials.nameRule)]
  check "until it is right" (complaints (both.fill "name" "mueller")).isEmpty

  for (name, word, field, reason) in [("müller", password, "name", Credentials.nameRule),
      ("a", password, "name", "A name has 2 to 32 characters."), ("", "", "name", "A name has 2 to 32 characters."),
      ("anna", "engine", "password", Credentials.passwordRule)] do
    let session := submit form name word "Create account"
    expect s!"“{name}” with “{word}” leads to the {field}, without asking the server"
      (complaints session, session.browser.focused, session.outgoing.length) ([(s!"{field}-note", reason)], session.called field, 0)
  let taken := (submit form "grace" password "Create account").settle
  expect "a name that is taken is wrong as well" (complaints taken, taken.browser.focused) ([("name-note", "That name is taken.")], taken.called "name")
  let made := (submit form "Sofiene" password "Create account").settle
  expect "capital letters become small" made.backend.user (some "sofiene")
  expect "also when signing in" (submit start "Ada " password "Sign in").settle.backend.user (some "ada")
  let wrong := (submit start "ada" "analytical" "Sign in").settle
  expect "a wrong password leads back to it" (complaints wrong, wrong.browser.focused)
    ([("password-note", "That name and password do not belong together.")], wrong.called "password")
  expect "nothing is asked for without a name" (complaints (submit start "" password "Sign in")) [("name-note", "Enter your name.")]

  check "people read who can set a new password" (start.says "whoever runs this server can set a new one with typeproof reset-password NAME.")
  expect "no mistakes while making an account" (#[both, taken, made, wrong].flatMap (·.browser.mistakes)) #[]

end WebTests
