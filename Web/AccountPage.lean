import Setup.Version
import Web.Controls
import Web.Dates

/-! What people do about their own account: another password, signing out elsewhere, and passwords for Git. -/

namespace Web

open Collab

structure AccountPage where
  /-- The password that the account has, and the one that it is to get. -/
  passwords : PasswordChange := default
  /-- Whether the new one can be read while it is typed. -/
  isShown : Bool := false
  /-- Whether the server is at work on that. -/
  isChanging : Bool := false
  complaint : Option Complaint := none
  /-- What the next password for Git is to be called. -/
  name : String := ""
  /-- Why there is no password for Git with that name. -/
  refusal : Option String := none
  /-- The passwords for Git, or `none` until the server has answered. -/
  all : Option (List GitPassword) := none
  /-- The last one that was made here, after the password itself. Nobody can ask the server for that again. -/
  made : Option (String × GitPassword) := none
  dates : Dates := {}
deriving Inhabited

namespace AccountPage

inductive Msg where
  | typeCurrent (text : String)
  | typeNext (text : String)
  | show (isShown : Bool)
  | change
  | signOutOthers
  | typeName (text : String)
  | make
  | copy
  | takeBack (id : String)
deriving Inhabited

/-- What effects call the field with the password that was just made. -/
def madeName : String := "made password"

/-- Says what is wrong with the passwords, and leads to the field that it is about. -/
private def complain (field reason : String) : Act AccountPage Unit := do
  modify ({ · with isChanging := false, complaint := some { field, reason } })
  cause (.focus field)

def update : Msg → Act AccountPage Unit
  | .typeCurrent current => modify fun page => { page with passwords := { page.passwords with current }, complaint := none }
  | .typeNext next => modify fun page => { page with passwords := { page.passwords with next }, complaint := none }
  | .show isShown => modify ({ · with isShown })
  | .change => do
    cause .preventDefault
    let { passwords, isChanging, .. } ← get
    unless isChanging do
      if passwords.current.isEmpty then complain "current password" "Enter the password that you have now, and a new one."
      else if let some problem := Credentials.passwordProblem? passwords.next then complain "new password" problem
      else
        modify ({ · with isChanging := true, complaint := none })
        cause (.ask (.changePassword passwords))
  | .signOutOthers => cause (.ask .signOutOthers)
  | .typeName name => modify ({ · with name, refusal := none })
  | .make => do
    cause .preventDefault
    let name := (← get).name.trimAscii.copy
    unless name.isEmpty do
      modify ({ · with name := "" })
      cause (.ask (.makeGitPassword name))
  | .copy => do
    if let some (password, _) := (← get).made then
      cause (.copy password)
      cause (.notify "The password is copied.")
  | .takeBack id => cause (.ask (.removeGitPassword id))

/-- Handles the answer to a request about the account. -/
def answered (request : Request) (response : Response) : Act AccountPage Unit := do
  let refused := cause (.notify response.reason)
  match request with
  | .changePassword _ =>
    if response.succeeded then
      modify ({ · with isChanging := false, passwords := default, isShown := false })
      cause (.notify "Your password is changed, and you are signed out everywhere else.")
    else complain "current password" response.reason
  | .signOutOthers => if response.succeeded then cause (.notify "You are signed out everywhere else.") else refused
  | .readGitPasswords => if response.succeeded then modify ({ · with all := response.content }) else refused
  | .makeGitPassword name =>
    match (response.content : Option (String × GitPassword)) with
    | some made => do
      modify fun page => { page with made := some made, all := page.all.map (made.2 :: ·) }
      cause (.focus madeName)
      cause (.select madeName 0 made.1.length)
      cause (.reveal madeName)
    | none => modify ({ · with name, refusal := some response.reason })
  | .removeGitPassword id =>
    if response.succeeded then
      modify fun page => { page with
        all := page.all.map (·.filter (·.id != id)), made := page.made.filter (·.2.id != id) }
    else
      refused
      cause (.ask .readGitPasswords)
  | _ => pure ()

private def inDates (action : Act Dates Unit) : Act AccountPage Unit :=
  within (·.dates) (fun page dates => { page with dates }) action

/-- Asks the clock when these passwords were made and used. -/
def askWhen : Act AccountPage Unit := do
  inDates (Dates.ask (((← get).all.getD []).flatMap fun { made, used, .. } => made :: used.toList))

/-- Takes in what the clock says. -/
def date (now : Moment) (moments : Array (Time × Moment)) (american : Bool) : Act AccountPage Unit :=
  inDates (Dates.answer moments (·.dayInWords now american))

/-- Asks for everything that may have changed since the page was last looked at. -/
def refresh : Act AccountPage Unit := do
  inDates Dates.askAgain
  cause (.ask .readGitPasswords)

variable {μ : Type}

open Html Attribute Controls

private def problem (reason : Option String) : Array (Html μ) :=
  reason.toArray.map (textIn "p" #[cls "complaint", role "alert"])

private def passwordForm (page : AccountPage) (user : UserId) (tell : Msg → μ) : Html μ :=
  let { passwords, isShown, isChanging, complaint, .. } := page
  node "form" #[.attribute "novalidate" "", onEvent .submit (tell .change)] #[
    -- Password managers look here for whose password it is.
    input #[.attribute "hidden" "", .attribute "autocomplete" "username", label "Name", value user],
    noted "current password" "" complaint
      (labelledField "current password" "Current password" "password" "current-password" passwords.current (tell ∘ .typeCurrent)),
    noted "new password" Credentials.passwordRule complaint (div #[cls "invite"] #[
      labelledField "new password" "New password" (if isShown then "text" else "password") "new-password" passwords.next
        (tell ∘ .typeNext),
      textButton "plain" (if isShown then "Hide" else "Show") (tell (.show !isShown))]),
    node "button" #[cls "action main", type "submit", disabled isChanging] #[.text "Change password"]]

private def entry (page : AccountPage) (tell : Msg → μ) (password : GitPassword) : Html μ :=
  let { name, made, used, .. } := password
  let day (deed : String) (time : Time) : String := s!"{deed} {page.dates.words.getD time "…"}"
  (node "li" #[cls "member"] #[
    div #[cls "grow"] #[
      textIn "p" #[cls "cut"] name,
      textIn "p" #[cls "muted"] s!"{day "Made" made}, {(used.map (day "last used")).getD "never used"}"],
    button #[cls "action plain", label s!"Take back {name}", onClick (tell (.takeBack password.id))]
      #[textIn "span" #[cls "words"] "Take back"]]).keyed password.id

private def gitPasswords (page : AccountPage) (tell : Msg → μ) : Array (Html μ) :=
  let { name, refusal, all, made, .. } := page
  let made := made.toArray.map fun (password, { name, .. }) =>
    div #[cls "made"] #[
      textIn "p" #[] s!"This is the password for “{name}”. Copy it now, because it is not shown again.",
      div #[cls "invite"] #[
        input #[cls "field command", .known madeName, label "Password for Git", value password, .attribute "readonly" ""],
        textButton "main" "Copy" (tell .copy)]]
  let list := match all with
    | none => #[textIn "p" #[cls "muted"] "Loading…"]
    | some [] => #[]
    | some all => #[node "ul" #[] (all.toArray.map (page.entry tell))]
  #[node "form" #[cls "invite", onEvent .submit (tell .make)] #[
      field "git password name" "What the password is for" name "Where you will use it, such as laptop" (tell ∘ .typeName),
      textButton "plain" "Make a password for Git" (tell .make) (enabled := !name.isEmpty)]] ++
    problem refusal ++ made ++ list

def view (page : AccountPage) (user : UserId) (tell : Msg → μ) (signOut : μ) : Html μ :=
  let part (title about : String) (content : Array (Html μ)) : Html μ :=
    node "section" #[] #[
      div #[] #[textIn "h2" #[] title, textIn "p" #[cls "muted"] about],
      div #[cls "deeds"] content]
  (node "main" #[cls "front"] #[div #[cls "contents account"] #[
    div #[cls "above"] #[
      div #[cls "grow"] #[textIn "h1" #[] "Account", textIn "p" #[cls "muted"] s!"You are signed in as {user}."],
      textButton "plain" "Sign out" signOut (icon := some Icon.signOut)],
    part "Password" "After a change you are signed out everywhere else." #[page.passwordForm user tell],
    part "Other browsers" "If you are still signed in on another computer, you can end that from here." #[
      textButton "plain" "Sign out everywhere else" (tell .signOutOthers)],
    part "Passwords for Git" "Git can use one of these instead of your own password. It opens nothing else, and you can take it back."
      (page.gitPasswords tell)], foot #[s!"Typeproof {Setup.version}"]]).keyed "account"

end AccountPage

end Web
