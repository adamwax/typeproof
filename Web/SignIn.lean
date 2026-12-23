import Web.Controls
import Web.Effect

/-! The first page: a name, a password, and the choice to make an account with them. -/

namespace Web

open Collab

structure SignIn where
  name : String := ""
  password : String := ""
  /-- Whether the form makes a new account. -/
  isNew : Bool := false
  /-- Whether a link that lets them into a project brought the person here. -/
  isInvited : Bool := false
  waiting : Bool := false
  complaint : Option Complaint := none
deriving Repr, Inhabited

namespace SignIn

inductive Msg where
  | typeName (text : String)
  | typePassword (text : String)
  | switch
  | submit
deriving Repr, Inhabited

/-- What the server gets. No name has a capital letter, but some people begin theirs with one, and so do some phones. -/
def credentials (form : SignIn) : Credentials :=
  { name := form.name.trimAscii.copy.toLower, password := form.password }

/-- What is wrong with the form, as far as the page can tell. -/
def problem? (form : SignIn) : Option Complaint :=
  let { name, password } := form.credentials
  if form.isNew then
    ((Credentials.nameProblem? name).map (.mk "name")) <|> ((Credentials.passwordProblem? password).map (.mk "password"))
  else if name.isEmpty then some { field := "name", reason := "Enter your name." }
  else if password.isEmpty then some { field := "password", reason := "Enter your password." }
  else none

/-- Says what is wrong, and leads to the field that it is about. -/
private def complain (complaint : Complaint) : Act SignIn Unit := do
  modify ({ · with waiting := false, complaint := some complaint })
  cause (.focus complaint.field)

def update : Msg → Act SignIn Unit
  | .typeName text => do
    modify ({ · with name := text, complaint := none })
    let form ← get
    -- Whatever else is typed, a character that no name can have stays wrong.
    if form.isNew && !form.credentials.name.all Credentials.isInNames then modify ({ · with complaint := form.problem? })
  | .typePassword text => modify fun form =>
    { form with password := text, complaint := form.complaint.filter (·.field == "name") }
  | .switch => do
    modify fun form => { form with isNew := !form.isNew, complaint := none }
    cause (.focus "name")
  | .submit => do
    cause .preventDefault
    let form ← get
    unless form.waiting do
      match form.problem? with
      | some complaint => complain complaint
      | none =>
        set { form with waiting := true, complaint := none }
        cause (.ask (if form.isNew then .register form.credentials else .signIn form.credentials))

/-- Shows why the server refused. -/
def refuse (response : Response) : Act SignIn Unit :=
  let isTaken := response.status == 409
  complain { field := if isTaken then "name" else "password", reason := response.reason }

variable {μ : Type}

open Html Attribute Controls

/-- What there is to do about a forgotten password. -/
def ifForgotten : Html μ :=
  node "p" #[cls "muted"] #[.text "If you forget your password, whoever runs this server can set a new one with ",
    textIn "code" #[] "typeproof reset-password NAME", .text "."]

def view (form : SignIn) (tell : Msg → μ) : Html μ :=
  let rule (rule : String) : String := if form.isNew then rule else ""
  let (words, question, answer) :=
    if form.isNew then ("Create account", "Already have an account?", "Sign in")
    else ("Sign in", "New to Typeproof?", "Create an account")
  node "main" #[cls "front"] #[
    div #[cls "title-page"] #[
      div #[cls "lean"] #[],
      node "form" #[.attribute "novalidate" "", onEvent .submit (tell .submit)] #[
        textIn "h1" #[] "Typeproof",
        textIn "p" #[cls "subtitle"] (if form.isInvited then "You are invited to a project" else "LaTeX, written together"),
        noted "name" (rule Credentials.nameRule) form.complaint
          (labelledField "name" "Name" "text" "username" form.name (tell ∘ .typeName)),
        noted "password" (rule Credentials.passwordRule) form.complaint
          (labelledField "password" "Password" "password"
            (if form.isNew then "new-password" else "current-password") form.password (tell ∘ .typePassword)),
        node "button" #[cls "action main", type "submit", disabled form.waiting]
          #[.text words],
        div #[cls "swap"] #[
          node "p" #[] #[
            .text s!"{question} ",
            button #[onClick (tell .switch)] #[.text answer]],
          ifForgotten]]],
    foot]

end SignIn

end Web
