import Web.Controls
import Web.Destination
import Web.Effect
import Web.Palette
import Web.Projects

/-! Who can open a project, and what they may do with it. -/

namespace Web

open Collab

structure Members where
  project : ProjectId
  /-- What the addresses of this server start with. -/
  origin : String
  /-- `none` until the server has answered. -/
  all : Option (List Member) := none
  /-- Those whom the person has removed since the list is open. -/
  removed : List Member := []
  /-- Those that are on. Only for an owner, and `none` until the server has answered. -/
  links : Option (List Link) := none
  /-- The kind of link that is copied as soon as it is made. -/
  copying : Option Role := none
  name : String := ""
  /-- Whether the server knows nobody with that name. -/
  isStranger : Bool := false
  role : Role := .editor
  complaint : Option String := none
deriving Repr, Inhabited

namespace Members

/-- What effects call the field for a name. -/
def nameField : String := "member name"

/-- What effects call the field with a link in it, or the button that makes one. -/
def linkName (role : Role) : String := s!"{role.name} link"

/-- What effects call the button that copies a link for somebody who cannot be added by name. -/
def offerName : String := "offered link"

/-- The name in the field as the server knows it. -/
def userName (members : Members) : UserId := members.name.trimAscii.copy.toLower

/-- Whether that is an e-mail address. -/
def isAddress (members : Members) : Bool := members.name.contains '@'

/-- Why only a link can let the person in whose name is in the field. -/
def obstacle? (members : Members) : Option String :=
  if members.isAddress then some "Typeproof sends no e-mail."
  else members.complaint.filter fun _ => members.isStranger

inductive Msg where
  | type (name : String)
  | pickRole (role : Role)
  | add
  | setRole (user : UserId) (role : Role)
  | remove (member : Member)
  | makeLink (role : Role)
  | removeLink (role : Role)
  | copy (address : String)
  /-- Copies the link that lets somebody in with the role in the form, and makes it before if there is none. -/
  | offerLink
  | close
deriving Repr, Inhabited

/-- A link as people pass it on. -/
def addressOf (members : Members) (link : Link) : String :=
  s!"{members.origin}/{(Destination.invitation link.secret).fragment}"

private def copy (address : String) : Act Members Unit := do
  cause (.copy address)
  cause (.notify "The link is copied.")

/-- Leads to a link that is on, so that a key can copy it. -/
private def select (link : Link) : Act Members Unit := do
  cause (.focus (linkName link.role))
  cause (.select (linkName link.role) 0 ((← get).addressOf link).length)

/-- Closing is left to the page underneath. -/
def update : Msg → Act Members Unit
  | .type name => modify ({ · with name, isStranger := false, complaint := none })
  | .pickRole role => modify ({ · with role })
  | .add => do
    cause .preventDefault
    let members ← get
    let name := members.userName
    if members.isAddress then cause (.focus offerName)
    else unless name.isEmpty do cause (.ask (.setRole members.project name members.role))
  | .setRole user role => do
    modify fun members => { members with all := members.all.map (·.map fun member =>
      if member.user == user then { member with role } else member) }
    cause (.ask (.setRole (← get).project user role))
  | .remove member => do
    modify fun members => { members with removed := member :: members.removed.filter (·.user != member.user) }
    cause (.ask (.removeMember (← get).project member.user))
  | .makeLink role => do cause (.ask (.makeLink (← get).project role))
  | .removeLink role => do cause (.ask (.removeLink (← get).project role))
  | .copy address => copy address
  | .offerLink => do
    let members@{ project, links, .. } ← get
    -- Nobody becomes an owner by a link.
    let role := if members.role == .owner then .editor else members.role
    match (links.getD []).find? (·.role == role) with
    | some link => do
      select link
      copy (members.addressOf link)
    | none => do
      set { members with copying := some role }
      cause (.ask (.makeLink project role))
  | .close => pure ()

/-- Asks who is in the project now. -/
def refresh : Act Members Unit := do cause (.ask (.readMembers (← get).project))

/-- Handles the answer to a request about the people in the project. -/
def answered (request : Request) (response : Response) : Act Members Unit := do
  let others (role : Role) : Act Members (List Link) := return ((← get).links.getD []).filter (·.role != role)
  if !response.succeeded then modify ({ · with complaint := some response.reason })
  match request with
  | .readMembers _ => if response.succeeded then modify ({ · with all := response.content })
  | .setRole _ user _ | .removeMember _ user =>
    let isInField := (← get).userName == user
    if response.succeeded then modify fun members => { members with name := if isInField then "" else members.name, complaint := none }
    else
      if isInField && response.status == 404 then modify ({ · with isStranger := true })
      refresh
    if let .removeMember _ user := request then
      if response.succeeded && !((← get).links.getD []).isEmpty then
        cause (.notify s!"{user} could come back with a link that is still on.")
  | .readLinks _ => if response.succeeded then modify ({ · with links := response.content })
  | .makeLink _ role =>
    let { copying, .. } ← get
    modify ({ · with copying := copying.filter (· != role) })
    if let some link := (response.content : Option Link) then
      let links := link :: (← others role)
      modify ({ · with links := some links, complaint := none })
      select link
      if copying == some role then copy ((← get).addressOf link)
  | .removeLink _ role =>
    if response.succeeded then
      let links ← others role
      modify ({ · with links := some links, complaint := none })
  | _ => pure ()

variable {μ : Type}

open Html Attribute Controls

def rolePicker (name : String) (chosen : Role) (picked : Role → μ) : Html μ :=
  let option (role : Role) : Html μ :=
    textIn "option" #[.attribute "value" role.name,
      .property "selected" (.flag (role == chosen))] (roleName role)
  node "select" #[cls "field", label name, value chosen.name,
    onEdit .change fun edit => picked ((Role.ofName? edit.value).getD .editor)] (#[Role.viewer, .commenter, .editor, .owner].map option)

/-- What stands for all addresses of the computer that it is read on. -/
def ownPlaceholders : List String := ["0.0.0.0", "[::]"]

/-- What names only the computer that it is read on, if an address starts with that. -/
def ownName? (origin : String) : Option String :=
  let place := (origin.splitOn "://").getLastD ""
  let host := if place.startsWith "[" then (place.takeWhile (· != ']')).copy ++ "]" else (place.takeWhile (· != ':')).copy
  if (["localhost", "[::1]"] ++ ownPlaceholders).contains host || host.startsWith "127." then some host else none

/-- The link that lets people in with a role: a way to make it, or to copy it and to turn it off. The row is as high either way, and
whoever presses twice hits nothing else with the second click. -/
def linkRow (members : Members) (tell : Msg → μ) (role : Role) : Html μ :=
  let deed := match role with
    | .viewer => "read"
    | .commenter => "comment"
    | .editor | .owner => "edit"
  let button (kind words name : String) (message : Msg) (more : Attributes μ := #[]) : Html μ :=
    Html.button (#[cls s!"action {kind}", label name, onClick (tell message)] ++ more) #[textIn "span" #[cls "words"] words]
  let controls := match (members.links.getD []).find? (·.role == role) with
    | none => #[button "plain" "Make a link" s!"Make a link to {deed}" (.makeLink role) #[.known (linkName role)]]
    | some link =>
      let address := members.addressOf link
      #[input #[cls "field", .known (linkName role), label s!"Link to {deed}", value address, .attribute "readonly" ""],
        button "plain" "Copy" s!"Copy the link to {deed}" (.copy address),
        button "" "Turn off" s!"Turn off the link to {deed}" (.removeLink role)]
  (node "li" #[cls "member"] (#[Icon.link, textIn "span" #[cls "deed"] deed] ++ controls)).keyed role.name

/-- Why nobody else can open a link at an address with this name, and what to do about that. -/
private def ifOwn (name : String) : Html μ :=
  node "p" #[cls "muted"] <| #[.text s!"{name} is this computer, so no other can open a link to it. "] ++
    -- Whoever is at such an address has started Typeproof with the option already.
    if ownPlaceholders.contains name then #[.text "Open Typeproof at the address that it prints in the terminal, and make the link there."]
    else #[.text "Start Typeproof with the option ", textIn "code" #[] "--address 0.0.0.0",
      .text ", and open it at the address that it prints, such as http://192.168.1.5:8080. Then others in the same network can open the link."]

/-- The list of people, and those who were removed since it is open. They keep their rows, so that the next click does not hit somebody
else. -/
def rows (members : Members) (all : List Member) : List (Member × Bool) :=
  let removed := members.removed.filter fun { user, .. } => !all.any (·.user == user)
  (all.map (·, true) ++ removed.map (·, false)).mergeSort fun (one, _) (other, _) => one.user ≤ other.user

def view (members : Members) (user : UserId) (isOwner : Bool) (tell : Msg → μ) : Html μ :=
  let row (member : Member) (isIn : Bool) : Html μ :=
    let { user := someone, role } := member
    let mine := someone == user
    let controls := if !isIn then #[
        textIn "span" #[cls "muted"] "Removed",
        button #[cls "action plain", label s!"Undo removing {someone}", onClick (tell (.setRole someone role))]
          #[textIn "span" #[cls "words"] "Undo"],
        span #[cls "no-button"] #[]]
      else if isOwner && !mine then #[
        rolePicker s!"What {someone} may do" role (tell ∘ .setRole someone),
        iconButton s!"Remove {someone}" Icon.close (tell (.remove member))]
      else #[textIn "span" #[cls "muted"] (roleName role)] ++
        if mine && !isOwner then #[textButton "" "Leave" (tell (.remove member))] else #[]
    (node "li" #[classes [("member", true), ("removed", !isIn)]] (#[
      span #[cls "face", .style "--person" (Palette.person someone)] #[.text (initial someone)],
      textIn "span" #[cls "cut grow"] (if mine then s!"{someone} (you)" else someone)] ++
      controls)).keyed someone
  let list := match members.all with
    | none => textIn "p" #[cls "muted"] "Loading…"
    | some all => node "ul" #[cls "members"] ((members.rows all).toArray.map fun (member, isIn) => row member isIn)
  let form := if isOwner then
      let form := node "form" #[cls "invite", .onEvent .submit (tell .add)] #[
        field nameField "Name of the person" members.name "Name they signed up with" (tell ∘ .type) (more := #[isNoted nameField]),
        rolePicker "What they may do" members.role (tell ∘ .pickRole),
        textButton "main" "Add" (tell .add) (enabled := !members.name.isEmpty)]
      match members.obstacle? with
      | some obstacle => explained nameField (isComplaint := true) (content := form) #[.text s!"{obstacle} ",
          button #[.known offerName, onClick (tell .offerLink)] #[.text "Copy a link"], .text " for them instead."]
      | none => noted nameField "Whoever has no account here yet needs a link." (members.complaint.map (.mk nameField)) form
    else match members.complaint with
      | some reason => textIn "p" #[cls "complaint", .role "alert"] reason
      | none => textIn "p" #[cls "muted"] "Only an owner can let others in."
  let links := if members.links.isNone then #[] else
    #[(div #[cls "links"] (#[
      textIn "h3" #[] "Share with a link",
      textIn "p" #[cls "muted"] "Whoever opens it gets in, and can",
      node "ul" #[] (#[Role.editor, .commenter, .viewer].map (members.linkRow tell))] ++
      (ownName? members.origin).toArray.map ifOwn)).keyed "links"]
  dialog "People in this project" (tell .close) <| #[form] ++ links ++ #[list,
    div #[cls "choices"] #[textButton "plain" "Done" (tell .close)]]
where
  initial (name : String) : String :=
    match name.toList with
    | c :: _ => (String.singleton c).toUpper
    | [] => "?"

end Members

end Web
