import Std.Data.HashMap
import Collab.Account
import Collab.Colour
import Store.Journal
import Store.Password

/-!
Who may log in, which projects there are, and what each member may do in them.
-/

namespace Store

open Collab

structure Login where
  user : UserId
  time : Time
deriving Repr, DecidableEq, Inhabited

/-- How long a login lasts: thirty days, in milliseconds. -/
def Login.lifetime : Time := 30 * 24 * 60 * 60 * 1000

structure Project where
  name : String
  members : Std.HashMap UserId Role
  /-- The same people, in the order in which they have joined. -/
  order : Array UserId

/-- A link that is on, and where it leads. -/
structure Invitation extends Link where
  project : ProjectId
deriving Repr, DecidableEq, Inhabited

/-- A password for `git`, and whose it is. -/
structure GitKey extends GitPassword where
  user : UserId
deriving Repr, DecidableEq, Inhabited

/-- What a secret is looked up by. Looking for the secret itself would take longer the more of it is right. -/
def hashOf (secret : String) : String :=
  toHex (sha256 secret.toUTF8)

structure Accounts where
  passwords : Std.HashMap UserId PasswordHash := ∅
  /-- By the hash of the token that the browser holds, so that reading this file lets nobody in. -/
  logins : Std.HashMap String Login := ∅
  projects : Std.HashMap ProjectId Project := ∅
  /-- By the hash of the secret. -/
  invitations : Std.HashMap String Invitation := ∅
  /-- By their ids, which are the hashes of the passwords. -/
  gitKeys : Std.HashMap String GitKey := ∅

inductive AccountChange where
  | register (user : UserId) (password : PasswordHash)
  | logIn (tokenHash : String) (login : Login)
  | logOut (tokenHash : String)
  /-- Replaces a password that is lost. Someone else may have known it, so this ends all logins of that user and takes back
  their passwords for `git`. -/
  | setPassword (user : UserId) (password : PasswordHash)
  /-- Someone replaces their own password. Only the login with the token `kept`, from which they do that, goes on. -/
  | changePassword (user : UserId) (password : PasswordHash) (kept : String)
  /-- Someone ends all of their logins except the one that they do that from. -/
  | logOutOthers (user : UserId) (kept : String)
  | makeGitKey (key : GitKey)
  | removeGitKey (user : UserId) (id : String)
  | useGitKey (id : String) (time : Time)
  | createProject (project : ProjectId) (name : String) (owner : UserId)
  | deleteProject (project : ProjectId)
  | renameProject (project : ProjectId) (name : String)
  | setRole (project : ProjectId) (user : UserId) (role : Role)
  | removeMember (project : ProjectId) (user : UserId)
  | invite (invitation : Invitation)
  | uninvite (project : ProjectId) (role : Role)
  /-- Someone opens a link. -/
  | join (secret : String) (user : UserId)
deriving Repr, DecidableEq, Inhabited

namespace Accounts

/-- Gives somebody a role in a project. Whoever is new there comes after all others. -/
private def appoint (project : Project) (user : UserId) (role : Role) : Project :=
  { project with
    members := project.members.insert user role
    order := if user ∈ project.members then project.order else project.order.push user }

/-- Replaces a project by the same one with other members, unless that would leave it without an owner. -/
private def setMembers (accounts : Accounts) (id : ProjectId) (project : Project) : Option Accounts :=
  if project.members.any fun _ role => role == .owner then
    some { accounts with projects := accounts.projects.insert id project }
  else none

/-- The link with this secret, if it is on. -/
def invitation? (accounts : Accounts) (secret : String) : Option Invitation :=
  accounts.invitations[hashOf secret]?

/-- The link that gives this role, if it is on. -/
def link? (accounts : Accounts) (project : ProjectId) (role : Role) : Option Link :=
  accounts.invitations.valuesArray.findSome? fun invitation =>
    if invitation.project == project && invitation.role == role then some invitation.toLink else none

/-- Whether a token is that of a login of this user. -/
private def isLogin (accounts : Accounts) (user : UserId) (tokenHash : String) : Bool :=
  accounts.logins[tokenHash]?.any (·.user == user)

/-- Ends the logins of someone, unless they have the token `kept`. -/
private def endLogins (accounts : Accounts) (user : UserId) (kept : Option String) : Accounts :=
  { accounts with logins := accounts.logins.filter fun tokenHash login => login.user != user || some tokenHash == kept }

/-- Fails when a name is taken, someone or something is missing, a project would lose its last owner, a link is on
already, or it would make someone an owner. -/
def change (accounts : Accounts) : AccountChange → Option Accounts
  | .register user password =>
    if user ∈ accounts.passwords then none
    else some { accounts with passwords := accounts.passwords.insert user password }
  | .logIn tokenHash login =>
    if login.user ∈ accounts.passwords then
      let current := accounts.logins.filter fun _ old => login.time < old.time + Login.lifetime
      some { accounts with logins := current.insert tokenHash login }
    else none
  | .logOut tokenHash =>
    if tokenHash ∈ accounts.logins then
      some { accounts with logins := accounts.logins.erase tokenHash }
    else none
  | .setPassword user password =>
    if user ∈ accounts.passwords then
      some { accounts.endLogins user none with
        passwords := accounts.passwords.insert user password
        gitKeys := accounts.gitKeys.filter fun _ key => key.user != user }
    else none
  | .changePassword user password kept =>
    if accounts.isLogin user kept then
      some { accounts.endLogins user kept with passwords := accounts.passwords.insert user password }
    else none
  | .logOutOthers user kept => if accounts.isLogin user kept then some (accounts.endLogins user kept) else none
  | .makeGitKey key =>
    if key.user ∈ accounts.passwords ∧ key.id ∉ accounts.gitKeys then
      some { accounts with gitKeys := accounts.gitKeys.insert key.id key }
    else none
  | .removeGitKey user id =>
    if accounts.gitKeys[id]?.any (·.user == user) then some { accounts with gitKeys := accounts.gitKeys.erase id }
    else none
  | .useGitKey id time => do
    let key ← accounts.gitKeys[id]?
    some { accounts with gitKeys := accounts.gitKeys.insert id { key with used := time } }
  | .createProject id name owner =>
    if id ∈ accounts.projects ∨ owner ∉ accounts.passwords then none
    else some { accounts with
      projects := accounts.projects.insert id { name, members := {(owner, .owner)}, order := #[owner] } }
  | .deleteProject id =>
    if id ∈ accounts.projects then
      some { accounts with
        projects := accounts.projects.erase id
        invitations := accounts.invitations.filter fun _ invitation => invitation.project != id }
    else none
  | .renameProject id name => do
    let project ← accounts.projects[id]?
    some { accounts with projects := accounts.projects.insert id { project with name } }
  | .setRole id user role => do
    let project ← accounts.projects[id]?
    if user ∈ accounts.passwords then accounts.setMembers id (appoint project user role) else none
  | .removeMember id user => do
    let project ← accounts.projects[id]?
    if user ∈ project.members then
      accounts.setMembers id { project with members := project.members.erase user, order := project.order.erase user }
    else none
  | .invite invitation =>
    let { project, role, secret } := invitation
    if project ∈ accounts.projects ∧ role ≠ .owner ∧ accounts.link? project role = none ∧
        hashOf secret ∉ accounts.invitations then
      some { accounts with invitations := accounts.invitations.insert (hashOf secret) invitation }
    else none
  | .uninvite project role =>
    if (accounts.link? project role).isSome then
      let others := accounts.invitations.filter fun _ other => !(other.project == project && other.role == role)
      some { accounts with invitations := others }
    else none
  | .join secret user => do
    let { project := id, role, .. } ← accounts.invitation? secret
    let project ← accounts.projects[id]?
    if user ∈ accounts.passwords then
      let role := (project.members[user]?.map (·.max role)).getD role
      accounts.setMembers id (appoint project user role)
    else none

/-- Who is logged in with a token, at the time `now`. -/
def userOf? (accounts : Accounts) (tokenHash : String) (now : Time) : Option UserId := do
  let login ← accounts.logins[tokenHash]?
  if now < login.time + Login.lifetime then some login.user else none

private theorem userOf?_endLogins (accounts : Accounts) (user : UserId) (kept : Option String) (tokenHash : String)
    (now : Time) : (accounts.endLogins user kept).userOf? tokenHash now =
      (accounts.userOf? tokenHash now).filter fun other => other != user || some tokenHash == kept := by
  simp only [endLogins, userOf?, Std.HashMap.getElem?_filter']
  cases accounts.logins[tokenHash]? with
  | none => rfl
  | some login => grind

/-- A new password for someone who lost theirs ends every login of that user, and no other. -/
theorem userOf?_of_setPassword {accounts after : Accounts} {user : UserId} {password : PasswordHash}
    (changed : accounts.change (.setPassword user password) = some after) (tokenHash : String) (now : Time) :
    after.userOf? tokenHash now = (accounts.userOf? tokenHash now).filter (· != user) := by
  simp only [change] at changed
  split at changed
  · cases changed
    have := accounts.userOf?_endLogins user none tokenHash now
    simpa [userOf?] using this
  · contradiction

/-- Whoever changes their password stays logged in where they do it, and nowhere else. Nobody else notices. -/
theorem userOf?_of_changePassword {accounts after : Accounts} {user : UserId} {password : PasswordHash} {kept : String}
    (changed : accounts.change (.changePassword user password kept) = some after) (tokenHash : String) (now : Time) :
    after.userOf? tokenHash now =
      (accounts.userOf? tokenHash now).filter fun other => other != user || tokenHash == kept := by
  simp only [change] at changed
  split at changed
  · cases changed
    have := accounts.userOf?_endLogins user (some kept) tokenHash now
    simpa [userOf?] using this
  · contradiction

/-- The same goes for whoever logs out everywhere else. -/
theorem userOf?_of_logOutOthers {accounts after : Accounts} {user : UserId} {kept : String}
    (changed : accounts.change (.logOutOthers user kept) = some after) (tokenHash : String) (now : Time) :
    after.userOf? tokenHash now =
      (accounts.userOf? tokenHash now).filter fun other => other != user || tokenHash == kept := by
  simp only [change] at changed
  split at changed
  · cases changed
    simpa using accounts.userOf?_endLogins user (some kept) tokenHash now
  · contradiction

/-- Whose password for `git` this is, by its hash. -/
def gitUserOf? (accounts : Accounts) (id : String) : Option UserId :=
  accounts.gitKeys[id]?.map (·.user)

/-- Whoever lost their password loses those for `git` too. All others stay. -/
theorem gitUserOf?_of_setPassword {accounts after : Accounts} {user : UserId} {password : PasswordHash}
    (changed : accounts.change (.setPassword user password) = some after) (id : String) :
    after.gitUserOf? id = (accounts.gitUserOf? id).filter (· != user) := by
  simp only [change] at changed
  split at changed
  · cases changed
    simp only [gitUserOf?, Std.HashMap.getElem?_filter]
    cases accounts.gitKeys[id]? with
    | none => rfl
    | some key => grind
  · contradiction

/-- A password for `git` that was taken back opens nothing any more. The others stay. -/
theorem gitUserOf?_of_removeGitKey {accounts after : Accounts} {user : UserId} {id : String}
    (changed : accounts.change (.removeGitKey user id) = some after) (other : String) :
    after.gitUserOf? other = if other = id then none else accounts.gitUserOf? other := by
  simp only [change] at changed
  split at changed
  · cases changed
    simp only [gitUserOf?, Std.HashMap.getElem?_erase]
    grind
  · contradiction

/-- The passwords for `git` of someone, the newest first. -/
def gitPasswordsOf (accounts : Accounts) (user : UserId) : List GitPassword :=
  let own := accounts.gitKeys.fold (init := #[]) fun found _ key =>
    if key.user == user then found.push key.toGitPassword else found
  (own.qsort fun one other => other.made < one.made || other.made == one.made && one.id < other.id).toList

def role? (accounts : Accounts) (user : UserId) (project : ProjectId) : Option Role := do
  (← accounts.projects[project]?).members[user]?

def projectsOf (accounts : Accounts) (user : UserId) : List ProjectInfo :=
  let projects := accounts.projects.fold (init := #[]) fun found id project =>
    match project.members[user]? with
    | some role => found.push { id, name := project.name, role }
    | none => found
  (projects.qsort fun x y => x.name < y.name || x.name == y.name && x.id < y.id).toList

def membersOf (accounts : Accounts) (project : ProjectId) : List Member :=
  let members := (accounts.projects[project]?.map (·.members)).getD ∅
  let members := members.fold (init := #[]) fun found user role => found.push { user, role }
  (members.qsort (·.user < ·.user)).toList

/-- The colours of a project's members. Whoever has left has none any more. -/
def coloursIn (accounts : Accounts) (project : ProjectId) : List (UserId × Nat) :=
  coloursOf ((accounts.projects[project]?.map (·.order)).getD #[]).toList

/-- The links of a project that are on. -/
def linksOf (accounts : Accounts) (project : ProjectId) : List Link :=
  [Role.viewer, .commenter, .editor].filterMap (accounts.link? project)

/--
A link gives its role to whoever opens it, unless they have a higher one already. Nothing changes for anyone else, or
in another project.
-/
theorem role?_of_join {accounts after : Accounts} {secret : String} {user : UserId} {invitation : Invitation}
    (isOn : accounts.invitation? secret = some invitation)
    (joined : accounts.change (.join secret user) = some after) (other : UserId) (project : ProjectId) :
    after.role? other project =
      if other = user ∧ project = invitation.project then
        some (((accounts.role? user project).map (·.max invitation.role)).getD invitation.role)
      else accounts.role? other project := by
  simp only [change, isOn, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at joined
  obtain ⟨old, found, joined⟩ := joined
  split at joined
  · unfold setMembers at joined
    split at joined
    · cases joined
      simp only [role?, appoint, Std.HashMap.getElem?_insert]
      by_cases samePlace : project = invitation.project
      · subst samePlace
        by_cases sameUser : other = user
        · subst sameUser; simp [found]
        · simp [found, sameUser, Ne.symm sameUser, Std.HashMap.getElem?_insert]
      · simp [samePlace, Ne.symm samePlace]
    · contradiction
  · contradiction

/-- A new link turns no other off. -/
theorem on_of_invite {accounts after : Accounts} {secret : String} {invitation other : Invitation}
    (made : accounts.change (.invite invitation) = some after) (isOn : accounts.invitation? secret = some other) :
    after.invitation? secret = some other := by
  simp only [change] at made
  split at made
  · next h =>
    cases made
    simp only [invitation?, Std.HashMap.getElem?_insert] at isOn ⊢
    split
    · next same =>
      rw [← eq_of_beq same, Std.HashMap.getElem?_eq_none h.2.2.2] at isOn
      contradiction
    · exact isOn
  · contradiction

/-- A link that was turned off is off, whatever its secret is. -/
theorem off_of_uninvite {accounts after : Accounts} {project : ProjectId} {role : Role} {invitation : Invitation}
    (turnedOff : accounts.change (.uninvite project role) = some after)
    (isThis : invitation.project = project ∧ invitation.role = role) (secret : String) :
    after.invitation? secret ≠ some invitation := by
  simp only [change] at turnedOff
  split at turnedOff
  · cases turnedOff
    simp [invitation?, Std.HashMap.getElem?_filter, isThis]
  · contradiction

/-- Nobody gets in with a link that is off. -/
theorem join_eq_none {accounts : Accounts} {secret : String} (off : accounts.invitation? secret = none)
    (user : UserId) : accounts.change (.join secret user) = none := by
  simp [change, off]

end Accounts

/--
Shows that `user` may do in `project` what takes the role `needed`. Only `Accounts.grant?` makes one,
so whatever takes a grant cannot be reached without the check.
-/
structure Grant (project : ProjectId) (needed : Role) where
  private mk ::
  user : UserId
  role : Role
  covers : role.covers needed = true

namespace Accounts

def grant? (accounts : Accounts) (user : UserId) (project : ProjectId) (needed : Role) :
    Option (Grant project needed) :=
  match accounts.role? user project with
  | some role => if covers : role.covers needed then some { user, role, covers } else none
  | none => none

/-- A grant is for the user it was asked for, and holds the role that is on record. -/
theorem grant?_eq_some {accounts : Accounts} {user : UserId} {project : ProjectId} {needed : Role}
    {grant : Grant project needed} (h : accounts.grant? user project needed = some grant) :
    grant.user = user ∧ accounts.role? user project = some grant.role := by
  unfold grant? at h
  split at h
  · split at h
    · injection h with h
      subst h
      exact ⟨rfl, by assumption⟩
    · contradiction
  · contradiction

end Accounts

end Store

namespace Collab.Codec

open Store

instance : Codec PasswordHash where
  bytes password := bytes (password.salt, password.iterations, password.hash)
  read input position :=
    (read input position).map fun ((salt, iterations, hash), position) =>
      ({ salt, iterations, hash }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Login where
  bytes login := bytes (login.user, login.time)
  read input position :=
    (read input position).map fun ((user, time), position) => ({ user, time }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Invitation where
  bytes invitation := bytes (invitation.project, invitation.toLink)
  read input position :=
    (read input position).map fun ((project, link), position) => ({ toLink := link, project }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec GitKey where
  bytes key := bytes (key.user, key.toGitPassword)
  read input position :=
    (read input position).map fun ((user, password), position) => ({ toGitPassword := password, user }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec AccountChange where
  bytes
    | .register user password => tagged 0 (bytes (user, password))
    | .logIn tokenHash login => tagged 1 (bytes (tokenHash, login))
    | .logOut tokenHash => tagged 2 (bytes tokenHash)
    | .createProject project name owner => tagged 3 (bytes (project, name, owner))
    | .deleteProject project => tagged 4 (bytes project)
    | .setRole project user role => tagged 5 (bytes (project, user, role))
    | .removeMember project user => tagged 6 (bytes (project, user))
    | .invite invitation => tagged 7 (bytes invitation)
    | .uninvite project role => tagged 8 (bytes (project, role))
    | .join secret user => tagged 9 (bytes (secret, user))
    | .setPassword user password => tagged 10 (bytes (user, password))
    | .renameProject project name => tagged 11 (bytes (project, name))
    | .changePassword user password kept => tagged 12 (bytes (user, password, kept))
    | .logOutOthers user kept => tagged 13 (bytes (user, kept))
    | .makeGitKey key => tagged 14 (bytes key)
    | .removeGitKey user id => tagged 15 (bytes (user, id))
    | .useGitKey id time => tagged 16 (bytes (id, time))
  read input position := do
    let (tag, position) ← readByte input position
    match tag with
    | 0 => (read input position).map fun ((user, password), next) => (.register user password, next)
    | 1 => (read input position).map fun ((tokenHash, login), next) => (.logIn tokenHash login, next)
    | 2 => (read input position).map fun (tokenHash, next) => (.logOut tokenHash, next)
    | 3 => (read input position).map fun ((project, name, owner), next) =>
      (.createProject project name owner, next)
    | 4 => (read input position).map fun (project, next) => (.deleteProject project, next)
    | 5 => (read input position).map fun ((project, user, role), next) =>
      (.setRole project user role, next)
    | 6 => (read input position).map fun ((project, user), next) => (.removeMember project user, next)
    | 7 => (read input position).map fun (invitation, next) => (.invite invitation, next)
    | 8 => (read input position).map fun ((project, role), next) => (.uninvite project role, next)
    | 9 => (read input position).map fun ((secret, user), next) => (.join secret user, next)
    | 10 => (read input position).map fun ((user, password), next) => (.setPassword user password, next)
    | 11 => (read input position).map fun ((project, name), next) => (.renameProject project name, next)
    | 12 => (read input position).map fun ((user, password, kept), next) => (.changePassword user password kept, next)
    | 13 => (read input position).map fun ((user, kept), next) => (.logOutOthers user kept, next)
    | 14 => (read input position).map fun (key, next) => (.makeGitKey key, next)
    | 15 => (read input position).map fun ((user, id), next) => (.removeGitKey user id, next)
    | 16 => (read input position).map fun ((id, time), next) => (.useGitKey id time, next)
    | _ => none
  read_bytes value before after := by cases value <;> simp

end Collab.Codec

namespace Store.Accounts

open System (FilePath)

private def log (data : FilePath) : FilePath :=
  data / "accounts.log"

/-- Opens the accounts of the server that keeps everything in the folder `data`. -/
def openIn (data : FilePath) : IO (Journal Accounts AccountChange) :=
  Journal.openAt (log data) {} change

/-- The accounts as they are by now, while the server may be running. `none` if there have never been any. -/
def readIn (data : FilePath) : IO (Option Accounts) := do
  unless ← (log data).pathExists do return none
  return some (← Journal.readAt (log data) {} change)

end Store.Accounts
