import Collab.Codec

namespace Collab

/-- What it takes for `user` to send a message in a project. Whoever may comment can also suggest edits, and take back what they
have suggested. -/
def ClientMessage.needs (message : ClientMessage) (user : UserId) : Role :=
  match message with
  | .submit _ _ edit | .resume _ _ _ _ (some edit) => if edit.manner.onlySuggests then .commenter else .editor
  | .reject _ which => if which.all (·.author == user) then .commenter else .editor
  | .changeTree .. | .restore .. | .accept .. | .reopen .. | .setRoot .. | .learnWord .. => .editor
  | .comment .. => .commenter
  | .join .. | .openDoc .. | .place .. | .compile .. | .stop | .follow .. | .readHistory .. | .readRevision ..
  | .readChanges .. | .resume _ _ _ _ none | .ping | .readIndex .. | .checkWords .. | .suggestWords .. => .viewer

/-- What someone registers and logs in with. -/
structure Credentials where
  name : UserId
  password : String
deriving DecidableEq, Inhabited

namespace Credentials

/-- Whether a name to sign in with can have a character in it. -/
def isInNames (c : Char) : Bool := c.isLower || c.isDigit || c == '-' || c == '_' || c == '.'

def nameRule : String := "Only a to z, digits, dots, dashes, and underscores."

/-- What is wrong with a name that someone wants to sign in with. -/
def nameProblem? (name : UserId) : Option String :=
  if !name.all isInNames then some nameRule
  else if name.length < 2 || 32 < name.length then some "A name has 2 to 32 characters."
  else none

def passwordRule : String := "At least 8 characters."

/-- What is wrong with a password that someone wants to have. -/
def passwordProblem? (password : String) : Option String :=
  if password.length < 8 then some passwordRule else none

end Credentials

/-- What someone sends to get another password. -/
structure PasswordChange where
  current : String
  next : String
deriving DecidableEq, Inhabited

/-- A password that opens someone's projects to `git`, and nothing else. -/
structure GitPassword where
  /-- Tells it from the others. Nobody can find out the password from it. -/
  id : String
  /-- What its owner calls it, such as the computer that has it. -/
  name : String
  made : Time
  /-- When it was last used, to the hour. -/
  used : Option Time := none
deriving Repr, DecidableEq, Inhabited

/-- The longest name of such a password, in characters. -/
def GitPassword.longestName : Nat := 100

/-- Who changed something in a project for the last time, and when. -/
structure LastChange where
  user : UserId
  time : Time
deriving Repr, DecidableEq, Inhabited

/-- A project in the list of someone who is a member of it. -/
structure ProjectInfo where
  id : ProjectId
  name : String
  role : Role
  /-- It is not known for some projects that nobody has changed for a long time. -/
  changed : Option LastChange := none
deriving Repr, DecidableEq, Inhabited

/-- The longest name of a project, in characters. -/
def ProjectInfo.longestName : Nat := 100

/-- Who is logged in, and their projects. -/
structure Account where
  user : UserId
  projects : List ProjectInfo
deriving Repr, DecidableEq, Inhabited

structure Member where
  user : UserId
  role : Role
deriving Repr, DecidableEq, Inhabited

/-- Something that a new project can start with. -/
structure Template where
  /-- What it is called in addresses. -/
  id : String
  name : String
  /-- What it is listed under, together with the others of its kind. -/
  group : String := ""
  /-- Whose it is, or what it is made with. People can search for that, too. -/
  about : String := ""
  /-- Whether the server has its files already. Otherwise it downloads them when someone picks it. -/
  isHere : Bool := true
deriving Repr, DecidableEq, Inhabited

/-- What a project starts with if nobody chooses anything else. -/
def Template.article : Template := { id := "article", name := "Short article", about := "For notes, or a preprint on arXiv" }

/-- A link that lets whoever opens it into a project. -/
structure Link where
  role : Role
  /-- The end of its address, which nobody can guess. -/
  secret : String
deriving Repr, DecidableEq, Inhabited

namespace Codec

instance : Codec Credentials where
  bytes credentials := bytes (credentials.name, credentials.password)
  read input position :=
    (read input position).map fun ((name, password), position) => ({ name, password }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec PasswordChange where
  bytes change := bytes (change.current, change.next)
  read input position :=
    (read input position).map fun ((current, next), position) => ({ current, next }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec GitPassword where
  bytes password := bytes (password.id, password.name, password.made, password.used)
  read input position :=
    (read input position).map fun ((id, name, made, used), position) => ({ id, name, made, used }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec LastChange where
  bytes change := bytes (change.user, change.time)
  read input position :=
    (read input position).map fun ((user, time), position) => ({ user, time }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec ProjectInfo where
  bytes project := bytes (project.id, project.name, project.role, project.changed)
  read input position :=
    (read input position).map fun ((id, name, role, changed), position) => ({ id, name, role, changed }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Account where
  bytes account := bytes (account.user, account.projects)
  read input position :=
    (read input position).map fun ((user, projects), position) => ({ user, projects }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Member where
  bytes member := bytes (member.user, member.role)
  read input position :=
    (read input position).map fun ((user, role), position) => ({ user, role }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Template where
  bytes template := bytes (template.id, template.name, template.group, template.about, template.isHere)
  read input position :=
    (read input position).map fun ((id, name, group, about, isHere), position) =>
      ({ id, name, group, about, isHere }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec Link where
  bytes link := bytes (link.role, link.secret)
  read input position :=
    (read input position).map fun ((role, secret), position) => ({ role, secret }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

end Codec

end Collab
