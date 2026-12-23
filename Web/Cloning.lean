import Web.Controls
import Web.Destination
import Web.Effect

/-! How people work on a project with `git` on their own computer. -/

namespace Web.Cloning

open Collab Html Attribute Controls

/-- A name for the folder that `git` makes, which nobody has to put in quotation marks. -/
def folderName (project : String) : String :=
  let letters := project.toLower.map fun c => if c.isAlphanum || c == '.' || c == '_' then c else '-'
  let name := "-".intercalate ((letters.splitOn "-").filter (!·.isEmpty))
  let name := (name.dropWhile (· == '.')).copy
  if name.isEmpty then "project" else name

/-- Where `git` finds a project. `origin` is what the addresses of this server start with. -/
def addressOf (origin : String) (user : UserId) (project : ProjectInfo) : String :=
  s!"{origin.replace "://" s!"://{user}@"}/git/{Request.escape project.id}/{folderName project.name}"

/-- What to type into a terminal. A repository from elsewhere can only come into a project that `isEmpty`. -/
def command (origin : String) (user : UserId) (project : ProjectInfo) (isEmpty : Bool) : String :=
  let address := addressOf origin user project
  if isEmpty then s!"git push -u {address} HEAD" else s!"git clone {address}"

/-- What effects call the field with the command in it. -/
def fieldName : String := "git command"

variable {μ : Type}

def view (project : ProjectInfo) (command : String) (isEmpty : Bool) (copy close : μ) : Html μ :=
  let code (words : String) : Html μ := textIn "code" #[] words
  let lead := if isEmpty then "If you have a repository already, this puts it into the project."
    else "This copies the project to your computer, with everything that was written so far."
  let after := #[.text "Git asks for the password that you sign in with here. After that, ", code "git pull", .text " brings what others write"] ++
    if !project.role.covers .editor then #[.text ". As you cannot change the files of this project, you cannot push."]
    else #[.text ", and ", code "git push", .text " sends what you commit."]
  dialog "Use Git" close #[
    textIn "p" #[] lead,
    div #[cls "invite"] #[
      input #[cls "field command", .known fieldName, label "Command", value command, .attribute "readonly" ""],
      textButton "main" "Copy" copy],
    node "p" #[] after,
    node "p" #[] #[.text "To keep that password off your computer, ",
      textIn "a" #[href Destination.account.fragment] "make one only for Git", .text "."],
    div #[cls "choices"] #[textButton "plain" "Done" close]]

end Web.Cloning
