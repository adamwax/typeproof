import Web.TexLog

/-!
Files that a program misses and the server could not get. The program says in which line, and the server says why, after the logs of all
programs. The list of problems has both as one.
-/

namespace Web.MissingFile

open System (FilePath)

/-- What the server says about a file that it could not get, and why. -/
def failed (name reason : String) : String := s!"The file {name} is missing. {reason}"

/-- What it says about one that nobody has. -/
def unknown (name : String) : String :=
  s!"TeX Live has no file {name} either. Check its name, or upload the file to this project."

/-- The file that it says one of these about. -/
def subject? (said : String) : Option String :=
  let between? (before after : String) : Option String := do
    let name :: _ :: _ := (← said.dropPrefix? before).copy.splitOn after | none
    return name
  (between? "The file " " is missing. ").or (between? "TeX Live has no file " " either. ")

/-- Whether a program complains in its log, or in one line of it, that it misses this file. -/
def isMissedIn (log name : String) : Bool :=
  let stem := (FilePath.mk name).fileStem.getD name
  match (FilePath.mk name).extension with
  | some "tfm" => log.contains s!"={stem} "
  | some "ist" => [name, stem].any fun name => log.contains s!"style file {name} not found"
  | some "otf" | some "ttf" | some "ttc" => log.contains name
  | _ => [s!"`{name}' not found", s!"can't find file `{name}'", s!"style file {name}\n"].any (log.contains ·)

/-- Makes one problem of what a program and the server say about the same file. -/
def joined (problems : Array Problem) : Array Problem :=
  let reasons := problems.filterMap fun { message, .. } => (subject? message).map (·, message)
  let reason? (problem : Problem) : Option String := do
    guard (problem.severity == .error && (subject? problem.message).isNone)
    (reasons.find? fun (name, _) => isMissedIn s!"{problem.message}\n" name).map (·.2)
  let placed := problems.filterMap reason?
  (problems.filter (!placed.contains ·.message)).map fun problem => (reason? problem).elim problem ({ problem with message := · })

end Web.MissingFile
