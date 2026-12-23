import Collab.Message

/-! What people set for themselves. The browser keeps it for all their projects, and for the next time. -/

namespace Web

inductive Theme where
  /-- Light or dark, as the computer is set. -/
  | system
  | light
  | dark
deriving BEq, DecidableEq, Repr, Inhabited

namespace Theme

def all : List Theme := [.system, .light, .dark]

def name : Theme → String
  | .system => "system"
  | .light => "light"
  | .dark => "dark"

/-- The theme that the button turns to. -/
def next : Theme → Theme
  | .system => .light
  | .light => .dark
  | .dark => .system

end Theme

structure Settings where
  theme : Theme := .system
  /-- Whether the PDF follows the text by itself. If not, it waits until someone compiles. -/
  follows : Bool := true
  /-- Whether misspelled words are underlined. -/
  checksSpelling : Bool := true
  /-- Whether the comments are listed beside the source. -/
  listsComments : Bool := false
  /-- The projects in which they only suggest what they write, although they could change the text. -/
  suggestsIn : List Collab.ProjectId := []
deriving BEq, Repr, Inhabited

namespace Settings

/-- As the browser keeps them. Another version of the client takes the words that it knows. -/
def words (settings : Settings) : String :=
  let { theme, follows, checksSpelling, listsComments, suggestsIn } := settings
  let suggesting := String.join (suggestsIn.map fun project => s!" suggests={project}")
  s!"theme={theme.name} follows={follows} spelling={checksSpelling} comments={listsComments}{suggesting}"

def ofWords (words : String) : Settings :=
  (words.splitOn " ").foldl (init := {}) fun settings word =>
    match word.splitOn "=" with
    | ["theme", name] => { settings with theme := (Theme.all.find? (·.name == name)).getD settings.theme }
    | ["follows", answer] => { settings with follows := answer != "false" }
    | ["spelling", answer] => { settings with checksSpelling := answer != "false" }
    | ["comments", answer] => { settings with listsComments := answer == "true" }
    | ["suggests", project] => { settings with suggestsIn := settings.suggestsIn ++ [project] }
    | _ => settings

/-- Remembers whether they only suggest what they write in a project. -/
def withSuggesting (settings : Settings) (project : Collab.ProjectId) (suggests : Bool) : Settings :=
  if settings.suggestsIn.contains project == suggests then settings
  else { settings with suggestsIn := settings.suggestsIn.filter (· != project) ++ if suggests then [project] else [] }

end Settings

end Web
