import Collab.Presence
import Web.OpenFile

/-! Everybody else who is in the project, and where they are. -/

namespace Web

open Collab

/-- Somebody else who is in the project. -/
structure Other where
  user : UserId
  /-- Where they are, in the text as the server has it. -/
  presence : Presence
  /-- Changes whenever they move or write, so that their name shows at their caret for a while. -/
  beat : Nat := 0
deriving BEq, Repr, Inhabited

/-- They are in the order in which they have come. -/
abbrev Others := Array Other

namespace Others

/-- Takes in who is here, and in which files. Where a caret is follows for whoever has gone to another file. -/
def meet (others : Others) (self : UserId) (people : List (UserId × Option DocId)) : Others :=
  (people.filter (·.1 != self)).toArray.map fun (user, doc) =>
    match others.find? (·.user == user) with
    | some other => if other.presence.doc == doc then other else { other with presence := { doc } }
    | none => { user, presence := { doc } }

/-- Takes in where somebody's caret is in a file. -/
def place (others : Others) (user : UserId) (doc : DocId) (position : Nat) : Others :=
  others.map fun other =>
    if other.user != user then other
    else { other with presence := { doc := some doc, caret := some position }, beat := other.beat + 1 }

/-- Takes everybody's caret along with an edit that the server has made. -/
def follow (others : Others) (doc : DocId) (op : Op) (author : UserId) : Others :=
  others.map fun other =>
    let isTheirs := other.user == author
    let isAtWork := isTheirs && other.presence.doc == some doc && !op.isNothing
    { other with presence := other.presence.follow doc op isTheirs, beat := if isAtWork then other.beat + 1 else other.beat }

/-- Where somebody's caret is in a file here, if they are in it. -/
def caret? (others : Others) (file : OpenFile) (user : UserId) : Option Nat := do
  let { presence := { doc, caret }, .. } ← others.find? (·.user == user)
  guard (doc == some file.doc)
  return min (file.here (← caret)) file.editor.sheet.length

/-- The carets to draw in a file. -/
def caretsIn (others : Others) (file : OpenFile) : Array EditorView.Caret :=
  others.filterMap fun { user, beat, .. } => (others.caret? file user).map ({ user, position := ·, beat })

end Others

end Web
