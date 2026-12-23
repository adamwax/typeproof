namespace Collab

/-- What a member may do in a project. -/
inductive Role where
  /-- Reads and compiles, but changes nothing. -/
  | viewer
  /-- Also reads what people say about the text, and joins in. -/
  | commenter
  /-- Also changes the files. -/
  | editor
  /-- Also decides who the members are, and may delete the project. -/
  | owner
deriving Repr, DecidableEq, Inhabited

namespace Role

/-- Whether a member with this role may do what takes the role `needed`. -/
def covers : Role → (needed : Role) → Bool
  | .owner, _ => true
  | .editor, needed => needed != .owner
  | .commenter, needed => needed == .commenter || needed == .viewer
  | .viewer, needed => needed == .viewer

/-- The one of two roles that covers the other. -/
def max (one other : Role) : Role :=
  if one.covers other then one else other

theorem max_covers (one other : Role) : (one.max other).covers one ∧ (one.max other).covers other := by
  cases one <;> cases other <;> decide

/-- What a role is called in addresses and forms. -/
def name : Role → String
  | .viewer => "viewer"
  | .commenter => "commenter"
  | .editor => "editor"
  | .owner => "owner"

def ofName? (name : String) : Option Role :=
  [Role.viewer, .commenter, .editor, .owner].find? (·.name == name)

end Role

end Collab
