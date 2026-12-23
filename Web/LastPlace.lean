import Collab.Message
import Web.Change
import Web.Wire

/-! Where somebody was in a file or in the PDF, so that they can get back there. -/

namespace Web

open Collab

/-- A position in a text, with its line and its column. These tell about where it is if nobody knows how the text has changed. -/
structure Landmark where
  position : Nat
  line : Nat
  column : Nat
deriving BEq, Repr, Inhabited

namespace Landmark

def of (buffer : Buffer) (position : Nat) : Landmark :=
  let line := buffer.lineAt position
  { position, line, column := position - buffer.lineStart line }

/-- Where it is in the text now. `change` is how that has changed since, if this is known. -/
def find (landmark : Landmark) (buffer : Buffer) (change : Option Op) (side : Side := .before) : Nat :=
  let { position, line, column } := landmark
  match change with
  | some op => min (shift op position side) buffer.length
  | none => min (buffer.lineStart line + column) (buffer.lineEnd line)

end Landmark

/-- Where somebody was in a file. The positions are those in the server's text at a revision. -/
structure LastPlace where
  doc : DocId
  revision : Revision
  caret : Landmark
  /-- Whether the server did not have yet what they had written right before the caret. -/
  isAhead : Bool := false
  /-- Something that was in view, which is the caret if that was. -/
  steady : Landmark
  /-- How far it was from the top of the view. -/
  down : Float
deriving BEq, Repr, Inhabited

/-- A point on a page of the PDF, measured from the corner of the page in the units of the PDF. -/
structure PagePoint where
  page : Nat
  x : Float
  y : Float
deriving BEq, Repr, Inhabited

instance : Emit Landmark := ⟨fun { position, line, column } => emit (position, line, column)⟩
instance : Parse Landmark := ⟨return { position := ← parse, line := ← parse, column := ← parse }⟩

instance : Emit LastPlace := ⟨fun { doc, revision, caret, isAhead, steady, down } =>
  emit (doc, revision, caret, isAhead, steady, down)⟩
instance : Parse LastPlace where
  parse := return {
    doc := ← parse
    revision := ← parse
    caret := ← parse
    isAhead := ← parse
    steady := ← parse
    down := ← parse }

instance : Emit PagePoint := ⟨fun { page, x, y } => emit (page, x, y)⟩
instance : Parse PagePoint := ⟨return { page := ← parse, x := ← parse, y := ← parse }⟩

end Web
