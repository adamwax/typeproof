import Collab.Message
import Collab.Span

/-! Where people are in a project. The server and its clients take everybody along with the edits by the same rules. So nobody has to tell
where a caret is, unless somebody has moved it without writing. -/

namespace Collab

/-- Which way a position goes when text is inserted exactly there. -/
inductive Side where
  | before
  | after
deriving BEq, DecidableEq, Repr, Inhabited

/-- Where `position` ends up once `op` is applied. A position in deleted text goes to where it was. -/
def shift (op : Op) (position : Nat) (side : Side) : Nat :=
  go op 0 0
where
  go : Op → Nat → Nat → Nat
    | [], old, new => new + (position - old)
    | .retain count :: op, old, new =>
      if position < old + count then new + (position - old) else go op (old + count) (new + count)
    | .insert text :: op, old, new =>
      if position == old && side == .before then new else go op old (new + text.length)
    | .delete count :: op, old, new =>
      if position < old + count then new else go op (old + count) new

/-- Where a position in the text that `op` leads to was before. New text was where it went in. -/
def shiftBack (op : Op) (position : Nat) : Nat :=
  go op 0 0
where
  go : Op → Nat → Nat → Nat
    | [], old, new => old + (position - new)
    | .retain count :: op, old, new =>
      if position < new + count then old + (position - new) else go op (old + count) (new + count)
    | .insert text :: op, old, new =>
      if position < new + text.length then old else go op old (new + text.length)
    | .delete count :: op, old, new => go op (old + count) new

/-- Where an edit ends in the text that it leads to: behind the last thing that it changes. -/
def Op.stop? (op : Op) : Option Nat :=
  op.replacements.getLast?.map fun { place, come, .. } => place + come

/-- Where somebody is in a project: the file on their screen, if there is one, and where the caret is in it, if it is a text. -/
structure Presence where
  doc : Option DocId := none
  caret : Option Nat := none
deriving Repr, BEq, DecidableEq, Inhabited

namespace Presence

/-- Where somebody is after an edit of a file. If it `isTheirs`, their caret goes to its end. -/
def follow (presence : Presence) (doc : DocId) (op : Op) (isTheirs : Bool) : Presence :=
  if presence.doc != some doc then presence
  else { presence with caret := (if isTheirs then op.stop? else none) <|> presence.caret.map (shift op · .before) }

end Presence

end Collab
