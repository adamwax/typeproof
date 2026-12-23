import Collab.Presence
import Web.Buffer

namespace Web

open Collab (Op Step)
export Collab (Side shift shiftBack)

/-- Puts `text` in place of the characters from `start` to `stop`. -/
structure Change where
  start : Nat
  stop : Nat
  text : String
deriving BEq, Repr, Inhabited

namespace Change

/-- One operation for several changes, which must be in order and not overlap. Every position is
counted in the text before any of them. -/
def toOp (changes : Array Change) : Op :=
  (changes.foldl (init := ([], 0)) fun (steps, passed) change =>
    let steps := if change.start > passed then .retain (change.start - passed) :: steps else steps
    let steps := if change.text.isEmpty then steps else .insert change.text :: steps
    let steps := if change.stop > change.start then .delete (change.stop - change.start) :: steps else steps
    (steps, change.stop)).1.reverse

/-- The changes an operation makes, in order. Insertions and deletions at one place become one change. -/
def ofOp (op : Op) : Array Change :=
  (op.foldl (init := (#[], 0)) fun (changes, passed) step =>
    match step with
    | .retain count => (changes, passed + count)
    | .insert text => (grow changes passed 0 text, passed)
    | .delete count => (grow changes passed count "", passed + count)).1
where
  grow (changes : Array Change) (position removed : Nat) (text : String) : Array Change :=
    match changes.back? with
    | some last =>
      if last.stop == position then
        changes.pop.push { last with stop := position + removed, text := last.text ++ text }
      else
        changes.push { start := position, stop := position + removed, text }
    | none => changes.push { start := position, stop := position + removed, text }

end Change

/-- The operation that takes back what `op` does to `buffer`. -/
def Buffer.inverseOf (buffer : Buffer) (op : Op) : Op :=
  (op.foldl (init := (([] : Op), 0)) fun (steps, position) step =>
    match step with
    | .retain count => (.retain count :: steps, position + count)
    | .insert text => (.delete text.length :: steps, position)
    | .delete count =>
      (.insert (buffer.slice position (position + count)) :: steps, position + count)).1.reverse

end Web
