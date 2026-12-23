import Collab.Text

namespace Collab

inductive Step where
  | retain (count : Nat)
  | insert (text : String)
  | delete (count : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- An edit, read from the start of the text. Text after the last step is kept. -/
abbrev Op := List Step

namespace Op

/-- Fails when a step reaches past the end of the text. -/
def apply (op : Op) (text : Text) : Option Text :=
  go op (.ofString "") text
where
  go : Op → Text → Text → Option Text
    | [], done, rest => some (done ++ rest)
    | .retain count :: op, done, rest =>
      if count ≤ rest.length then
        let (kept, rest) := rest.split count
        go op (done ++ kept) rest
      else none
    | .insert text :: op, done, rest => go op (done ++ .ofString text) rest
    | .delete count :: op, done, rest =>
      if count ≤ rest.length then go op done (rest.split count).2 else none

/-- Whether an edit leaves the text as it is. -/
def isNothing (op : Op) : Bool :=
  op.all (· matches .retain _)

/-- Adds a step to an op stored last step first, merging steps of the same kind. -/
def push : Op → Step → Op
  | done, .retain 0 => done
  | done, .delete 0 => done
  | done, .insert "" => done
  | .retain before :: done, .retain count => .retain (before + count) :: done
  | .insert before :: done, .insert text => .insert (before ++ text) :: done
  | .delete before :: done, .delete count => .delete (before + count) :: done
  | done, step => step :: done

/-- Adds the remaining steps to an op stored last step first, and puts it in reading order. -/
def finish (done rest : Op) : Op :=
  (rest.foldl push done).reverse

/-- Puts what is left of a retain back in front of an op. -/
def retainMore (count : Nat) (op : Op) : Op :=
  if count = 0 then op else .retain count :: op

/-- Puts what is left of a delete back in front of an op. -/
def deleteMore (count : Nat) (op : Op) : Op :=
  if count = 0 then op else .delete count :: op

/-- Puts what is left of an insert back in front of an op. -/
def insertMore (text : String) (op : Op) : Op :=
  if text.length = 0 then op else .insert text :: op

/-- The first `count` characters and the rest, without copying when nothing is left over. -/
def cut (text : String) (count : Nat) : String × String :=
  if text.length ≤ count then (text, "") else ((text.take count).copy, (text.drop count).copy)

theorem length_retainMore (count : Nat) (op : Op) :
    (retainMore count op).length = op.length + if count = 0 then 0 else 1 := by
  simp only [retainMore]; split <;> simp

theorem length_deleteMore (count : Nat) (op : Op) :
    (deleteMore count op).length = op.length + if count = 0 then 0 else 1 := by
  simp only [deleteMore]; split <;> simp

theorem length_insertMore (text : String) (op : Op) :
    (insertMore text op).length = op.length + if text.length = 0 then 0 else 1 := by
  simp only [insertMore]; split <;> simp

theorem toList_cut (text : String) (count : Nat) :
    (cut text count).1.toList = text.toList.take count ∧
      (cut text count).2.toList = text.toList.drop count := by
  simp only [cut]
  split
  · rename_i short
    rw [← String.length_toList] at short
    simp [List.take_of_length_le short, short]
  · simp

theorem length_cut (text : String) (count : Nat) :
    (cut text count).1.length = min count text.length ∧
      (cut text count).2.length = text.length - count := by
  simp [← String.length_toList, toList_cut]

/--
Rewrites two edits of the same text so that each can follow the other. The first result follows
`right`, and the second follows `left`. Where both insert at one place, the text from `left` comes
first.
-/
def transform (left right : Op) : Op × Op :=
  go left right [] []
where
  go : Op → Op → Op → Op → Op × Op
    | .insert text :: left, right, left', right' =>
      go left right (left'.push (.insert text)) (right'.push (.retain text.length))
    | left, .insert text :: right, left', right' =>
      go left right (left'.push (.retain text.length)) (right'.push (.insert text))
    | [], right, left', right' => (left'.reverse, finish right' right)
    | left, [], left', right' => (finish left' left, right'.reverse)
    | .retain m :: left, .retain n :: right, left', right' =>
      let count := min m n
      go (retainMore (m - count) left) (retainMore (n - count) right)
        (left'.push (.retain count)) (right'.push (.retain count))
    | .delete m :: left, .delete n :: right, left', right' =>
      let count := min m n
      go (deleteMore (m - count) left) (deleteMore (n - count) right) left' right'
    | .delete m :: left, .retain n :: right, left', right' =>
      let count := min m n
      go (deleteMore (m - count) left) (retainMore (n - count) right)
        (left'.push (.delete count)) right'
    | .retain m :: left, .delete n :: right, left', right' =>
      let count := min m n
      go (retainMore (m - count) left) (deleteMore (n - count) right)
        left' (right'.push (.delete count))
  termination_by left right => left.length + right.length
  decreasing_by all_goals grind [length_retainMore, length_deleteMore]

/-- One edit with the effect of `first` followed by `second`. -/
def compose (first second : Op) : Op :=
  go first second []
where
  go : Op → Op → Op → Op
    | first, .insert text :: second, done => go first second (done.push (.insert text))
    | .delete count :: first, second, done => go first second (done.push (.delete count))
    | [], second, done => finish done second
    | first, [], done => finish done first
    | .retain m :: first, .retain n :: second, done =>
      let count := min m n
      go (retainMore (m - count) first) (retainMore (n - count) second) (done.push (.retain count))
    | .retain m :: first, .delete n :: second, done =>
      let count := min m n
      go (retainMore (m - count) first) (deleteMore (n - count) second) (done.push (.delete count))
    | .insert text :: first, .retain n :: second, done =>
      let parts := cut text n
      go (insertMore parts.2 first) (retainMore (n - text.length) second)
        (done.push (.insert parts.1))
    | .insert text :: first, .delete n :: second, done =>
      go (insertMore (cut text n).2 first) (deleteMore (n - text.length) second) done
  termination_by first second => first.length + second.length
  decreasing_by all_goals grind [length_retainMore, length_deleteMore, length_insertMore, length_cut]

/-- Places in the text after an edit where that is new or something is gone. What it inserts has one at its end, and from its start
on one after every 2000 characters, since hardly any page has fewer. -/
def places (op : Op) : List Nat :=
  go op 0
where
  go : Op → Nat → List Nat
    | [], _ => []
    | .retain count :: op, position => go op (position + count)
    | .delete _ :: op, position => position :: go op position
    | .insert text :: op, position =>
      let next := position + text.length
      (next - 1) :: (List.range' position (text.length / 2000 + 1) 2000).filter (· < next - 1) ++ go op next

/-- The same edit, except that it leaves characters alone in whose place it would put equal ones. `slice` returns the text between two
positions. -/
def spare (op : Op) (slice : Nat → Nat → String) : Op :=
  go op 0 0 "" []
where
  /-- From `start` on, `gone` characters go, and `come` comes in their place. -/
  go : Op → (start gone : Nat) → (come : String) → (done : Op) → Op
    | [], start, gone, come, done => (replace start gone come done).reverse
    | .retain count :: op, start, gone, come, done =>
      go op (start + gone + count) 0 "" ((replace start gone come done).push (.retain count))
    | .insert text :: op, start, gone, come, done => go op start gone (come ++ text) done
    | .delete count :: op, start, gone, come, done => go op start (gone + count) come done
  replace (start gone : Nat) (come : String) (done : Op) : Op :=
    if gone == 0 || come.isEmpty then (done.push (.insert come)).push (.delete gone)
    else
      let old := (slice start (start + gone)).toList
      let new := come.toList
      let before := common old new 0
      let after := min (common old.reverse new.reverse 0) (min gone new.length - before)
      let come := String.ofList ((new.drop before).take (new.length - before - after))
      (((done.push (.retain before)).push (.insert come)).push (.delete (gone - before - after))).push (.retain after)
  /-- How many characters two lists have in common at the start, and `count` more. -/
  common : List Char → List Char → (count : Nat) → Nat
    | one :: ones, other :: others, count => if one == other then common ones others (count + 1) else count
    | _, _, count => count

/-- The edit that undoes `op`, given the text `op` was applied to. -/
def invert (op : Op) (text : Text) : Op :=
  go op text []
where
  go : Op → Text → Op → Op
    | [], _, done => done.reverse
    | .retain count :: op, rest, done => go op (rest.split count).2 (done.push (.retain count))
    | .insert text :: op, rest, done => go op rest (done.push (.delete text.length))
    | .delete count :: op, rest, done =>
      let (removed, rest) := rest.split count
      go op rest (done.push (.insert removed.toString))

end Op

end Collab
