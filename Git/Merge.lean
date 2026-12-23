import Collab.Op.Lemmas
import Web.Diff

/-!
Putting together what two people did to one text at the same time. As in Git, that works if between the lines that one of them
changed and those that the other did there is at least one that has stayed as it was.
-/

namespace Git.Merge

open Collab
open Web.Diff (Row Run compareLines compareLines_old compareLines_new)

/-! ## Lines -/

/-- The lines of a text, each with what ends it. -/
def linesOf (text : String) : List String :=
  let parts := text.splitOn "\n"
  let lines := parts.dropLast.map (· ++ "\n") ++ (parts.getLast?.filter (· != "")).toList
  -- This always holds, but Lean's library does not prove enough about `splitOn` to show it.
  if String.join lines = text then lines else [text]

theorem join_linesOf (text : String) : String.join (linesOf text) = text := by
  simp only [linesOf]
  split
  · assumption
  · simp

/-- What a comparison has of the old text. -/
def oldLines (rows : List Row) : List String := rows.filterMap Row.old?

/-- What it has of the new one. -/
def newLines (rows : List Row) : List String := rows.filterMap Row.new?

/-! ## Edits -/

def stepsOf : Row → Op
  | .same line => [.retain line.length]
  | .gone line => [.delete line.length]
  | .added line => [.insert line]
  | .changed runs => runs.toList.flatMap fun { kept, gone, added } =>
    [.retain kept.length, .delete gone.length, .insert added]

/-- The edit that a comparison stands for. -/
def editOf (rows : List Row) : Op :=
  Op.finish [] (rows.flatMap stepsOf)

theorem run_stepsOf (row : Row) (op : Op) (rest : List Char) :
    Op.run (stepsOf row ++ op) ((row.old?.getD "").toList ++ rest) =
      (Op.run op rest).map ((row.new?.getD "").toList ++ ·) := by
  cases row with
  | same line => exact Op.run_retain_front String.length_toList op rest
  | gone line =>
    have := Op.run_delete_front (rest := rest) (String.length_toList (s := line)) op
    simpa [stepsOf, Row.old?, Row.new?] using this
  | added line => simp [stepsOf, Row.old?, Row.new?, Op.run]
  | changed runs =>
    simp only [stepsOf, Row.old?, Row.new?, Option.getD_some]
    induction runs.toList with
    | nil => simp
    | cons run runs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, String.join_cons, Run.old, Run.new,
        String.toList_append, List.append_assoc]
      rw [Op.run_retain_front String.length_toList, Op.run_delete_front String.length_toList, Op.run, ih]
      simp [Function.comp_def]

theorem run_editOf (rows : List Row) :
    Op.run (editOf rows) (String.join (oldLines rows)).toList = some (String.join (newLines rows)).toList := by
  have go (rows : List Row) : Op.run (rows.flatMap stepsOf) (String.join (oldLines rows)).toList =
      some (String.join (newLines rows)).toList := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      have := run_stepsOf row (rows.flatMap stepsOf) (String.join (oldLines rows)).toList
      rw [ih] at this
      cases old : row.old? <;> cases new : row.new? <;> simp_all [oldLines, newLines]
  simpa [editOf, Op.run_finish] using go rows

/-- The edit that a comparison stands for makes the new text out of the old one. -/
theorem apply_editOf {rows : List Row} {old new : String} (isOld : String.join (oldLines rows) = old)
    (isNew : String.join (newLines rows) = new) : (editOf rows).apply (.ofString old) = some (.ofString new) := by
  rw [Op.apply_eq_some, Text.toString_ofString, Text.toString_ofString, ← isOld, ← isNew]
  exact run_editOf rows

/-! ## Comparing -/

/-- Rows on their way down. -/
private structure Lowering where
  done : Array Row := #[]
  /-- Lines that were all added, or that all went. From `first` on, they can still move. -/
  loose : Array Row := #[]
  first : Nat := 0
  /-- Whether the last row belongs to a change that stays where it is, because some lines took the place of others. -/
  isFixed : Bool := false

namespace Lowering

def all (rows : Lowering) : Array Row := rows.done ++ rows.loose.extract rows.first

def step (rows : Lowering) (row : Row) : Lowering :=
  let stay (isFixed : Bool) : Lowering := { done := rows.all.push row, isFixed }
  match row, rows.loose[rows.first]? with
  | .same line, some next =>
    if next == .added line || next == .gone line then
      { rows with done := rows.done.push row, loose := rows.loose.push next, first := rows.first + 1 }
    else stay false
  | .same _, none => stay false
  | .added _, some (.added _) | .gone _, some (.gone _) => { rows with loose := rows.loose.push row }
  | .added _, none | .gone _, none => if rows.isFixed then stay true else { rows with loose := #[row], first := 0 }
  | _, _ => stay true

end Lowering

/--
Moves lines that were added, or that went, down as far as they can stand. If someone adds a paragraph, the empty line that
belongs to it can be the one before it or the one after it. Git does the same, and so two people who did the same thing did it in
the same place.
-/
def lower (rows : List Row) : List Row :=
  let lowered := (rows.foldl Lowering.step {}).all.toList
  -- This always holds. As it is checked, it needs no proof.
  if oldLines lowered = oldLines rows ∧ newLines lowered = newLines rows then lowered else rows

theorem oldLines_lower (rows : List Row) : oldLines (lower rows) = oldLines rows := by
  simp only [lower]
  split
  · next same => exact same.1
  · rfl

theorem newLines_lower (rows : List Row) : newLines (lower rows) = newLines rows := by
  simp only [lower]
  split
  · next same => exact same.2
  · rfl

@[irreducible] def compare (old new : String) : List Row :=
  lower (compareLines (linesOf old) (linesOf new)).toList

theorem join_old_compare (old new : String) : String.join (oldLines (compare old new)) = old := by
  rw [compare, oldLines_lower, oldLines, compareLines_old, join_linesOf]

theorem join_new_compare (old new : String) : String.join (newLines (compare old new)) = new := by
  rw [compare, newLines_lower, newLines, compareLines_new, join_linesOf]

/-- The edit that makes `new` out of `old`. It leaves alone what is the same in both. -/
def edit (old new : String) : Op := editOf (compare old new)

theorem apply_edit (old new : String) : (edit old new).apply (.ofString old) = some (.ofString new) :=
  apply_editOf (join_old_compare ..) (join_new_compare ..)

/-! ## Two edits of one text -/

private def isSame (row : Row) : Bool := row matches .same _

/-- Lines next to each other that all stayed, or that were all changed. -/
structure Part where
  /-- How many lines of the old text come before it. -/
  start : Nat
  /-- How many lines of the new one do. -/
  newStart : Nat
  rows : List Row
deriving Inhabited

namespace Part

def stop (part : Part) : Nat := part.start + (oldLines part.rows).length

def isChange (part : Part) : Bool := !part.rows.all isSame

/-- Whether two people changed the same or almost the same place. -/
def touches (one other : Part) : Bool := one.start ≤ other.stop && other.start ≤ one.stop

def agrees (one other : Part) : Bool :=
  one.start == other.start && oldLines one.rows == oldLines other.rows && newLines one.rows == newLines other.rows

/-- What is left of it if someone else has made the same change already. -/
def undone (part : Part) : List Row := (oldLines part.rows).map .same

end Part

def partsOf (rows : List Row) : List Part :=
  go 0 0 (rows.splitBy fun one other => isSame one == isSame other)
where
  go (start newStart : Nat) : List (List Row) → List Part
    | [] => []
    | rows :: rest =>
      { start, newStart, rows } :: go (start + (oldLines rows).length) (newStart + (newLines rows).length) rest

private theorem flatten_splitBy (same : Row → Row → Bool) (rows : List Row) : (rows.splitBy same).flatten = rows := by
  have go (rest : List Row) (last : Row) (group : List Row) (done : List (List Row)) :
      (List.splitBy.loop same rest last group done).flatten = done.reverse.flatten ++ (group.reverse ++ last :: rest) := by
    induction rest generalizing last group done with
    | nil => simp [List.splitBy.loop]
    | cons row rest ih =>
      simp only [List.splitBy.loop]
      split <;> simp [ih]
  cases rows with
  | nil => rfl
  | cons row rows => simp [List.splitBy, go]

theorem flatMap_partsOf (rows : List Row) : (partsOf rows).flatMap (·.rows) = rows := by
  have go (start newStart : Nat) (groups : List (List Row)) :
      (partsOf.go start newStart groups).flatMap (·.rows) = groups.flatten := by
    induction groups generalizing start newStart with
    | nil => rfl
    | cons group groups ih => simp [partsOf.go, ih]
  rw [partsOf, go, flatten_splitBy]

/-- What is to be done of a change if someone else has made those that are `near` it. Fails if they do not go together. -/
def Part.beside (part : Part) (near : List Part) : Except Part (List Row) :=
  match near with
  | [] => return part.rows
  | [other] => if part.agrees other then return part.undone else throw part
  | _ => throw part

/-- What is to be done of the changes `mine` if someone else has made `theirs`. -/
def settle (theirs mine : List Part) : Except Part (List Row) :=
  match mine with
  | [] => return []
  | part :: rest => do
    let theirs := theirs.dropWhile (·.stop < part.start)
    let rows ← part.beside (if part.isChange then theirs.takeWhile (part.touches ·) else [])
    return rows ++ (← settle theirs rest)

theorem oldLines_append (one other : List Row) : oldLines (one ++ other) = oldLines one ++ oldLines other :=
  List.filterMap_append ..

theorem Part.oldLines_beside {part : Part} {near : List Part} {rows : List Row} (chosen : part.beside near = .ok rows) :
    oldLines rows = oldLines part.rows := by
  have undone : oldLines part.undone = oldLines part.rows := by
    simp [Part.undone, oldLines, List.filterMap_map, Function.comp_def, Row.old?]
  unfold Part.beside at chosen
  split at chosen
  · cases chosen; rfl
  · split at chosen <;> cases chosen
    exact undone
  · cases chosen

theorem oldLines_settle {theirs mine : List Part} {rows : List Row} (settled : settle theirs mine = .ok rows) :
    oldLines rows = oldLines (mine.flatMap (·.rows)) := by
  induction mine generalizing theirs rows with
  | nil => cases settled; rfl
  | cons part rest ih =>
    simp only [settle, bind, Except.bind, pure, Except.pure] at settled
    split at settled
    · contradiction
    · next chosen isChosen =>
      split at settled
      · contradiction
      · next others isOthers =>
        cases settled
        rw [List.flatMap_cons, oldLines_append, oldLines_append, ih isOthers, Part.oldLines_beside isChosen]

/--
Rewrites the edit that makes `ours` out of `base` so that it can follow `theirs`, what someone else made of `base`. Fails with
the number of the line in `ours` where both changed something.
-/
def merge (base ours theirs : String) : Except Nat Op :=
  let mine := compare base ours
  if theirs = base then return editOf mine
  else
    let others := compare base theirs
    match settle ((partsOf others).filter (·.isChange)) (partsOf mine) with
    | .ok rows => return (Op.transform (editOf others) (editOf rows)).2
    | .error part => throw (part.newStart + 1)

/-- If nobody else changed anything, the text is what it was made to be. -/
theorem apply_merge_same {base ours : String} {op : Op} (merged : merge base ours base = .ok op) :
    op.apply (.ofString base) = some (.ofString ours) := by
  simp only [merge, ↓reduceIte] at merged
  cases merged
  exact apply_editOf (join_old_compare ..) (join_new_compare ..)

/-- What an edit inserts, one text after the other. -/
def inserted : Op → List Char
  | [] => []
  | .insert text :: op => text.toList ++ inserted op
  | _ :: op => inserted op

theorem inserted_append (one other : Op) : inserted (one ++ other) = inserted one ++ inserted other := by
  induction one with
  | nil => rfl
  | cons step one ih => cases step <;> simp [inserted, ih]

theorem inserted_push (done : Op) (step : Step) : inserted (done.push step).reverse = inserted done.reverse ++ inserted [step] := by
  fun_cases Op.push done step <;> simp [inserted_append, inserted]

theorem inserted_finish (done rest : Op) : inserted (Op.finish done rest) = inserted done.reverse ++ inserted rest := by
  induction rest generalizing done with
  | nil => simp [Op.finish, inserted]
  | cons step rest ih =>
    have := ih (done.push step)
    simp only [Op.finish, List.foldl_cons] at this ⊢
    rw [this, inserted_push, List.append_assoc, ← inserted_append]
    rfl

/-- An edit that is rewritten to follow another one still inserts the same. -/
theorem inserted_transform (left right : Op) : inserted (Op.transform left right).1 = inserted left := by
  have go (left right left' right' : Op) :
      inserted (Op.transform.go left right left' right').1 = inserted left'.reverse ++ inserted left := by
    fun_induction Op.transform.go left right left' right' <;>
      simp_all [inserted, inserted_push, inserted_finish, Op.retainMore, Op.deleteMore] <;> grind [inserted]
  simpa [inserted, Op.transform] using go left right [] []

/-- What an edit inserts is in the text that it makes, in the same order. -/
theorem inserted_sublist {op : Op} {text result : Text} (applied : op.apply text = some result) :
    (inserted op).Sublist result.toString.toList := by
  have go (op : Op) (text result : List Char) (ran : Op.run op text = some result) : (inserted op).Sublist result := by
    induction op generalizing text result with
    | nil => simp [inserted]
    | cons step op ih =>
      cases step with
      | insert added =>
        obtain ⟨rest, after, rfl⟩ := Option.map_eq_some_iff.1 ran
        exact (ih _ _ after).append_left _
      | retain count =>
        simp only [Op.run] at ran
        split at ran
        · obtain ⟨rest, after, rfl⟩ := Option.map_eq_some_iff.1 ran
          exact (ih _ _ after).trans (List.sublist_append_right ..)
        · contradiction
      | delete count =>
        simp only [Op.run] at ran
        split at ran
        · exact ih _ _ ran
        · contradiction
  exact go op _ _ (Op.apply_eq_some.1 applied)

/-- The edit always fits, and what others have written meanwhile stays: all that has to be inserted to make `theirs` out of `base`
is in the result, in the same order. -/
theorem apply_merge {base ours theirs : String} {op : Op} (merged : merge base ours theirs = .ok op) :
    ∃ (others : Op) (both : Text), others.apply (.ofString base) = some (.ofString theirs) ∧
      op.apply (.ofString theirs) = some both ∧ (inserted others).Sublist both.toString.toList := by
  simp only [merge] at merged
  split at merged
  · next same =>
    cases merged
    rw [same]
    have applied := apply_editOf (join_old_compare base ours) (join_new_compare base ours)
    exact ⟨[], _, by simp [Op.apply_eq_some, Op.run], applied, List.nil_sublist _⟩
  · split at merged
    · next rows settled =>
      cases merged
      have isBase : String.join (oldLines rows) = base := by
        rw [oldLines_settle settled, flatMap_partsOf, join_old_compare]
      have theirs := apply_editOf (join_old_compare base theirs) (join_new_compare base theirs)
      obtain ⟨both, forth, back⟩ := Op.transform_converges theirs (apply_editOf isBase rfl)
      have stays := inserted_sublist back
      rw [inserted_transform] at stays
      exact ⟨_, both, theirs, forth, stays⟩
    · contradiction

end Git.Merge
