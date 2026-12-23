import Collab.Message

/-! Which colour each member of a project has. As long as there are enough, everybody has another one. -/

namespace Collab

/-- How many colours there are to tell people apart. -/
def colourCount : Nat := 8

/-- The colour that somebody has if nobody else needs it. -/
def firstColour (user : UserId) : Nat :=
  user.foldl (fun sum c => (sum * 31 + c.toNat) % 1000003) 7 % colourCount

/-- All colours, in an order in which each one looks very different from the next. -/
def colourRow : List Nat := [0, 2, 3, 7, 1, 6, 4, 5]

/-- Somebody's first colour, or the next one in the row that is not `taken`. -/
def freeColour (user : UserId) (taken : List Nat) : Nat :=
  let first := firstColour user
  ((colourRow.dropWhile (· != first) ++ colourRow.takeWhile (· != first)).find? (!taken.contains ·)).getD first

/-- The colours of the members of a project, who are in the order in which they have joined. Once every colour is taken, all are there
again for the next ones. -/
def coloursOf (members : List UserId) (taken : List Nat := []) : List (UserId × Nat) :=
  match members with
  | [] => []
  | user :: members =>
    let taken := if taken.length < colourCount then taken else []
    let colour := freeColour user taken
    (user, colour) :: coloursOf members (colour :: taken)

/-- Nobody gets the colour of somebody else as long as there is another one. -/
theorem freeColour_not_mem (user : UserId) (taken : List Nat) (enough : taken.length < colourCount) :
    freeColour user taken ∉ taken := by
  simp only [freeColour]
  generalize firstColour user = first
  cases found : (colourRow.dropWhile (· != first) ++ colourRow.takeWhile (· != first)).find? (!taken.contains ·) with
  | some colour => simpa using List.find?_some found
  | none =>
    have all : List.range colourCount ⊆ taken := by
      intro colour inside
      have inRow : ∀ colour ∈ List.range colourCount, colour ∈ colourRow := by decide
      have reached := inRow colour inside
      rw [← List.takeWhile_append_dropWhile (p := (· != first)) (l := colourRow), List.mem_append, Or.comm,
        ← List.mem_append] at reached
      simpa using List.find?_eq_none.mp found colour reached
    have := List.nodup_range.length_le_of_subset all
    simp only [List.length_range] at this
    omega

theorem coloursOf_not_mem (members : List UserId) (taken : List Nat) (enough : taken.length + members.length ≤ colourCount) :
    ∀ colour ∈ (coloursOf members taken).map (·.2), colour ∉ taken := by
  induction members generalizing taken with
  | nil => simp [coloursOf]
  | cons user members ih =>
    simp only [List.length_cons] at enough
    have here : taken.length < colourCount := by omega
    simp only [coloursOf, here, ↓reduceIte, List.map_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨freeColour_not_mem user taken here, fun colour inside => ?_⟩
    have := ih (freeColour user taken :: taken) (by simp; omega) colour inside
    simp at this
    exact this.2

/-- As long as there are enough colours, no two members have the same one. -/
theorem coloursOf_nodup (members : List UserId) (taken : List Nat) (enough : taken.length + members.length ≤ colourCount) :
    ((coloursOf members taken).map (·.2)).Nodup := by
  induction members generalizing taken with
  | nil => simp [coloursOf]
  | cons user members ih =>
    simp only [List.length_cons] at enough
    have here : taken.length < colourCount := by omega
    simp only [coloursOf, here, ↓reduceIte, List.map_cons, List.nodup_cons]
    have rest : (freeColour user taken :: taken).length + members.length ≤ colourCount := by simp; omega
    exact ⟨fun twice => coloursOf_not_mem members _ rest _ twice (by simp), ih _ rest⟩

end Collab
