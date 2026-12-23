import Web.PageText

/-! How places in the text of a page move when it changes, as far as the text tells by itself. -/

namespace Web

/-- Where things in the old version of a text are in the new one. -/
structure Moves where
  /-- Where something starts that started at a place. -/
  start : Nat → Nat
  /-- Where something stops that stopped at a place. If nothing of it is left, that is not behind its start. -/
  stop : Nat → Nat

namespace Moves

/-- How many items two arrays have in common at the start, and how many of the others at the end. -/
def common {α : Type} [BEq α] (old new : Array α) : Nat × Nat :=
  let most := min old.size new.size
  let before := ((List.range most).takeWhile fun index => old[index]? == new[index]?).length
  let after := (List.range (most - before)).takeWhile fun index => old[old.size - 1 - index]? == new[new.size - 1 - index]?
  (before, after.length)

/-- What comes before the first difference stays where it is, and what comes after the last one moves along. Between them, the lines of a
paragraph may only end elsewhere, so there it goes by the letters, and not by spaces and hyphens. -/
def between (old new : String) : Moves :=
  let (old, new) := (old.toList.toArray, new.toList.toArray)
  let (before, after) := common old new
  let along (place : Nat) : Nat := place + new.size - old.size
  let isLetter (c : Char) : Bool := !c.isWhitespace && c != '-' && c != PageText.wordBreak
  let letters (text : Array Char) : Array (Char × Nat) := text.zipIdx.filter (isLetter ·.1)
  let sides : Thunk (Array Nat × Array Nat × Nat × Nat) := .mk fun _ =>
    let (old, new) := (letters old, letters new)
    (old.map (·.2), new.map (·.2), common (old.map (·.1)) (new.map (·.1)))
  let countBefore (place : Nat) : Nat := let old := sides.get.1; (old.findIdx? (place ≤ ·)).getD old.size
  -- The new number of the letter with the number `index`, or that of the one after everything that is gone.
  let next (index : Nat) : Nat :=
    let (old, new, before, after) := sides.get
    if index < before then index else if old.size ≤ index + after then index + new.size - old.size else new.size - after
  { start := fun place =>
      if old.size ≤ place + after then along place
      else if place < before then place
      else min (sides.get.2.1.getD (next (countBefore place)) new.size) (new.size - after)
    stop := fun place =>
      if place ≤ before then place
      else if old.size < place + after then along place
      else
        let (old, new, first, last) := sides.get
        let count := countBefore place
        let kept := if first < count && count + last ≤ old.size then first else next (count - 1) + 1
        max before (if count == 0 || kept == 0 then 0 else new.getD (kept - 1) 0 + 1) }

end Moves

end Web
