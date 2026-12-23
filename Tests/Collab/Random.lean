import Collab.Review

namespace CollabTests

open Collab

/-- Every random choice follows from a seed, so a failing run can be repeated. -/
abbrev Gen := StateM StdGen

/-- A number below `bound`, or zero if there is none. -/
def below (bound : Nat) : Gen Nat :=
  modifyGet fun gen => randNat gen 0 (bound - 1)

def pick {α : Type} [Inhabited α] (choices : Array α) : Gen α :=
  return choices[← below choices.size]!

/-- Whether something happens that happens once in so many times. -/
def onceIn (times : Nat) : Gen Bool := return (← below times) = 0

def randomText (limit : Nat) : Gen String := do
  let mut text := ""
  for _ in [0:← below (limit + 1)] do
    text := text.push (← pick #['a', 'b', ' ', '\n', '\\', '{', '}', 'é', '漢', '🙂'])
  return text

/-- An op that fits a text of the given length. -/
def randomOp (length : Nat) : Gen Op := do
  let mut op : Op := []
  let mut rest := length
  for _ in [0:1 + (← below 4)] do
    match ← below 3 with
    | 0 =>
      let count ← below (rest + 1)
      op := .retain count :: op
      rest := rest - count
    | 1 => op := .insert (← randomText 4) :: op
    | _ =>
      let count ← below (min rest 5 + 1)
      op := .delete count :: op
      rest := rest - count
  return op.reverse

def randomSuggestion : Gen Suggestion :=
  return { id := { author := s!"user{← below 3}", name := s!"{← below 4}" }, time := ← below 3 }

/-- What people suggest about a text of the given length. -/
def randomReview (length : Nat) : Gen Review := do
  let mut review : Review := []
  let mut rest := length
  for _ in [0:← below 4] do
    let added ← if ← onceIn 2 then pure none else some <$> randomSuggestion
    if ← onceIn 3 then review := .struck (← randomText 3) (← randomSuggestion) added :: review
    else
      let count ← below (rest + 1)
      review := .here count added :: review
      rest := rest - count
  return review.reverse

/-- An edit that fits a text of the given length, of every kind that there is. -/
def randomSubmission (length : Nat) : Gen Submission := do
  let op ← randomOp length
  let come := op.foldl (init := 0) fun come step => match step with | .insert text => come + text.length | _ => come
  let brings ← if ← onceIn 4 then randomReview come else pure []
  if ← onceIn 2 then return { op, manner := .edit brings }
  else return { op, manner := .suggest s!"{← below 4}" (← onceIn 2) brings }

end CollabTests
