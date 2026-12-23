import Std.Data.HashMap
import Web.Finder
import Web.Passage

/-! Looking for words in a PDF, one page after another. -/

namespace Web

namespace Question

/-- What a character counts as when it is compared with others. -/
def heard (question : Question) (c : Char) : List Char :=
  let letters := Letters.spelled c
  if question.matchCase then letters else letters.map Letters.small

/-- What to look for, with one space for every gap. -/
def wanted (question : Question) : List Char :=
  (question.query.toList.flatMap question.heard).foldr (init := []) fun c rest =>
    if c == ' ' && rest.head? == some ' ' then rest else c :: rest

/-- What is left to look for after a character of the text, if that fits. -/
def rest? (question : Question) (wanted : List Char) (c : Char) : Option (List Char) :=
  (question.heard c).foldlM (init := wanted) fun wanted letter =>
    match wanted with
    | [] => some []
    | first :: rest => if first == letter then some rest else none

/-- How many characters at the start of a text are what is wanted, and which one comes after them. Any gap is as good as a
space, and nobody knows whether a hyphen at the end of a line belongs to the word. -/
def extent? (question : Question) : (wanted text : List Char) → (count : Nat) → (isGap : Bool) → Option (Nat × Option Char)
  | [], text, count, _ => some (count, text.head?)
  | _, [], _, _ => none
  | wanted, '-' :: '\u200B' :: text, count, _ =>
    question.extent? (if wanted.head? == some '-' then wanted.tail else wanted) text (count + 2) false
  | wanted, c :: text, count, isGap =>
    if isGap && c.isWhitespace then question.extent? wanted text (count + 1) true
    else do question.extent? (← question.rest? wanted c) text (count + 1) c.isWhitespace

/-- Where in the text of a page the question stands, as pairs of positions in order, without overlaps. -/
def places (question : Question) (text : String) : Array (Nat × Nat) :=
  let wanted := question.wanted
  let isWordly (c : Option Char) : Bool := c.any PageText.isWordly
  let count? (before c : Char) (text : List Char) : Option Nat := do
    let _ ← question.rest? wanted c
    guard !(question.heard c).isEmpty
    let (count, after) ← question.extent? wanted (c :: text) 0 false
    guard (!question.wholeWord || !(isWordly before && isWordly c) && !(isWordly wanted.getLast? && isWordly after))
    return count
  let rec go (before : Char) (position covered : Nat) (found : Array (Nat × Nat)) : List Char → Array (Nat × Nat)
    | [] => found
    | c :: text =>
      if covered > 0 then go c (position + 1) (covered - 1) found text
      else match count? before c text with
        | some count => go c (position + 1) (count - 1) (found.push (position, position + count)) text
        | none => go c (position + 1) 0 found text
  if wanted.isEmpty then #[] else go ' ' 0 0 #[] text.toList

end Question

/-- Which match to go to. -/
structure Aim where
  /-- It is the first one from here on, or the last one before. -/
  place : TextSpot
  isBackwards : Bool := false
  /-- Whether to bring it into view. -/
  isShown : Bool := true
deriving BEq, Repr, Inhabited

structure Search extends Question where
  /-- The matches on each page that has been looked through, as pairs of positions. -/
  found : Std.HashMap Nat (Array (Nat × Nat)) := {}
  /-- The page of the chosen match, and its index among those there. -/
  chosen : Option (Nat × Nat) := none
  /-- The match to choose as soon as the pages on the way to it have been looked through. -/
  aim : Option Aim := none
  /-- Where to go on from: the chosen match, or where the pointer was pressed since. -/
  place : TextSpot := default
  /-- Whether the keyboard belongs to the field for the question. -/
  isFocused : Bool := false
deriving Inhabited

namespace Search

inductive Msg where
  | open_
  | close
  | ask (change : Question.Change)
  | next
  | previous
  | focused (isOn : Bool)
deriving Repr, Inhabited

/-- Starts over from the same place. -/
def restart (search : Search) (isShown : Bool := true) : Search :=
  { search with found := {}, chosen := none, aim := some { place := search.place, isShown } }

/-- Where the chosen match starts and stops on its page. -/
def range? (search : Search) : Option (Nat × Nat × Nat) := do
  let (page, index) ← search.chosen
  return (page, ← (← search.found[page]?)[index]?)

/-- Aims at the next match, or at the one before. -/
def goOn (search : Search) (isBackwards : Bool) : Search :=
  let { page, position } := search.place
  let isChosen := search.range?.any fun (page', start, _) => page' == page && start == position
  let place := { page, position := if isChosen && !isBackwards then position + 1 else position }
  { search with aim := some { place, isBackwards } }

/-- The pages in the order in which a search comes to them, from the one that it starts on around to the one before. -/
def order (pageCount : Nat) (aim : Aim) : List Nat :=
  let first := min aim.place.page (pageCount - 1)
  (List.range pageCount).map fun step => (if aim.isBackwards then first + pageCount - step else first + step) % pageCount

/-- The page to look through next. -/
def nextPage? (search : Search) (pageCount : Nat) : Option Nat := do
  guard !search.wanted.isEmpty
  (order pageCount (search.aim.getD { place := search.place })).find? (!search.found.contains ·)

/-- Chooses the match that the search aims at, unless a page on the way to it has not been looked through. -/
def settle (search : Search) (pageCount : Nat) : Search :=
  match search.aim with
  | none => search
  | some aim =>
    let { place, isBackwards, .. } := aim
    let isAhead (position : Nat) : Bool := if isBackwards then position < place.position else place.position ≤ position
    let isAny (_ : Nat) : Bool := true
    let rec go : List (Nat × (Nat → Bool)) → Search
      | [] => { search with aim := none, chosen := none }
      | (page, fits) :: rest =>
        match search.found[page]? with
        | none => search
        | some places =>
          let count := places.countP (fits ·.1)
          if count == 0 then go rest
          else
            let index := if isBackwards then count - 1 else places.size - count
            { search with aim := none, chosen := some (page, index), place := { page, position := (places.getD index default).1 } }
    match order pageCount aim with
    | [] => { search with aim := none, chosen := none }
    | first :: others =>
      -- Of the page where it starts, the part behind it comes last.
      go ((first, isAhead) :: others.map (·, isAny) ++ [(first, isAny)])

/-- Goes on from where the same text is now that something has moved on a page. -/
def follow (search : Search) (page : Nat) (moves : Moves) : Search :=
  let move (spot : TextSpot) : TextSpot := if spot.page == page then { spot with position := moves.start spot.position } else spot
  { search with place := move search.place, aim := search.aim.map fun (aim : Aim) => { aim with place := move aim.place } }

/-- Looks through a page again that has changed. If the chosen match is gone, the next one there takes its place. -/
def renew (search : Search) (page : Nat) (text : String) (moves : Moves) : Search :=
  let places := search.places text
  let after := { search.follow page moves with found := search.found.insert page places }
  match search.range? with
  | none => after
  | some (chosen, start, _) =>
    if chosen != page then after
    else match (places.findIdx? fun (next, _) => moves.start start ≤ next).or (if places.isEmpty then none else some (places.size - 1)) with
      | some index => { after with chosen := some (page, index) }
      | none => { after with chosen := none, aim := some { place := after.place, isShown := false } }

/-- Which match is chosen out of how many, in words. -/
def summary (search : Search) (pageCount : Nat) : String :=
  let count (isCounted : Nat → Bool) : Nat :=
    search.found.fold (init := 0) fun sum page places => if isCounted page then sum + places.size else sum
  let total := count fun _ => true
  if search.wanted.isEmpty then ""
  else if search.found.size < pageCount then if total == 0 then "Searching…" else s!"{total}…"
  else match search.chosen with
    | none => "No matches"
    | some (page, index) => s!"{count (· < page) + index + 1} of {total}"

end Search

end Web
