import Collab.Review
import Web.Buffer
import Web.Diff
import Web.Suggested

/-! What people suggest in a file, one suggestion after the other, as the page lists it and puts it into words. -/

namespace Web

open Collab

/-- Words that somebody suggests to add or to delete, as a part of a suggestion. -/
structure Piece where
  isAdded : Bool
  /-- Where it is in the text. -/
  start : Nat
  stop : Nat
  /-- The words, if they are struck out and so not in the text. -/
  struck : Option String := none
deriving Repr, Inhabited

namespace Piece

/-- How many characters are shown of a piece. -/
def most : Nat := 300

/-- Its words, as far as they are shown. -/
def words (piece : Piece) (text : Buffer) : String :=
  let { start, stop, struck, .. } := piece
  let words := (struck.map fun words => (words.take (most + 1)).copy).getD (text.slice start (min stop (start + most + 1)))
  if most < words.length then (words.take most).copy ++ "…" else words

end Piece

/-- Everything in a file that belongs to one suggestion. -/
structure Proposal where
  id : SuggestionId
  /-- When its author last changed it, or 0 as long as the server has not confirmed it. -/
  time : Time
  /-- There is at least one. -/
  pieces : Array Piece
deriving Repr, Inhabited

namespace Proposal

/-- The minute that a time is in. Whoever goes on typing changes a suggestion with every letter. -/
def minuteOf (time : Time) : Time := time / 60000 * 60000

private def piecesOf (position : Nat) : Part → List (Suggestion × Piece)
  | .here count added => added.toList.map (·, { isAdded := true, start := position, stop := position + count })
  | .struck words suggestion added =>
    let piece : Piece := { isAdded := false, start := position, stop := position, struck := words }
    (suggestion, piece) :: added.toList.map (·, { piece with isAdded := true })

/-- The suggestions in a review that are `wanted`, in the order of the text. -/
def ofReview (review : Review) (wanted : SuggestionId → Bool := fun _ => true) : Array Proposal :=
  (review.foldl (init := ((#[] : Array Proposal), (∅ : Std.HashMap SuggestionId Nat), 0)) fun (all, places, position) part =>
    let (all, places) := (piecesOf position part).foldl (init := (all, places)) fun (all, places) ({ id, time }, piece) =>
      if !wanted id then (all, places)
      else match places[id]? with
        | some index =>
          let add (proposal : Proposal) : Proposal :=
            { proposal with time := max proposal.time time, pieces := proposal.pieces.push piece }
          (all.modify index add, places)
        | none => (all.push { id, time, pieces := #[piece] }, places.insert id all.size)
    (all, places, position + part.length)).1

/-- The minutes in which the suggestions in a review were last changed, as far as the server has said. -/
def minutesIn (review : Review) : List Time :=
  (review.foldl (init := (∅ : Std.HashSet Time)) fun minutes part =>
    part.suggestions.foldl (init := minutes) fun minutes { time, .. } =>
      if time = 0 then minutes else minutes.insert (minuteOf time)).toList

/-- How many suggestions there are in a review. -/
def countIn (review : Review) : Nat :=
  (review.foldl (init := (∅ : Std.HashSet SuggestionId)) fun ids part =>
    part.suggestions.foldl (init := ids) fun ids { id, .. } => ids.insert id).size

/-- Where it starts in the text. -/
def start (proposal : Proposal) : Nat := (proposal.pieces[0]?.map (·.start)).getD 0

/-- How many places of a suggestion are shown. -/
def mostPieces : Nat := 12

/-- The words of a suggestion, with the text between them if that is short. -/
def excerpt (proposal : Proposal) (text : Buffer) : Array (Fate × String) :=
  let { pieces, .. } := proposal
  let add (out : Array (Fate × String)) (fate : Fate) (words : String) : Array (Fate × String) :=
    match out.back? with
    | some (last, before) => if last == fate then out.pop.push (fate, before ++ words) else out.push (fate, words)
    | none => out.push (fate, words)
  let (out, _) := (pieces.extract 0 mostPieces).foldl (init := (#[], proposal.start)) fun (out, passed) piece =>
    let between := text.slice passed (min piece.start (passed + 41))
    let out := if piece.start ≤ passed then out
      else out.push (.kept, if between.length ≤ 40 && !between.contains '\n' then between else " … ")
    (add out (if piece.isAdded then .added else .gone) (piece.words text), piece.stop)
  if mostPieces < pieces.size then out.push (.kept, " …") else out

/-- Words in quotation marks, or a name for them if nobody could see them there. -/
private def quoted (words : String) : String :=
  let count := words.length
  if words.all (· == '\n') then if count = 1 then "a line break" else s!"{count} line breaks"
  else if words.all Char.isWhitespace then if count = 1 then "a space" else s!"{count} spaces"
  else
    let words := " ".intercalate ((words.splitToList Char.isWhitespace).filter (!·.isEmpty))
    if 60 < words.length then s!"“{(words.take 60).copy}…”" else s!"“{words}”"

/-- What somebody suggests, in a sentence for `user`. -/
def sentence (proposal : Proposal) (text : Buffer) (user : UserId) : String :=
  let excerpt := proposal.excerpt text
  let said (fate : Fate) : Option String :=
    let words := (excerpt.filter (·.1 == fate)).toList.map (·.2)
    if words.isEmpty then none else some (quoted ("…".intercalate words))
  let { author, .. } := proposal.id
  let who := if author == user then "You suggest" else s!"{author} suggests"
  match said .added, said .gone with
  | some added, some gone => s!"{who} {added} instead of {gone}"
  | some added, none => s!"{who} adding {added}"
  | none, some gone => s!"{who} deleting {gone}"
  | none, none => who

end Proposal

end Web
