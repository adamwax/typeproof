import Collab.Client
import Web.Selection

/-!
Undo that takes back only what this person did. Both stacks interleave their own steps with what other
people did in between, and a step is adjusted for those edits only when it is needed.
-/

namespace Web

open Collab (Draft Manner Op Pending Review Revision Submission Suggestion SuggestionId UserId)

namespace Takeback

/-- The same edit if it brings this back. Whoever edits for good does not have to say that something was nobody's suggestion. What
belongs to no earlier suggestion still does not. -/
def bringing (edit : Submission) (brings : Review) : Submission :=
  { edit with manner := match edit.manner with
    | .edit _ => .edit (if brings.all (· matches .here _ none) then [] else brings)
    | .suggest name areApart old =>
      let brings := if brings.all (· matches .here 0 none) then [] else brings
      .suggest name areApart (if old.head? == some Review.apart then Review.apart :: brings else brings) }

def bringsNothing (edit : Submission) : Bool :=
  match edit.manner with
  | .edit brings | .suggest _ _ brings => brings.isEmpty

/-- Whether people suggest the same in two files. When they have suggested it does not count, because taking an edit back changes that. -/
def isSame (one other : Draft) : Bool := timeless one.review == timeless other.review
where
  still (suggestion : Suggestion) : Suggestion := { suggestion with time := 0 }
  timeless (review : Review) : Review := review.map fun
    | .here count added => .here count (added.map still)
    | .struck words suggestion added => .struck words (still suggestion) (added.map still)

/-- One edit instead of two that are of the same kind and made one after the other in `draft`, and whether it has the same effect. -/
def both (user : UserId) (draft : Thunk Draft) (first second : Submission) : Submission × Bool :=
  if first.op.isEmpty then (second, true) else if second.op.isEmpty then (first, true) else
  let whole := { second with op := first.op.compose second.op }
  if bringsNothing first && bringsNothing second then (whole, true)
  else
    let after := [first, second].foldl (Pending.after user) draft.get
    let whole := bringing whole (after.review.taken (whole.op.invert draft.get.text))
    (whole, isSame (Pending.after user draft.get whole) after)

/-- The same edit as one for each of its places, the last place first. What a suggestion strikes out stands before everything that it
adds there, so the last place still finds it if nothing before that has changed yet. -/
def places (edit : Submission) : List Submission :=
  let changes := (Change.ofOp edit.op).toList
  let (brings, manner) : Review × (Nat → Review → Manner) := match edit.manner with
    | .edit brings => (brings, fun _ => .edit)
    | .suggest name areApart brings =>
      let isAlone := !areApart || brings.head? == some Review.apart
      (brings.filter (· != Review.apart), fun index brings =>
        .suggest (if areApart then s!"{name}-{index}" else name) false (if isAlone then Review.apart :: brings else brings))
  let brings : List Review := if brings.isEmpty then changes.map fun _ => [] else
    brings.foldr (init := [[]]) fun part all => match part, all with
      | .here 0 none, _ => [] :: all
      | _, place :: rest => (part :: place) :: rest
      | _, [] => [[part]]
  if brings.length != changes.length then [edit]
  else ((changes.zip brings).zipIdx.map fun ((change, brings), index) =>
    { op := Change.toOp #[change], manner := manner index brings }).reverse

/-- How many places an edit has at most if each of them is taken back on its own. The server answers one edit after the other. -/
def mostPlaces : Nat := 20

end Takeback

/-- What someone decides about suggestions. -/
structure Decision where
  which : List SuggestionId
  isAccepted : Bool
deriving BEq, Repr, Inhabited

inductive Past where
  /-- Making this `edit` takes back another one, and brings `selections` back. Steps of the same `bundle` are one for the person. -/
  | mine (edit : Submission) (selections : Selections) (bundle : Option Nat := none)
  /-- The person has accepted or rejected suggestions, with these `selections`. The server does that, with an edit that makes this
  `revision`, once it is known. -/
  | decided (decision : Decision) (selections : Selections) (revision : Option Revision)
  /-- Someone else's edits of this `text`, made after everything below in the stack. `reopens` says whether one of them takes back a
  decision about suggestions. That puts words in again that another one can have deleted. -/
  | others (op : Op) (text : Buffer) (reopens : Bool)
deriving Inhabited

/-- What an edit does, which decides whether the next one joins it as a single step. -/
inductive EditKind where
  | type
  | erase
  | eraseForward
  | whole
deriving BEq, DecidableEq, Repr, Inhabited

structure History where
  undo : List Past := []
  redo : List Past := []
  /-- The kind of the last step, while the next edit may still join it. -/
  open_ : Option EditKind := none
deriving Inhabited

namespace History

/-- How many steps can be taken back. -/
def limit : Nat := 1000

def pushOthers (op : Op) (text : Buffer) (reopens : Bool) : List Past → List Past
  | [] => []
  | .others before old hasReopened :: rest => .others (before.compose op) old (hasReopened || reopens) :: rest
  | stack => .others op text reopens :: stack

/-- Records someone else's edit of this text. -/
def follow (history : History) (op : Op) (text : Buffer) (reopens : Bool) : History :=
  { history with undo := pushOthers op text reopens history.undo, redo := pushOthers op text reopens history.redo }

/-- The latest step, adjusted for what others did since, and the stack below it. -/
def pop : List Past → Option (Past × List Past)
  | .others others text reopens :: step :: rest =>
    let others := if reopens then others.spare text.slice else others
    match step with
    | .mine edit selections bundle =>
      let (op, others) := edit.op.transform others
      let before := (text.apply edit.op).getD text
      some (.mine { edit with op } (selections.follow others) bundle, pushOthers others before reopens rest)
    | .decided decision selections revision =>
      some (.decided decision (selections.follow others) revision, pushOthers others text reopens rest)
    | .others .. => none
  | [] | [.others ..] => none
  | step :: rest => some (step, rest)

/-- What takes back an edit with these `selections` before it. Several edits are a bundle, which gets this `number` if it has none. -/
def steps (back : List Submission) (selections : Selections) (bundle : Option Nat) (number : Nat) : List Past :=
  back.map (.mine · selections (if back.length > 1 then some (bundle.getD number) else bundle))

/-- Records an edit that these ones take `back`, with the `selections` from before it. If it belongs to the step before it, `join?` makes
one edit of what takes back both, and says whether that is as good. If it is not, both are a bundle, which gets this `number`. -/
def record (history : History) (back : List Submission) (selections : Selections) (kind : EditKind) (number : Nat)
    (join? : Option (Submission → Submission → Submission × Bool)) : History :=
  let undo := match join?, pop history.undo with
    | some join, some (.mine last before bundle, rest) =>
      let joined? := match back with
        | [inverse] => some (join inverse last)
        | _ => none
      match joined? with
      | some (whole, true) => .mine whole before bundle :: rest
      | _ =>
        let bundle := some (bundle.getD number)
        steps back selections bundle number ++ .mine last before bundle :: rest
    | _, _ => steps back selections none number ++ history.undo.take limit
  { undo, redo := [], open_ := if kind == .whole then none else some kind }

/-- The latest step, as it was made. -/
def latest? (steps : List Past) : Option Past := steps.find? (!· matches .others ..)

/-- The bundle that the latest step belongs to. -/
def bundle? (steps : List Past) : Option Nat :=
  match latest? steps with
  | some (.mine _ _ bundle) => bundle
  | _ => none

/-- The name of the last step, if that was a suggestion. -/
def suggestion? (history : History) : Option String :=
  match latest? history.undo with
  | some (.mine { manner := .suggest name .., .. } ..) => some name
  | _ => none

/-- Whether an edit of this kind belongs to the step before it. What somebody `suggests` does not belong to what they have written for
good. -/
def canJoin (history : History) (kind : EditKind) (suggests : Bool) : Bool :=
  kind != .whole && history.open_ == some kind && history.suggestion?.isSome == suggests

/-- Makes the next edit start a step of its own. -/
def close (history : History) : History :=
  { history with open_ := none }

/-- Records what the person decides, before the server has heard of it. -/
def decide (history : History) (decision : Decision) (selections : Selections) : History :=
  { undo := .decided decision selections none :: history.undo.take limit }

/-- Notes which revision the server has made with what the person has decided. -/
def note (history : History) (decision : Decision) (revision : Revision) : History :=
  let isIt : Past → Bool
    | .decided other _ none => other == decision
    | _ => false
  match history.undo.reverse.span (!isIt ·) with
  | (older, .decided decision selections _ :: newer) =>
    { history with undo := (older ++ .decided decision selections (some revision) :: newer).reverse }
  | _ => history

/-- The steps without those that nobody can take any more. -/
private def without (isGone : Past → Bool) (steps : List Past) : List Past :=
  steps.foldr (init := []) fun
    | .others op text reopens, older => pushOthers op text reopens older
    | step, older => if isGone step then older else step :: older

/-- Forgets a decision that the server has not carried out. -/
def giveUp (history : History) (decision : Decision) : History :=
  { history with undo := without (fun | .decided other _ none => other == decision | _ => false) history.undo }

/-- Forgets everything that the person has decided. What became of it stays, as if somebody else had done that. -/
def forgetDecisions (history : History) : History :=
  let without := without (· matches .decided ..)
  { history with undo := without history.undo, redo := without history.redo }

end History

end Web
