import Collab.Document
import Tests.Collab.Random

/-! Whoever takes back what they have just done, whatever that is, has exactly the file from before again. -/

namespace CollabTests.Takeback

open Collab

/-- The same without times. Those are from when somebody last touched a suggestion, and taking something back does so. -/
def timeless (review : Review) : Review :=
  let still (suggestion : Suggestion) : Suggestion := { suggestion with time := 0 }
  review.map fun
    | .here count added => .here count (added.map still)
    | .struck words suggestion added => .struck words (still suggestion) (added.map still)

def isSame (one other : Draft) : Bool := one.text == other.text && timeless one.review == timeless other.review

/-- Somebody edits a file or suggests something in it, right after everything else. -/
def submit (doc : Document) (user : UserId) (op : Op) (manner : Manner) : Document :=
  (doc.submit { author := user, session := user, time := doc.revision } doc.revision op (.made manner)).1

/-- Accepts suggestions or rejects them. -/
def decide (doc : Document) (isAccepted : Bool) (which : List SuggestionId) : Document :=
  let time := doc.revision
  (if isAccepted then doc.acceptSuggestions "ada" time which else doc.rejectSuggestions "ada" time which).1

def reopen (doc : Document) (revision : Revision) : Document := (doc.reopen "ada" doc.revision revision).1

def randomEdit (doc : Document) (number : Nat) : Gen (UserId × Op × Manner) := do
  let op := Op.finish [] (← randomOp doc.text.length)
  let areApart ← onceIn 4
  let manner := if ← onceIn 3 then .edit [] else .suggest s!"{number}" areApart []
  return (← pick #["ada", "ben"], op, manner)

/-- What takes an edit of a file back. -/
def inverse (before : Draft) (op : Op) (manner : Manner) : Op × Manner :=
  let brings := before.review.taken op
  (op.invert before.text, match manner with
    | .edit _ => .edit brings
    | .suggest name areApart _ => .suggest name areApart brings)

/-- A file in which two people have suggested something. -/
def randomFile (steps : Nat) : Gen Document := do
  let mut doc := Document.ofText (.ofString (← randomText 12))
  for number in [0:steps] do
    if ← onceIn 6 then doc := decide doc (← onceIn 2) (← doc.draft.review.ids.filterM fun _ => onceIn 2)
    else
      let (user, op, manner) ← randomEdit doc number
      doc := submit doc user op manner
  return doc

/-- Takes an edit back, and makes it again. -/
def checkEdit (doc : Document) (user : UserId) (op : Op) (manner : Manner) : Except String Unit := do
  let done := submit doc user op manner
  let (back, brings) := inverse doc.draft op manner
  let undone := submit done user back brings
  unless isSame undone.draft doc.draft do
    throw s!"an edit taken back\n  {repr op} {repr manner}\n  before {repr doc.draft}\n  after {repr done.draft}\n  back {repr undone.draft}"
  let (again, brings) := inverse done.draft back brings
  let redone := submit undone user again brings
  unless isSame redone.draft done.draft do
    throw s!"an edit made again\n  {repr op} {repr manner}\n  before {repr doc.draft}\n  after {repr done.draft}\n  again {repr redone.draft}"

/-- Somebody decides about suggestions, edits the file, and takes back both. -/
def checkDecision (doc : Document) (isAccepted : Bool) (which : List SuggestionId) (user : UserId) (op : Op) (manner : Manner) :
    Except String Unit := do
  let decided := decide doc isAccepted which
  if decided.revision = doc.revision then return
  let op := if (op.apply decided.text).isSome then op else []
  let done := submit decided user op manner
  let (back, brings) := inverse decided.draft op manner
  let undone := reopen (submit done user back brings) decided.revision
  unless isSame undone.draft doc.draft do
    throw s!"a decision taken back\n  {repr which} {isAccepted} {repr op}\n  before {repr doc.draft}\n  decided {repr decided.draft}\n  back {repr undone.draft}"

/-- What somebody else has done elsewhere in the file meanwhile stays. -/
def checkOthers (doc : Document) (isAccepted : Bool) (which : List SuggestionId) (manner : Manner) : Except String Unit := do
  let doc := submit doc "cat" [.retain doc.text.length, .insert "===="] (.edit [])
  let elsewhere (doc : Document) : Document :=
    let start := ((doc.text.toString.splitOn "====").headD "").length
    submit doc "cat" [.retain (start + 1), .insert "and", .delete 1] manner
  let decided := decide doc isAccepted which
  if decided.revision = doc.revision then return
  let undone := reopen (elsewhere decided) decided.revision
  unless isSame undone.draft (elsewhere doc).draft do
    throw s!"a decision taken back after an edit elsewhere\n  {repr which} {isAccepted}\n  before {repr doc.draft}\n  decided {repr decided.draft}\n  back {repr undone.draft}"

/-- An edit that spares what it would only put back does the same as before, and leaves nothing of that kind. -/
def checkSpare (text : Text) (op : Op) : Except String Unit := do
  let spared := op.spare fun start stop => ((text.split start).2.split (stop - start)).1.toString
  unless spared.apply text = op.apply text do throw s!"{repr spared} does something else than {repr op}"
  unless (op.compose (op.invert text)).spare (fun start stop => ((text.split start).2.split (stop - start)).1.toString) |>.isNothing do
    throw s!"{repr op} and its inverse do something"

def check (runs : Nat) : IO Bool := do
  for run in [0:runs] do
    let outcome : Except String Unit := Id.run <| StateT.run' (s := mkStdGen run) do
      let doc ← randomFile (← below 5)
      let (user, op, manner) ← randomEdit doc 9
      let which ← doc.draft.review.ids.filterM fun _ => onceIn 2
      let isAccepted ← onceIn 2
      return do
        checkEdit doc user op manner
        checkDecision doc isAccepted which user op manner
        checkOthers doc isAccepted which manner
        checkSpare doc.text op
    if let .error problem := outcome then
      IO.eprintln s!"FAILED {problem}\n  in run {run}"
      return false
  IO.println s!"taking back: {runs} files were what they had been"
  return true

end CollabTests.Takeback
