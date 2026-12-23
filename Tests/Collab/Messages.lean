import Collab.Codec
import Tests.Collab.Random

/-! The binary format of every kind of message. -/

namespace CollabTests

open Collab

def randomString : Gen String := randomText 12

def randomNat : Gen Nat := do
  below (← pick #[3, 300, 2 ^ 40, 2 ^ 200])

def randomList {α : Type} (item : Gen α) : Gen (List α) := do
  let mut items := []
  for _ in [0:← below 5] do
    items := (← item) :: items
  return items

def randomOption {α : Type} (item : Gen α) : Gen (Option α) := do
  if (← below 2) = 0 then return none else return some (← item)

def randomNode : Gen Node :=
  return {
    parent := ← randomOption randomString
    name := ← randomString
    kind := ← pick #[.file, .folder] }

def randomChange : Gen TreeChange := do
  match ← below 5 with
  | 0 => return .create (← randomString) (← randomNode)
  | 1 => return .rename (← randomString) (← randomString)
  | 2 => return .move (← randomString) (← randomOption randomString)
  | 3 => return .replace (← randomString) (← randomString)
  | _ => return .delete (← randomString)

def randomVersion : Gen Version :=
  return { revision := ← randomNat, authors := ← randomList randomString, time := ← randomNat }

def randomCount : Gen WordCount :=
  return {
    text := ← randomNat, abstract := ← randomNat, headings := ← randomNat, captions := ← randomNat
    footnotes := ← randomNat, tables := ← randomNat }

def randomIndex : Gen FileIndex :=
  return {
    labels := ← randomList (return {
      name := ← randomString, kind := ← randomString, title := ← randomString, line := ← randomNat })
    publications := ← randomList (return {
      key := ← randomString, author := ← randomString, title := ← randomString, year := ← randomString })
    commands := ← randomList randomString
    uses := ← randomList (return (← randomString, ← randomNat))
    meanings := ← randomList (return {
      name := ← randomString, parameters := ← randomNat, default := ← randomOption randomString, body := ← randomString })
    words := ← randomCount
    program := ← randomOption randomString
    language := ← randomOption randomString
    mainLanguage := ← randomOption randomString
    reads := ← randomList (return (← randomString, ← randomOption randomString)) }

def randomSpan : Gen Span := return { start := ← randomNat, stop := ← randomNat }

def randomMark : Gen Mark := return { span := ← randomSpan, isGone := (← below 2) = 0 }

def randomComment : Gen Comment :=
  return {
    doc := ← randomString, words := ← randomString
    remarks := ← randomList (return {
      id := ← randomString, author := ← randomString, time := ← randomNat, text := ← randomString
      revised := ← randomOption randomNat })
    done := ← randomOption (return (← randomString, ← randomNat)) }

def randomDeed : Gen Deed := do
  match ← below 5 with
  | 0 => return .start (← randomString) (← randomNat) (← randomSpan) (← randomString)
  | 1 => return .answer (← randomString)
  | 2 => return .revise (← randomString) (← randomString)
  | 3 => return .withdraw (← randomString)
  | _ => return .settle ((← below 2) = 0)

def randomId : Gen SuggestionId := return { author := ← randomString, name := ← randomString }

def randomEffect : Gen Effect := do
  match ← below 6 with
  | 0 => return .made (← randomSubmission 50).manner
  | 1 => return .merged
  | 2 => return .accepted (← randomList randomId)
  | 3 => return .rejected (← randomList randomId)
  | 4 => return .reopened (← randomReview 50)
  | _ => return .restored (← randomReview 50)

def randomClientMessage : Gen ClientMessage := do
  match ← below 23 with
  | 0 => return .join (← randomString)
  | 1 => return .openDoc (← randomString)
  | 2 => return .submit (← randomString) (← randomNat) (← randomSubmission 1000)
  | 3 => return .place (← randomOption randomString) (← randomOption (return (← randomNat, ← randomNat)))
  | 4 => return .compile (← randomString) (← randomOption (return (← randomNat) - (← randomNat)))
  | 5 => return .changeTree (← randomChange)
  | 6 => return .readHistory (← randomString)
  | 7 => return .readRevision (← randomString) (← randomNat)
  | 8 => return .restore (← randomString) (← randomNat)
  | 9 =>
    return .resume (← randomString) (← randomString) (← randomNat) (.ofNat (← randomNat)) (← randomOption (randomSubmission 50))
  | 10 => return .setRoot (← randomString)
  | 11 => return .ping
  | 12 => return .readIndex (← randomList (return (← randomString, ← randomNat)))
  | 13 => return .stop
  | 14 => return .readChanges (← randomString) (← randomNat)
  | 15 => return .follow (← randomOption randomString) (← randomOption (return (← randomNat) - (← randomNat)))
  | 16 => return .checkWords (← randomString) (← randomList randomString)
  | 17 => return .suggestWords (← randomString) (← randomString)
  | 18 => return .learnWord (← randomString) ((← below 2) = 0)
  | 19 => return .comment (← randomString) (← randomString) (← randomDeed)
  | 20 => return .accept (← randomString) (← randomList randomId)
  | 21 => return .reject (← randomString) (← randomList randomId)
  | _ => return .reopen (← randomString) (← randomNat)

def randomServerMessage : Gen ServerMessage := do
  match ← below 36 with
  | 0 => return .joined (← randomString) (← randomList (return (← randomString, ← randomString)))
  | 1 => return .snapshot (← randomString) (← randomNat) (← randomText 500) (← randomReview 500)
  | 2 => return .accepted (← randomString) (← randomNat) (← randomString) (← randomNat)
  | 3 =>
    let stamp := { author := ← randomString, time := ← randomNat, effect := ← randomEffect }
    return .remote (← randomString) (← randomNat) (← randomOp 1000) stamp
  | 4 => return .cursor (← randomString) (← randomString) (← randomNat)
  | 5 => return .compiled ((← below 2) = 0) (← randomText 100) (← randomOption randomString)
  | 6 => return .failed (← randomString)
  | 7 => return .tree (← randomList (return (← randomString, ← randomNode)))
  | 8 => return .treeChanged (← randomString) (← randomChange)
  | 9 => return .history (← randomString) (← randomList randomVersion)
  | 10 => return .revisionText (← randomString) (← randomNat) (← randomText 500)
  | 11 => return .session (← randomString)
  | 12 => return .root (← randomString)
  | 13 => return .installing (← randomOption randomString)
  | 14 => return .pong
  | 15 => return .outdated
  | 16 => return .commands (← randomString)
  | 17 => return .index (← randomList (return (← randomString, ← randomNat, ← randomIndex)))
  | 18 => return .progress {
      pass := ← randomNat, pages := ← randomNat, whole := ← randomOption randomNat
      making := ← randomOption (pick #[.bibliography, .index, .glossary, .nomenclature]) }
  | 19 => return .heard
  | 20 => return .changes (← randomString) (← randomNat) (← randomOp 1000)
  | 21 => return .pages (← randomString) ((← below 2) = 0)
  | 22 => return .compiling
  | 23 => return .renamed (← randomString)
  | 24 => return .misspelled (← randomString) (← randomList randomString) (← randomList randomString)
  | 25 => return .suggestions (← randomString) (← randomString) (← randomList randomString)
  | 26 => return .learnedWords (← randomList randomString)
  | 27 => return .page (← randomString) (← randomNat) (← randomString) (← randomString)
  | 28 => return .comments ((← below 2) = 0) (← randomList (return (← randomString, ← randomOption randomComment)))
  | 29 => return .marks (← randomString) (← randomNat) (← randomList (return (← randomString, ← randomMark)))
  | 30 => return .settled (← randomString) (← randomOption randomString)
  | 31 => return .role (← pick #[.viewer, .commenter, .editor, .owner])
  | 32 => return .refused (← randomString) (← randomString)
  | 33 => return .postponed (← randomOption randomString)
  | 34 => return .membersChanged
  | _ => return .differs (← randomString)

def checkMessage {α : Type} [Codec α] [DecidableEq α] (message : α) : Except String Unit := do
  let bytes := encode message
  unless decode bytes = some message do throw "a message changed on the wire"
  for size in [0:bytes.size] do
    if (decode (bytes.extract 0 size) : Option α).isSome then throw "part of a message was taken for one"

def messages (runs : Nat) : IO Bool := do
  let check : ExceptT String Gen Unit := do
    for _ in [0:runs] do
      checkMessage (← randomClientMessage)
      checkMessage (← randomServerMessage)
  match check.run.run' (mkStdGen 1) with
  | .ok () =>
    IO.println s!"messages: {2 * runs} survived the wire, and no part of one was taken for a message"
    return true
  | .error reason =>
    IO.eprintln s!"FAILED messages: {reason}"
    return false

end CollabTests
