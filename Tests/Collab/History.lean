import Collab.Document

/-! Which revisions of a file the history lists. -/

namespace CollabTests

open Collab

/-- What someone does to a file, and the minute in which they do it. -/
inductive Action where
  | upload (author : UserId) (minute : Nat) (text : String)
  | write (author : UserId) (minute : Nat) (text : String)
  | restore (author : UserId) (minute : Nat) (revision : Revision)

def Action.apply (doc : Document) : Action → Option Document
  | .upload author minute text =>
    doc.accept { origin := { author, session := "", time := 60000 * minute }, op := [.insert text] }
  | .write author minute text =>
    let origin := { author, session := s!"{author}'s browser", time := 60000 * minute }
    doc.accept { origin, op := [.retain doc.text.length, .insert text] }
  | .restore author minute revision =>
    let (doc, entry) := doc.restore author (60000 * minute) revision
    entry.map fun _ => doc

/-- What is done to an empty file, and the revisions that are listed afterwards with their texts. -/
def histories : List (String × List Action × List (Revision × List UserId × String)) := [
  ("nothing done", [], []),
  ("short pauses", [.write "ada" 0 "a", .write "ada" 9 "b", .write "ada" 19 "c"], [(3, ["ada"], "abc")]),
  ("a long pause", [.write "ada" 0 "a", .write "ada" 11 "b"], [(1, ["ada"], "a"), (2, ["ada"], "ab")]),
  ("people who write at once",
    [.write "ben" 0 "a", .write "ada" 1 "b", .write "ben" 1 "c", .write "ada" 2 "d", .write "ben" 9 "e"],
    [(5, ["ben", "ada"], "abcde")]),
  ("people who take turns", [.write "ada" 0 "a", .write "ben" 2 "b", .write "ada" 4 "c"],
    [(1, ["ada"], "a"), (2, ["ben"], "ab"), (3, ["ada"], "abc")]),
  ("steady writing for an hour and a half", (List.range 96).map fun minute => .write "ada" minute "a",
    [31, 62, 93, 96].map fun revision => (revision, ["ada"], "".pushn 'a' revision)),
  ("an upload that is edited at once", [.upload "ada" 0 "a", .write "ada" 1 "b"],
    [(1, ["ada"], "a"), (2, ["ada"], "ab")]),
  ("a restore soon after an edit", [.write "ada" 0 "a", .write "ada" 60 "b", .restore "ada" 60 1],
    [(1, ["ada"], "a"), (2, ["ada"], "ab"), (3, ["ada"], "a")]),
  ("a restore that is taken back, and an edit",
    [.write "ada" 0 "a", .write "ada" 60 "b", .restore "ada" 60 1, .restore "ada" 60 2, .write "ada" 60 "c"],
    [(1, ["ada"], "a"), (2, ["ada"], "ab"), (3, ["ada"], "a"), (4, ["ada"], "ab"), (5, ["ada"], "abc")])]

def checkHistories : IO Bool := do
  for (name, actions, expected) in histories do
    let some doc := actions.foldlM Action.apply (.ofText (.ofString ""))
      | do
        IO.eprintln s!"FAILED history of {name}: something was refused"
        return false
    let listed := doc.versions.map fun { revision, authors, .. } =>
      (revision, authors, ((doc.textAt revision).map (·.toString)).getD "no text")
    unless listed = expected do
      IO.eprintln s!"FAILED history of {name}: {listed} instead of {expected}"
      return false
  IO.println s!"histories: {histories.length} list what they should"
  return true

end CollabTests
