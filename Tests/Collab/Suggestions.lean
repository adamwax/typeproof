import Collab.Document

/-! What people suggest in a file after somebody has edited it, and what comes of it. -/

namespace CollabTests.Suggestions

open Collab

/-- Some words, and those that come in their place. The place is the first one after `before`. -/
structure Swap where
  before : String
  gone : String := ""
  come : String := ""

/-- What people do to a file, one after another. The first is number 1, and a suggestion has that number as its name. -/
inductive Action where
  | edit (user : UserId) (swap : Swap)
  | suggest (user : UserId) (swap : Swap)
  /-- Several places in one edit, from the first to the last. -/
  | suggestAll (user : UserId) (areApart : Bool) (swaps : List Swap)
  /-- Somebody pushes with Git. -/
  | push (user : UserId) (swap : Swap)
  /-- Takes back an edit that has this number. Nobody has changed anything since. -/
  | undo (number : Nat)
  | accept (which : SuggestionId → Bool)
  | reject (which : SuggestionId → Bool)
  /-- Takes back the decision that has this number. -/
  | reopen (number : Nat)
  | restore (revision : Revision)

def opOf (text : String) (swaps : List Swap) : Op :=
  let (op, _) := swaps.foldl (init := (([] : Op), 0)) fun (op, passed) { before, gone, come } =>
    let rest := (text.drop passed).copy
    let place := if before.isEmpty then 0 else ((rest.splitOn before).headD "").length + before.length
    (op ++ [.retain place, .delete gone.length, .insert come], passed + place + gone.length)
  op

def Action.apply (doc : Document) (number : Nat) : Action → Option Document
  | .edit user swap => submit user [swap] (.edit [])
  | .suggest user swap => submit user [swap] (.suggest s!"{number}" false [])
  | .suggestAll user areApart swaps => submit user swaps (.suggest s!"{number}" areApart [])
  | .push user swap =>
    made (doc.submit { author := user, session := "", time := 0 } doc.revision (opOf doc.text.toString [swap]) .merged)
  | .undo back => do
    let old ← doc.draftAt (back - 1)
    let { origin, op, effect := .made manner } ← doc.log[back - 1]? | none
    let brings := old.review.taken op
    let manner := match manner with
      | .edit _ => .edit brings
      | .suggest name areApart _ => .suggest name areApart brings
    made (doc.submit origin doc.revision ((doc.changes (back - 1)).invert old.text) (.made manner))
  | .accept which => made (doc.acceptSuggestions "judge" 0 (doc.draft.review.ids.filter which))
  | .reject which => made (doc.rejectSuggestions "judge" 0 (doc.draft.review.ids.filter which))
  | .reopen back => made (doc.reopen "judge" 0 back)
  | .restore revision => made (doc.restore "judge" 0 revision)
where
  made (result : Document × Option Entry) : Option Document := result.2.map fun _ => result.1
  submit (user : UserId) (swaps : List Swap) (manner : Manner) : Option Document :=
    made (doc.submit { author := user, session := user, time := 0 } doc.revision (opOf doc.text.toString swaps) (.made manner))

/-- Writes `[ada1+words]` for words that ada suggests to add with suggestion 1, and `[ada1-words]` for those that she suggests to
delete. `[ben2-ada1+words]` are words of hers that ben does not want. -/
def write (draft : Draft) : String :=
  let name (suggestion : Suggestion) : String := s!"{suggestion.id.author}{suggestion.id.name}"
  let (shown, rest) := draft.review.foldl (init := ("", draft.text)) fun (shown, rest) part =>
    match part with
    | .here count added =>
      let (words, rest) := rest.split count
      (shown ++ (added.elim words.toString fun added => s!"[{name added}+{words}]"), rest)
    | .struck words suggestion added =>
      (shown ++ s!"[{name suggestion}-{added.elim "" fun added => s!"{name added}+"}{words}]", rest)
  shown ++ rest.toString

def by' (user : UserId) (id : SuggestionId) : Bool := id.author == user
def is (user : UserId) (number : Nat) (id : SuggestionId) : Bool := id == { author := user, name := s!"{number}" }
def all (_ : SuggestionId) : Bool := true

def fox : String := "The quick fox."

/-- What people do, and what the file is then. -/
def cases : List (String × String × List Action × String) := [
  ("words that somebody adds", fox, [.suggest "ada" { before := "The ", come := "very " }], "The [ada1+very ]quick fox."),
  ("letters that somebody types", fox,
    [.suggest "ada" { before := "The ", come := "v" }, .suggest "ada" { before := "The v", come := "e" }],
    "The [ada1+ve]quick fox."),
  ("words that somebody deletes", fox, [.suggest "ada" { before := "The ", gone := "quick " }], "The [ada1-quick ]fox."),
  ("letters that somebody deletes backwards", fox,
    [.suggest "ada" { before := "The quic", gone := "k" }, .suggest "ada" { before := "The qui", gone := "c" }],
    "The qui[ada1-ck] fox."),
  ("letters that somebody deletes forwards", fox,
    [.suggest "ada" { before := "The ", gone := "q" }, .suggest "ada" { before := "The ", gone := "u" }],
    "The [ada1-qu]ick fox."),
  ("a word in place of another", fox, [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }],
    "The [ada1-quick][ada1+swift] fox."),
  ("a word that is deleted, and another one typed", fox,
    [.suggest "ada" { before := "The ", gone := "quick" }, .suggest "ada" { before := "The ", come := "s" },
      .suggest "ada" { before := "The s", come := "low" }], "The [ada1-quick][ada1+slow] fox."),
  ("own words that go again", fox,
    [.suggest "ada" { before := "The ", come := "very " }, .suggest "ada" { before := "The ", gone := "very " }],
    "The quick fox."),
  ("own words that go again in part", fox,
    [.suggest "ada" { before := "The ", come := "very " }, .suggest "ada" { before := "The v", gone := "er" }],
    "The [ada1+vy ]quick fox."),
  ("words of someone else that somebody does not want", fox,
    [.suggest "ada" { before := "The ", come := "very " }, .suggest "ben" { before := "The ", gone := "very " }],
    "The [ben2-ada1+very ]quick fox."),
  ("a word in a suggestion of someone else", fox,
    [.suggest "ada" { before := "The ", come := "very very " }, .suggest "ben" { before := "The very ", come := "much " }],
    "The [ada1+very ][ben2+much ][ada1+very ]quick fox."),
  ("an edit in a suggestion", fox,
    [.suggest "ada" { before := "The ", come := "very very " }, .edit "ben" { before := "The very ", come := "much " }],
    "The [ada1+very ]much [ada1+very ]quick fox."),
  ("an edit right before words that are struck out", fox,
    [.suggest "ada" { before := "The ", gone := "quick " }, .edit "ben" { before := "The", come := "y" }],
    "They [ada1-quick ]fox."),
  ("an edit right behind words that are struck out", fox,
    [.suggest "ada" { before := "The ", gone := "quick " }, .edit "ben" { before := "The ", come := "red " }],
    "The [ada1-quick ]red fox."),
  ("an edit that deletes the words around", fox,
    [.suggest "ada" { before := "The ", gone := "quick" }, .edit "ben" { gone := "The  fox", before := "", come := "A cat" }],
    "A cat."),
  ("a push that changes the words around", fox,
    [.suggest "ada" { before := "The ", gone := "quick" }, .push "ben" { gone := "The  fox", before := "", come := "A cat" }],
    "[ada1-quick]A cat."),
  ("two people who delete the same words", fox,
    [.suggest "ada" { before := "The ", gone := "quick " }, .suggest "ben" { before := "", gone := "The fox" }],
    "[ben2-The ][ada1-quick ][ben2-fox]."),
  ("half of a command", "This is \\textbf{bold} text.",
    [.suggestAll "ada" false [{ before := "This is ", gone := "\\textbf{" }, { before := "bold", gone := "}" }]],
    "This is [ada1-\\textbf{]bold[ada1-}] text."),
  ("lines", "One.\nTwo.\nThree.\n", [.suggest "ada" { before := "One.", gone := "\nTwo." }], "One.[ada1-\nTwo.]\nThree.\n"),
  ("a word everywhere", "a cat, a cat", [.suggestAll "ada" true [{ before := "", gone := "a", come := "one" },
    { before := "cat, ", gone := "a", come := "one" }]], "[ada1-0-a][ada1-0+one] cat, [ada1-1-a][ada1-1+one] cat"),
  ("a suggestion that is taken back", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .undo 1], "The quick fox."),
  ("a word struck out, taken back", fox, [.suggest "ada" { before := "The ", gone := "quick " }, .undo 1], "The quick fox."),
  ("an edit across a suggestion, taken back", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" },
      .edit "ben" { before := "", gone := "The swift fox", come := "A cat" }, .undo 2], "The [ada1-quick][ada1+swift] fox."),
  ("a suggestion across one of someone else, taken back", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" },
      .suggest "ben" { before := "", gone := "The swift fox", come := "A cat" }, .undo 2], "The [ada1-quick][ada1+swift] fox."),
  ("one accepted", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .suggest "ben" { before := "fox", come := "es" },
      .accept (is "ada" 1)], "The swift fox[ben2+es]."),
  ("one rejected", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .suggest "ben" { before := "fox", come := "es" },
      .reject (is "ada" 1)], "The quick fox[ben2+es]."),
  ("all of one person rejected", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .suggest "ben" { before := "fox", come := "es" },
      .suggest "ada" { before := "foxes", come := " runs" }, .reject (by' "ada")], "The quick fox[ben2+es]."),
  ("both accepted that are about the same words", fox,
    [.suggest "ada" { before := "The ", come := "very " }, .suggest "ben" { before := "The ", gone := "very " }, .accept all],
    "The quick fox."),
  ("only the first of them accepted", fox,
    [.suggest "ada" { before := "The ", come := "very " }, .suggest "ben" { before := "The ", gone := "very " },
      .accept (by' "ada")], "The [ben2-very ]quick fox."),
  ("only the first of them rejected", fox,
    [.suggest "ada" { before := "The ", come := "very " }, .suggest "ben" { before := "The ", gone := "very " },
      .reject (by' "ada")], "The quick fox."),
  ("only the second of them rejected", fox,
    [.suggest "ada" { before := "The ", come := "very " }, .suggest "ben" { before := "The ", gone := "very " },
      .reject (by' "ben")], "The [ada1+very ]quick fox."),
  ("accepted and taken back", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .accept all, .reopen 2],
    "The [ada1-quick][ada1+swift] fox."),
  ("accepted, edited, and taken back", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .accept all,
      .edit "ben" { before := "", gone := "The", come := "A" }, .edit "ben" { before := "swi", gone := "ft" }, .reopen 2],
    "A [ada1-quick][ada1+swi] fox."),
  ("rejected and taken back", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .reject all, .reopen 2],
    "The [ada1-quick][ada1+swift] fox."),
  ("rejected, edited, and taken back", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .reject all,
      .edit "ben" { before := "", gone := "The", come := "A" }, .edit "ben" { before := "fox", come := "es" }, .reopen 2],
    "A [ada1-quick][ada1+swift] foxes."),
  ("an earlier version", fox,
    [.suggest "ada" { before := "The ", gone := "quick", come := "swift" }, .edit "ben" { before := "fox", come := "es" },
      .reject all, .restore 1], "The [ada1-quick][ada1+swift] fox.")]

def check : IO Bool := do
  for (name, text, actions, expected) in cases do
    let some (doc, _) := actions.foldlM (init := (Document.ofText (.ofString text), 1)) fun (doc, number) action =>
        (action.apply doc number).map (·, number + 1)
      | IO.eprintln s!"FAILED suggestions after {name}: something was refused"
        return false
    let found := write doc.draft
    unless found = expected do
      IO.eprintln s!"FAILED suggestions after {name}: {found} instead of {expected}"
      return false
  IO.println s!"suggestions: {cases.length} are what they should be"
  return true

end CollabTests.Suggestions
