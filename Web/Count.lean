import Latex.Prose
import Web.Controls

/-! How many words there are in what is selected, in the file on screen, and in the whole document. -/

namespace Web

open Collab (WordCount)

structure Count where
  selected : Option WordCount := none
  /-- The file on screen, unless it is all of the document. -/
  file : Option WordCount := none
  document : Option WordCount := none
  /-- Whether the file on screen is a part of the document. -/
  isPart : Bool := true
deriving Repr, Inhabited

namespace Count

/-- A number with a comma before every three digits. -/
def written (number : Nat) : String :=
  if number < 1000 then toString number
  else
    let digits := toString (number % 1000)
    s!"{written (number / 1000)},{"".pushn '0' (3 - digits.length)}{digits}"
termination_by number
decreasing_by omega

/-- What the status line says: how long the document is, or else a file that is no part of it, and how much is selected. -/
def summary? (count : Count) : Option String := do
  let whole ← if count.isPart then count.document <|> count.file else count.file <|> count.document
  let words := if whole.total = 1 then "1 word" else s!"{written whole.total} words"
  return (count.selected.map fun selected => s!"{written selected.total} of ").getD "" ++ words

private def kinds : List (String × (WordCount → Nat)) := [
  ("Text", (·.text)), ("Abstract", (·.abstract)), ("Headings", (·.headings)), ("Captions", (·.captions)),
  ("Footnotes", (·.footnotes))]

variable {μ : Type}

open Html Attribute Controls

def badge (count : Count) (isOpen : Bool) (toggle : μ) : Array (Html μ) :=
  count.summary?.toArray.map fun words =>
    button #[classes [("action", true), ("on", isOpen)], title "Show or hide the word count", aria "expanded" (toString isOpen),
      onClick toggle] #[.text words]

/-- The words by where they are. -/
def card (count : Count) (toggle keepFocus : μ) : Html μ :=
  let columns := [("Selected", count.selected), ("This file", count.file), ("Document", count.document)].filterMap
    fun (name, words) => words.map (name, ·)
  let row (kind name : String) (number : WordCount → Nat) : Html μ :=
    node "tr" #[cls kind] <| #[textIn "th" #[.attribute "scope" "row"] name] ++
      (columns.map fun (_, words) => textIn "td" #[cls (if number words = 0 then "muted" else "")] (written (number words))).toArray
  let isUsed (number : WordCount → Nat) : Bool := columns.any fun (_, words) => 0 < number words
  let hasTables := isUsed (·.tables)
  let tables := if hasTables then #[row "muted" "Tables" (·.tables)] else #[]
  let note := "Commands, formulas, listings and the bibliography do not count."
  div #[cls "count-card", role "region", label "Word count", .onEvent .mouseDown keepFocus] #[
    div #[cls "heading"] #[textIn "h2" #[cls "title grow"] "Words", iconButton "Close the word count" Icon.close toggle],
    node "table" #[] #[
      node "thead" #[] #[node "tr" #[] <| #[node "td" #[] #[]] ++
        (columns.map fun (name, _) => textIn "th" #[.attribute "scope" "col"] name).toArray],
      node "tbody" #[] <| ((kinds.filter fun (name, number) => name == "Text" || isUsed number).map fun (name, number) =>
        row "" name number).toArray ++ #[row "total" "Total" (·.total)] ++ tables],
    textIn "p" #[cls "muted"] (if hasTables then s!"{note} Tables are not in the total." else note)]

end Count

end Web
