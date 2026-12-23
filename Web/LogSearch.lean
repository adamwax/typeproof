import Web.Effect
import Web.Html
import Web.Search

/-! Looking for words in TeX's log. -/

namespace Web

structure LogSearch extends Finder where
  log : Buffer
  /-- Where to go on from: the start of the match that was chosen last. -/
  place : Nat := 0
deriving Inhabited

namespace LogSearch

/-- What effects call the log, the field for the question, and the chosen match. -/
def logName : String := "log"
def fieldName : String := "find in the log"
def matchName : String := "match in the log"

/-- Looks through the whole log again, and chooses the first match from the same place on. -/
def renew (search : LogSearch) : LogSearch :=
  { search with toFinder := search.refresh search.log search.place }

/-- Goes to the next match, or to the one before. -/
def goOn (search : LogSearch) (isBackwards : Bool) : LogSearch :=
  let chosen := if isBackwards then search.previousFrom search.place else search.after search.place
  let search := { search with chosen }
  { search with place := (search.chosenPlace.map (·.1)).getD search.place }

/-- How many matches are marked before the chosen one and after it. To mark all of a single letter would take the browser too long. -/
def reach : Nat := 500

variable {μ : Type}

open Html Attribute

/-- The log with its matches marked. -/
def view (search : LogSearch) : Array (Html μ) :=
  let first := search.chosen.getD 0 - reach
  let near := (search.found.extract first (first + 2 * reach)).zipIdx first
  let (parts, read) := near.foldl (init := (#[], 0)) fun (parts, read) ((start, stop), index) =>
    let isChosen := search.chosen == some index
    let name := if isChosen then #[.known matchName] else #[]
    let mark := textIn "mark" (#[classes [("match", true), ("chosen", isChosen)]] ++ name) (search.log.slice start stop)
    (parts ++ #[.text (search.log.slice read start), mark], stop)
  parts.push (.text (search.log.slice read search.log.length))

end LogSearch

end Web
