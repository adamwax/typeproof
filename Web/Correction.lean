import Latex.Languages
import Web.CaretList
import Web.Spelling

/-! What can be done about a word that no dictionary has. -/

namespace Web

/-- One thing that can be done. -/
inductive Remedy where
  | write (text : String)
  /-- Takes a word into the dictionary of the project, or out of it. -/
  | learn (word : String) (isLearned : Bool)
  /-- Chooses another language than the one of this dictionary. -/
  | translate (dictionary : String)
  /-- Nothing. The server is still being asked for suggestions. -/
  | wait
deriving Inhabited

/-- The list at a word that no dictionary has. -/
structure Correction where
  word : Latex.Word
  /-- How the source has it. This is selected for as long as the list is there. -/
  source : String
  /-- The beat of the editor when the list came up. When that has gone on, nothing of this counts any more. -/
  beat : Nat
  /-- The word that the project has learned for it, if it has. -/
  learned : Option String := none
  /-- Whether the word is in the language of the whole file. -/
  isUsual : Bool := true
  /-- What was probably meant, the best first, once the server has said so. -/
  suggestions : Option (List String) := none
  chosen : Nat := 0
deriving Inhabited

namespace Correction

def remedies (correction : Correction) : Array Remedy :=
  let { word, learned, isUsual, .. } := correction
  let written : Array Remedy := match correction.suggestions with
    | some suggestions => (suggestions.map Remedy.write).toArray
    | none => #[.wait]
  match learned with
    | some word => written.push (.learn word false)
    | none =>
      let remedies := written.push (.learn word.text true)
      if isUsual then remedies.push (.translate word.dictionary) else remedies

/-- Takes in what was probably meant. What is chosen stays chosen. -/
def suggest (correction : Correction) (suggestions : List String) : Correction :=
  let suggestions := suggestions.take (CaretList.rowsInView - 2)
  let { chosen, .. } := correction
  { correction with suggestions := some suggestions, chosen := if chosen = 0 then 0 else chosen - 1 + suggestions.length }

/-- Goes to the next one, or to the one before. After the last comes the first. -/
def go (correction : Correction) (up : Bool) : Correction :=
  let count := correction.remedies.size
  { correction with chosen := (correction.chosen + if up then count - 1 else 1) % count }

variable {μ : Type}

open Html Attribute

def view (correction : Correction) (editor : Editor) (frame : Frame) (isTouch : Bool) (tell : EditorEvent → μ) : Html μ :=
  let { main, .. } := editor.selections
  let isWaiting := correction.suggestions.isNone
  let rows := correction.remedies.mapIdx fun index remedy =>
    let (kind, words) := match remedy with
      | .write suggestion => ("", suggestion)
      | .learn word true => ("aside apart", s!"Add “{word}” to this project's dictionary")
      | .learn word false => ("aside apart", s!"Take “{word}” out of this project's dictionary")
      | .translate dictionary => ("aside", s!"This is not {Latex.nameOf dictionary}…")
      | .wait => ("aside muted", "Looking for suggestions…")
    CaretList.row index (index == correction.chosen) "" words #[textIn "span" #[cls s!"cut grow {kind}"] words] tell
  CaretList.view "Corrections" (if isWaiting then "waiting" else "") (width := 340) editor frame isTouch main.start main.stop rows

end Correction

end Web
