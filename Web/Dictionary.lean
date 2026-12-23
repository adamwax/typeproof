import Latex.Letters
import Web.Controls

/-! The words that a project has learned. -/

namespace Web.Dictionary

variable {μ : Type}

open Html Attribute Controls

/-- Capitals and accents do not count for the order. -/
def sorted (words : Array String) : Array String :=
  ((words.map fun word => (Latex.folded word, word)).qsort (compareLex (compareOn (·.1)) (compareOn (·.2)) · · == .lt)).map (·.2)

def view (words : Array String) (isTouch : Bool) (takeOut : String → μ) (close : μ) : Html μ :=
  let row (word : String) : Html μ := (node "li" #[cls "member"] #[
    textIn "span" #[cls "cut grow"] word, iconButton s!"Take out {word}" Icon.close (takeOut word)]).keyed word
  let way := if isTouch then "let a finger rest on an underlined word"
    else "press F7 at an underlined word, or click it with the right button of the mouse"
  let content := if words.isEmpty then #[textIn "p" #[] s!"It has no words yet. To add one, {way}."]
    else #[textIn "p" #[cls "muted"] "These words count as right for everyone in the project.",
      node "ul" #[cls "members"] ((sorted words).map row)]
  dialog "This project's dictionary" close <| content ++ #[
    div #[cls "choices"] #[button #[cls "action plain", .known "answer", onClick close] #[.text "Done"]]]

end Web.Dictionary
