import Web.CaretList
import Web.Completion

/-! Draws what is offered at the caret. -/

namespace Web.Completion

variable {μ : Type}

open Html Attribute

private def row (offer : Offer) (index : Nat) (completion : Completion) (tell : EditorEvent → μ) : Html μ :=
  let detail := if completion.slot.subject == .command then "sign" else "cut detail"
  let key := if index = 0 && completion.chosen.isNone then "Tab" else ""
  CaretList.row index (completion.chosen == some index) key offer.detail #[
    span #[cls "cut"] #[.text offer.name, textIn "span" #[cls "muted"] offer.arguments],
    textIn "span" #[cls s!"grow muted {detail}"] offer.detail] tell

def view (completion : Completion) (editor : Editor) (frame : Frame) (isTouch : Bool) (tell : EditorEvent → μ) : Html μ :=
  CaretList.view "Suggestions" "" (width := 480) editor frame isTouch completion.slot.start completion.caret
    (completion.offers.mapIdx fun index offer => row offer index completion tell)

end Web.Completion
