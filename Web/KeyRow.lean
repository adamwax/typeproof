import Web.Controls
import Web.EditorView

/-! The row of keys under the text on a touch screen. They do what someone who writes LaTeX misses in the keyboard on the screen. -/

namespace Web.KeyRow

variable {μ : Type}

open Html Attribute Controls

/-- LaTeX is full of these, and a phone hides them behind its letters. -/
private def characters : List String := ["\\", "{", "}", "$", "^", "_", "&", "[", "]", "%", "~", "#", "|", "`"]

/-- `comment` starts a comment on what is selected, if the person can do that. `keepFocus` is sent as soon as a key goes down,
because the text has to keep the focus. -/
def view (editor : Editor) (canWrite : Bool) (comment : Option μ) (tell : EditorEvent → μ) (keepFocus : μ) : Html μ :=
  let act (name : String) (icon : Html μ) (action : Action) : Html μ := (iconButton name icon (tell (.perform action))).keyed name
  let say (words : String) (event : EditorEvent) : Html μ := (textButton "" words (tell event)).keyed words
  let write (text : String) : Html μ :=
    (button #[cls "action letter", onClick (tell (.perform (.input { back := 0, text })))] #[.text text]).keyed text
  let hasSelection := editor.selections.inOrder.any (!·.1.isEmpty)
  let commenting := comment.toArray.map fun comment => (textButton "" "Comment" comment).keyed "Comment"
  let copying := if !hasSelection then #[]
    else (if canWrite then #[say "Cut" .cut] else #[]) ++ #[say "Copy" .copy] ++ commenting
  let all := say "Select all" (.perform .selectAll)
  let (first, others) := if canWrite then
      (#[act "Undo" Icon.undo .undo], copying ++ #[say "Paste" .askPaste] ++ characters.toArray.map write ++ #[
        act "Left" Icon.left (.move .left false), act "Right" Icon.right (.move .right false),
        act "Redo" Icon.redo .redo, all])
    else (#[], copying ++ #[all])
  -- It starts from the left again when there is something to copy.
  let sliding := (div #[cls "sliding"] others).keyed (if hasSelection then "copying" else "writing")
  div #[cls "keys", role "toolbar", label "Keys", .onEvent .mouseDown keepFocus]
    (first ++ #[sliding, (iconButton "Hide the keyboard" Icon.keyboardAway (tell .closeKeyboard)).keyed "away"])

end Web.KeyRow
