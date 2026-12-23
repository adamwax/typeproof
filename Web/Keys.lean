import Web.Editor
import Web.Event

/-! What the keys do in the editor. A Mac has its own conventions for most of them. -/

namespace Web.Keys

/-- Whether the modifier for shortcuts is held: Command on a Mac, and Control elsewhere. -/
def isMain (isMac : Bool) (modifiers : Modifiers) : Bool :=
  if isMac then modifiers.command && !modifiers.control
  else modifiers.control && !modifiers.command

/-- A shortcut as it is written on this kind of computer, such as `⌘K` or `Ctrl+K`. -/
def written (isMac : Bool) (keys : String) (shift alt : Bool := false) : String :=
  if isMac then (if alt then "⌥" else "") ++ (if shift then "⇧⌘" else "⌘") ++ keys
  else "Ctrl+" ++ (if alt then "Alt+" else "") ++ (if shift then "Shift+" else "") ++ if keys == "⏎" then "Enter" else keys

/-- How far a movement key goes, by what is held along with it. -/
inductive Reach where
  | step
  | word
  /-- To the end of the row or of the document. Only a Mac has this one. -/
  | edge
deriving BEq

def reach (isMac : Bool) (modifiers : Modifiers) : Option Reach :=
  match modifiers.control, modifiers.alt, modifiers.command with
  | false, false, false => some .step
  | true, false, false => if isMac then none else some .word
  | false, true, false => if isMac then some .word else none
  | false, false, true => if isMac then some .edge else none
  | _, _, _ => none

/-- Whether only Control is held on a Mac, which has some movements on letters. -/
def isMacControl (isMac : Bool) (modifiers : Modifiers) : Bool :=
  isMac && modifiers.control && !modifiers.alt && !modifiers.command

/-- Where a key moves the caret. `page` is how many rows fit in view. -/
def motion (isMac : Bool) (page : Nat) (key : Key) : Option Motion :=
  if isMacControl isMac key.modifiers then
    match key.key.toLower with
    | "a" => some .rowStart
    | "e" => some .rowEnd
    | "b" => some .left
    | "f" => some .right
    | "p" => some (.up 1)
    | "n" => some (.down 1)
    | _ => none
  else do
    match key.key, ← reach isMac key.modifiers with
    | "ArrowLeft", .step => some .left
    | "ArrowLeft", .word => some .wordLeft
    | "ArrowLeft", .edge => some .rowStart
    | "ArrowRight", .step => some .right
    | "ArrowRight", .word => some .wordRight
    | "ArrowRight", .edge => some .rowEnd
    | "ArrowUp", .step => some (.up 1)
    | "ArrowUp", .edge => some .documentStart
    | "ArrowDown", .step => some (.down 1)
    | "ArrowDown", .edge => some .documentEnd
    | "PageUp", .step => some (.up page)
    | "PageDown", .step => some (.down page)
    | "Home", .step => some .rowStart
    | "Home", .word => some .documentStart
    | "End", .step => some .rowEnd
    | "End", .word => some .documentEnd
    | _, _ => none

/-- What a key deletes when nothing is selected. -/
def erased (isMac : Bool) (key : Key) : Option Motion :=
  if isMacControl isMac key.modifiers then
    match key.key.toLower with
    | "h" => some .left
    | "d" => some .right
    | "k" => some .rowEnd
    | _ => none
  else do
    match key.key, ← reach isMac key.modifiers with
    | "Backspace", .step => some .left
    | "Backspace", .word => some .wordLeft
    | "Backspace", .edge => some .rowStart
    | "Delete", .step => some .right
    | "Delete", .word => some .wordRight
    | "Delete", .edge => some .rowEnd
    | _, _ => none

/-- What a shortcut does. -/
def shortcut (key : Key) : Option Action :=
  match key.key.toLower, key.modifiers.shift with
  | "z", false => some .undo
  | "z", true | "y", false => some .redo
  | "a", false => some .selectAll
  | "b", false => some (.wrap "\\textbf{" "}")
  | "i", false => some (.wrap "\\emph{" "}")
  | "/", _ => some .toggleComment
  | "d", false => some .addNextMatch
  | "k", true => some .deleteLines
  | "]", _ => some .indent
  | "[", _ => some .outdent
  | _, _ => none

/-- Whether a key takes a step back, or takes it forward again. -/
def takesBack? (isMac : Bool) (key : Key) : Option Action :=
  if isMain isMac key.modifiers && !key.modifiers.alt then (shortcut key).filter (· matches .undo | .redo) else none

/-- Whether a key accepts what is suggested, or rejects it. -/
def decides? (isMac : Bool) (key : Key) : Option Bool :=
  let { shift, alt, .. } := key.modifiers
  if key.key == "Enter" && alt && isMain isMac key.modifiers then some (!shift) else none

/-- Whether a key selects the line. With the modifier for shortcuts, L goes to the browser's address bar. -/
def selectsLine (isMac : Bool) (key : Key) : Bool :=
  key.key.toLower == "l" && key.modifiers == if isMac then { control := true } else { alt := true }

/-- What a key does in the editor. Keys that only type a character are left to the text area. -/
def action (isMac : Bool) (page : Nat) (key : Key) : Option Action :=
  let modifiers := key.modifiers
  if key.composing then none
  else if isMain isMac modifiers && !modifiers.alt && (shortcut key).isSome then shortcut key
  else if selectsLine isMac key then some .selectLine
  else if modifiers.alt && (isMain isMac { modifiers with alt := false } ||
      !(modifiers.control || modifiers.command)) && (key.key == "ArrowUp" || key.key == "ArrowDown") then
    let up := key.key == "ArrowUp"
    if modifiers.control || modifiers.command then some (.addCaret (if up then .up 1 else .down 1))
    else if modifiers.shift then if up then none else some .copyLines
    else some (.moveLines up)
  else match key.key with
    | "Enter" => if isMain isMac modifiers then none else some .newline
    | "Tab" =>
      if modifiers.control || modifiers.alt || modifiers.command then none
      else some (if modifiers.shift then .outdent else .indent)
    | "Escape" => some .selectOne
    | _ =>
      match erased isMac key with
      | some motion => some (.erase motion)
      | none => (motion isMac page key).map (.move · modifiers.shift)

end Web.Keys
