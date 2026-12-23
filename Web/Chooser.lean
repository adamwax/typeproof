import Web.Controls

/-! The palette: every file and every command, a few letters away. -/

namespace Web

/-- One line of the palette. -/
structure Choice (μ : Type) where
  name : String
  /-- The folder that a file is in, if it is in one, or something else that comes after the name. -/
  folder : String := ""
  /-- The heading that it is under, together with those next to it that have the same. -/
  group : String := ""
  shortcut : String := ""
  message : μ
deriving Repr, Inhabited

/-- Where a file is in the project. -/
def Choice.path {μ : Type} (choice : Choice μ) : String :=
  if choice.folder.isEmpty then choice.name else s!"{choice.folder}/{choice.name}"

structure Chooser (μ : Type) where
  /-- What it is for. -/
  prompt : String := "Go to a file or run a command"
  /-- What it says when no choice fits. -/
  nothing : String := "Nothing matches"
  query : String := ""
  index : Nat := 0
  /-- The choices that fit the query, best first. -/
  found : Array (Choice μ)
deriving Repr, Inhabited

namespace Chooser

inductive Msg where
  | type (query : String)
  | up
  | down
  /-- Takes the choice at this place in the list, if there is one. -/
  | accept (index : Nat)
  | close
deriving Repr, Inhabited

/--
How many pieces of a text it takes to make up some letters, if they are there in the same order. A piece from
the middle of a word or a number counts twice.
-/
def pieces (letters text : List Char) (last : Char := ' ') (goesOn : Bool := false) (count : Nat := 0) :
    Option Nat :=
  match letters, text with
  | [], _ => some count
  | _, [] => none
  | letter :: others, c :: text =>
    if letter == c then
      let isInside := last.isAlphanum && last.isDigit == c.isDigit
      pieces others text c true (if goesOn then count else if isInside then count + 2 else count + 1)
    else pieces letters text c false count

/-- How far `text` is from a query in small letters, if it fits at all. `letters` are those of the query. -/
def distance (query : String) (letters : List Char) (text : String) : Option Nat :=
  let text := text.toLower
  if text.startsWith query then some 0
  else if text.contains query then some (if text.contains (" " ++ query) then 1 else 2)
  else (pieces letters text.toList).map (· + 2)

variable {μ : Type}

/-- The choices that fit a query, best first. Equally good ones keep their order. A query with a slash is
looked for in the paths of the files. -/
def matching (query : String) (all : Array (Choice μ)) : Array (Choice μ) :=
  let query := query.trimAscii.copy.toLower
  if query.isEmpty then all
  else
    let isPath := query.contains '/'
    let letters := query.toList.filter (· != ' ')
    let near := all.toList.filterMap fun choice =>
      (distance query letters (if isPath then choice.path else choice.name)).map (·, choice)
    ((near.mergeSort fun a b => a.1 ≤ b.1).map (·.2)).toArray

/-- How many choices are listed. -/
def limit : Nat := 60

/-- The new state, and the message of the choice that was accepted. `find` gives the choices that fit a query. -/
def update (chooser : Chooser μ) (find : String → Array (Choice μ)) : Msg → Option (Chooser μ) × Option μ
  | .type query => (some { chooser with query, index := 0, found := find query }, none)
  | .up => (some { chooser with index := chooser.index - 1 }, none)
  | .down =>
    let last := min chooser.found.size limit - 1
    (some { chooser with index := min last (chooser.index + 1) }, none)
  | .accept index => match chooser.found[index]? with
    | some choice => (none, some choice.message)
    | none => (some chooser, none)
  | .close => (none, none)

open Html Attribute Controls

def view {α : Type} (chooser : Chooser α) (tell : Msg → μ) : Html μ :=
  let rows := Array.flatten <| (chooser.found.extract 0 limit).mapIdx fun index choice =>
    let isChosen := index == chooser.index
    let isFirst := index == 0 || chooser.found[index - 1]?.any (·.group != choice.group)
    (if isFirst && !choice.group.isEmpty then #[textIn "div" #[cls "group"] choice.group] else #[]).push <|
      button #[classes [("choice", true), ("chosen", isChosen)], role "option", tabIndex (-1),
          aria "selected" (toString isChosen), .known (if isChosen then "chosen" else ""),
          onClick (tell (.accept index))] #[
        fileName choice.name,
        textIn "span" #[cls "grow cut muted"] choice.folder,
        textIn "span" #[cls "key"] choice.shortcut]
  let list := if rows.isEmpty then textIn "p" #[cls "muted none"] chooser.nothing
    else div #[cls "choices", role "listbox", label "Choices"] rows
  div #[cls "veil"] #[
    div #[cls "behind", .onEvent .mouseDown (tell .close)] #[],
    div #[cls "palette", role "dialog", aria "modal" "true", label chooser.prompt] #[
      input #[.known "palette", label chooser.prompt, value chooser.query, placeholder chooser.prompt, .attribute "autocomplete" "off",
        .attribute "spellcheck" "false", onInput (tell ∘ .type),
        onKey fun key => match key.key with
          | "ArrowDown" => some (tell .down)
          | "ArrowUp" => some (tell .up)
          | "Tab" => some (tell (if key.modifiers.shift then .up else .down))
          | "Enter" => some (tell (.accept chooser.index))
          | _ => none],
      list]]

end Chooser

end Web
