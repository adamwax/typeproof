import Web.Changes
import Web.Clock
import Web.Controls
import Web.Effect
import Web.Reel

/-! The versions of a file that the server keeps, and what has changed since one of them. -/

namespace Web

open Collab

/-- A row of the list of versions. -/
inductive VersionRow where
  /-- A heading over the versions of one day. -/
  | day (name : String)
  /-- `clock` is the time of day, and `moment` tells the day as well. -/
  | version (version : Version) (clock moment : String)
deriving Repr, Inhabited

structure Versions where
  doc : DocId
  /-- The newest first. `none` until the server has listed them. -/
  all : Option (Array Version) := none
  /-- The list as it is shown, once the clock has told when each of them was. -/
  rows : Array VersionRow := #[]
  chosen : Option Revision := none
  /-- The version whose text is on its way. There is one at a time, however fast someone goes through
  the list. -/
  asked : Option Revision := none
  /-- The version that the text is compared with, and its own text. It stays until the next one is here. -/
  compared : Option (Revision × String) := none
  /-- Whether that has come over this connection. The server can have other versions after another one, because somebody has brought back
  a backup. -/
  isConfirmed : Bool := false
  changes : Array ChangeRow := #[]
  /-- How many rows of the comparison are on the page. -/
  limit : Nat := 0
  /-- Whether someone has edited the file since the last comparison. -/
  isOld : Bool := false
  isRestoring : Bool := false
  complaint : Option String := none
  reel : Reel := {}
deriving Inhabited

namespace Versions

inductive Msg where
  | choose (revision : Revision)
  | press (key : Key)
  | showMore
  | restore
  | close
  | scroll (view : View)
deriving Repr, Inhabited

/-- The version that is the text now. -/
def newest (versions : Versions) : Option Revision := (versions.all.bind (·[0]?)).map (·.revision)

/-- Whether something is asked of the server that it has not answered. -/
def isWaiting (versions : Versions) : Bool :=
  versions.all.isNone || versions.asked.isSome || versions.isRestoring

/-- Whether the comparison is on the page. Without a connection it is there only for the version that is
chosen, because the text of another one cannot come. -/
def isComparing (versions : Versions) (isOnline : Bool) : Bool :=
  versions.complaint.isNone && versions.chosen != versions.newest &&
    (isOnline || versions.compared.map (·.1) == versions.chosen)

/-- When the version was made that the text is compared with. -/
def since (versions : Versions) (isOnline : Bool) : Option String := do
  guard (versions.isComparing isOnline)
  let (revision, _) ← versions.compared
  versions.rows.findSome? fun
    | .version version _ moment => if version.revision == revision then some moment else none
    | .day _ => none

def readList : Act Versions Unit := do
  cause (.send (.readHistory (← get).doc))

/-- Asks for the text of the chosen version, unless it is here or is the text now. -/
def readChosen : Act Versions Unit := do
  let versions ← get
  if let some chosen := versions.chosen then
    unless versions.asked.isSome || versions.newest == some chosen ||
        versions.isConfirmed && versions.compared.any (·.1 == chosen) do
      set { versions with asked := some chosen }
      cause (.send (.readRevision versions.doc chosen))

/-- The version that is chosen in a new list. Without a choice so far it is the last one before the text now.
Edits can have been added to the newest version, and then a choice of it goes along with them. -/
def choiceIn (all : Array Version) : Option Revision → Option Version
  | some chosen => (all.filter (chosen ≤ ·.revision)).back?
  | none => all[1]? <|> all[0]?

/-- Takes in the list, which comes with the oldest first. -/
def list (all : List Version) : Act Versions Unit := do
  let versions ← get
  let all := all.toArray.reverse
  let chosen := (choiceIn all versions.chosen <|> choiceIn all none).map (·.revision)
  set { versions with all := some all, chosen }
  cause (.readClock (all.map (·.time)))
  readChosen

/-- Shows the list by day, now that the clock has told when each version was. Others ask it for other times. -/
def date (now : Moment) (moments : Array (Time × Moment)) (american : Bool) : Act Versions Unit := do
  let versions ← get
  let all := versions.all.getD #[]
  if all.map (·.time) != moments.map (·.1) then return
  let (rows, _) := (all.zip moments).foldl (init := (#[], ""))
    fun (rows, last) (version, _, moment) =>
      let day := moment.dayName now.day american
      let clock := moment.clock american
      let rows := if day == last then rows else rows.push (.day day.capitalize)
      (rows.push (.version version clock s!"{day} at {clock}"), day)
  set { versions with rows }
  if versions.rows.isEmpty then cause (.focus "chosen version")

/-- Compares the chosen version with the text now, if its own text is here. -/
def compare (sheet : Sheet) : Act Versions Unit :=
  modify fun versions => match versions.compared with
    | some (_, text) => { versions with changes := Changes.since text sheet }
    | none => versions

/-- How many rows are added to the page at a time. -/
def rowLimit : Nat := 500

/-- Takes in the text of a version. If another one was chosen in the meantime, that is asked for next. -/
def take (revision : Revision) (text : String) (sheet : Sheet) : Act Versions Unit := do
  modify ({ · with asked := none })
  let { chosen, compared, .. } ← get
  if chosen == some revision then
    modify ({ · with isConfirmed := true })
    unless compared == some (revision, text) do
      modify ({ · with compared := some (revision, text), limit := rowLimit })
      compare sheet
      cause (.scroll "changes" 0 0)
  else readChosen

/-- Notes that someone has edited the file. The list and the comparison follow a little later, all at once for the
edits that come until then. -/
def outdate : Act Versions Unit := do
  let versions ← get
  unless versions.isOld do
    set { versions with isOld := true }
    cause (.setAlarm .refreshVersions 1000)

/-- Takes in the edits that were made since the last comparison. -/
def refresh (sheet : Sheet) : Act Versions Unit := do
  modify ({ · with isOld := false })
  compare sheet
  readList

/-- Goes on after the connection was lost, when no answer to what was asked before can come any more. The text of the chosen version comes
again after the list. -/
def resume : Act Versions Unit := do
  modify ({ · with asked := none, isConfirmed := false, isRestoring := false, complaint := none })
  readList

/-- Says why the server did not do what was asked. -/
def complain (reason : String) : Act Versions Unit := do
  let { all, asked, .. } ← get
  modify ({ · with asked := none, isRestoring := false })
  if all.isNone || asked.isSome then modify ({ · with complaint := some reason })
  else cause (.notify reason)

def choose (revision : Revision) : Act Versions Unit := do
  modify ({ · with chosen := some revision, complaint := none })
  cause (.focus "chosen version")
  cause (.reveal "chosen version")
  readChosen

/-- Goes through the list with the keys. -/
def press (key : Key) : Act Versions Unit := do
  let versions ← get
  let all := versions.all.getD #[]
  let some place := all.findIdx? fun version => versions.chosen == some version.revision | return
  let go (place : Nat) : Act Versions Unit := do
    cause .preventDefault
    if let some version := all[place]? then choose version.revision
  match key.key with
  | "ArrowDown" => go (place + 1)
  | "ArrowUp" => go (place - 1)
  | "Home" => go 0
  | "End" => go (all.size - 1)
  | _ => return

/-- Closing is left to the page around them. -/
def update : Msg → Act Versions Unit
  | .choose revision => choose revision
  | .press key => press key
  | .showMore => modify fun versions => { versions with limit := versions.limit + rowLimit }
  | .restore => do
    let versions ← get
    if let some (revision, _) := versions.compared then
      if versions.isConfirmed && !versions.isRestoring then
        set { versions with isRestoring := true }
        cause (.send (.restore versions.doc revision))
  | .close => pure ()
  | .scroll view => modify ({ · with reel := .ofView view })

variable {μ : Type}

open Html Attribute Controls

def rowView (versions : Versions) (rowHeight index : Nat) (tell : Msg → μ) : VersionRow → Html μ
  | .day name => (textIn "h3" #[cls "day", Reel.place rowHeight index] name).keyed name
  | .version version clock _ =>
    let isChosen := versions.chosen == some version.revision
    let author (user : UserId) : Html μ :=
      textIn "span" #[cls "author", .style "--person" (Palette.person user)] user
    let authors := (version.authors.map author).intersperse (.text ", ")
    let choice := if isChosen then #[aria "current" "true", .known "chosen version"] else #[]
    let mark := if versions.newest == some version.revision then #[textIn "span" #[cls "now-mark"] "now"] else #[]
    (button (#[classes [("version", true), ("here", isChosen)], Reel.place rowHeight index,
        title (", ".intercalate version.authors), tabIndex (if isChosen then 0 else -1),
        onClick (tell (.choose version.revision)), onKey fun key => some (tell (.press key))] ++ choice) (#[
      textIn "span" #[cls "clock"] clock,
      span #[cls "cut grow"] authors.toArray] ++ mark)).keyed s!"{versions.rows.size - index}"

/-- The list, in a pane of its own beside the comparison. -/
def pane (versions : Versions) (isShown isTouch : Bool) (tell : Msg → μ) : Html μ :=
  let rowHeight := Reel.rowHeight 32 isTouch
  let place := versions.rows.findIdx? fun
    | .version version .. => versions.chosen == some version.revision
    | .day _ => false
  let rows := (versions.reel.rows rowHeight versions.rows.size place.toList).filterMap fun index =>
    versions.rows[index]?.map (versions.rowView rowHeight index tell)
  node "section" #[classes [("pane", true), ("versions", true), ("shown", isShown)], label "Versions of this file"] #[
    div #[cls "heading"] #[textIn "h2" #[cls "title grow"] "Versions",
      iconButton "Back to the text" Icon.close (tell .close)],
    div (#[cls "side-part"] ++ Reel.watch (tell ∘ .scroll)) #[Reel.holder rowHeight versions.rows.size rows]]

/-- What stands in the bar over the comparison: when the version was made, and the button that brings it
back for those who can edit. -/
def tools (versions : Versions) (isOnline canEdit : Bool) (tell : Msg → μ) : Array (Html μ) × Array (Html μ) :=
  match versions.since isOnline with
  | none => (#[], #[])
  | some moment =>
    (#[textIn "span" #[cls "cut since"] s!"Changes since {moment}"],
      if canEdit then #[textButton "plain" "Restore this version" (tell .restore)
        (enabled := isOnline && versions.isConfirmed && !versions.isRestoring && !versions.changes.isEmpty)] else #[])

/-- What has changed since the chosen version, or why that cannot be shown. -/
def view (versions : Versions) (lineCount : Nat) (isOnline : Bool) (tell : Msg → μ) : Array (Html μ) :=
  let say (lead more : String) : Array (Html μ) :=
    #[(div #[cls "empty"] #[textIn "p" #[cls "lead"] lead, textIn "p" #[] more]).keyed lead]
  match versions.complaint, versions.all with
  | some reason, none => say "The versions cannot be shown" reason
  | some reason, some _ => say "This version cannot be shown" reason
  | none, none => if isOnline then #[] else say "You are offline" "The versions of this file show once you are back."
  | none, some all =>
    if all.isEmpty then say "No versions yet" "They are kept from the first edit on."
    else if versions.newest == versions.chosen then say "This is the text now" <|
      if all.size > 1 then "Choose an earlier version to see what has changed since."
      else "Earlier versions are listed here as soon as there are some."
    else if !versions.isComparing isOnline then say "You are offline" "This version shows once you are back."
    else if versions.compared.isSome && versions.changes.isEmpty then
      say "Nothing has changed" "The text now is the same as it was then."
    else
      let rest := versions.changes.size - versions.limit
      let more := if rest = 0 then #[] else #[(div #[cls "more-changes"] #[
        textButton "plain" "Show more" (tell .showMore)]).keyed "more"]
      #[(div #[cls "changes", .known "changes", tabIndex 0, label "What has changed since then",
          .style "--gutter" s!"{max 2 (toString lineCount).length + 4}ch"]
        ((versions.changes.extract 0 versions.limit).map Changes.rowView ++ more)).keyed "changes"]

end Versions

end Web
