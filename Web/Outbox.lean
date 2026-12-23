import Web.Controls
import Web.Effect

/-! Edits and comments that the server had not confirmed when their project was closed, or when an earlier page went
away. They are sent over a connection of their own, whichever project is open. -/

namespace Web

open Collab

/-- Edits or comments that are still to be sent. -/
structure Parcel where
  edits : Unsent
  /-- Whether the person hears when that is done. -/
  isLate : Bool
  /-- What the browser's storage has of them. -/
  backup : Backup
deriving Inhabited

/-- Edits or comments that the server did not take, or a text of which it has another one. -/
structure Refusal where
  edits : Unsent
  /-- Why it did not take them. If it has another text than the one that they belong to, there is none, and all of the text comes back
  to the person. -/
  reason : Option String
  /-- What the browser's storage has of them. -/
  backup : Backup := .none
  /-- Whether the person has saved the text as a file. -/
  isSaved : Bool := false
deriving Inhabited

/-- What the connection for these edits is doing. -/
inductive Courier where
  | resting
  /-- Sends the edits with this key. -/
  | sending (key : String)
  /-- Waits before it tries to reach the server again. -/
  | waiting
deriving BEq, Repr, Inhabited

structure Outbox where
  waiting : List Parcel := []
  courier : Courier := .resting
  /-- How often in a row the server could not be reached. -/
  tries : Nat := 0
  /-- What the person has to decide about, one after another. -/
  refused : List Refusal := []
deriving Inhabited

namespace Outbox

inductive Msg where
  | connected
  | disconnected
  | received (message : ServerMessage)
  /-- Saves something that the person has to decide about as a file. -/
  | save (index : Nat)
  /-- Lets go of it. -/
  | drop (index : Nat)

/-- Whether there is something that only `user` can send. -/
def holds (outbox : Outbox) (user : UserId) : Bool :=
  outbox.waiting.any (·.edits.user == user) || outbox.refused.any (·.edits.user == user)

/-- Whether everything in it outlasts the page. -/
def isKept (outbox : Outbox) : Bool := outbox.waiting.all (·.backup.isComplete) && outbox.refused.all (·.backup.isComplete)

def add (outbox : Outbox) (parcel : Parcel) : Outbox := { outbox with waiting := outbox.waiting ++ [parcel] }

/-- Sends the next edits of `user`, unless something is on its way. -/
def send (user : UserId) : Act Outbox Unit := do
  let outbox ← get
  if outbox.courier == .resting then
    if let some { edits, .. } := outbox.waiting.find? (·.edits.user == user) then
      set { outbox with courier := .sending edits.key }
      cause (.openSocket .outbox)
      cause (.setAlarm .resend Alarm.longestSilence)

/-- Tries again at once if the server could not be reached before. -/
def hurry : Act Outbox Unit :=
  modify fun outbox => if outbox.courier == .waiting then { outbox with courier := .resting } else outbox

/-- Asks the person what to do with edits that the server did not take. If that `goesOn`, they were refused before, and the person has
written more since. -/
def refuse (refusal : Refusal) (goesOn : Bool := false) : Act Outbox Unit :=
  modify fun outbox =>
    let latest := outbox.refused.reverse
    let isSame (other : Refusal) : Bool := other.edits.key == refusal.edits.key && other.reason == refusal.reason &&
      other.edits.client.base == refusal.edits.client.base
    match latest.findIdx? isSame, goesOn with
    | some index, true => { outbox with refused := (latest.set index refusal).reverse }
    | _, _ => { outbox with refused := outbox.refused ++ [refusal] }

/-- What effects call the first button of what there is to decide about. -/
def firstChoice : String := "save refused"

/-- Takes in what an earlier page has left. Edits that are too large would only end the connection, whatever else goes over it. -/
def inherit (edits : Unsent) : Act Outbox Unit := do
  let backup : Backup := .stored false
  if largestMessage < (encode (edits.client.resume edits.session).2).size then refuse { edits, reason := tooLong, backup }
  else modify (·.add { edits, isLate := true, backup })

/-- Ends the connection, because the server has answered for these edits. -/
def finish (edits : Unsent) : Act Outbox Unit := do
  cause (.closeSocket .outbox)
  cause (.stopAlarm .resend)
  modify fun outbox => { outbox with
    courier := .resting, tries := 0, waiting := outbox.waiting.filter (·.edits.key != edits.key) }

/-- Ends the connection. What it was sending waits. -/
def hangUp : Act Outbox Unit := do
  cause (.closeSocket .outbox)
  cause (.stopAlarm .resend)
  modify ({ · with courier := .resting })

/-- Lets go of everything that `user` has not sent. -/
def forget (user : UserId) : Act Outbox Unit := do
  let outbox ← get
  let (gone, waiting) := outbox.waiting.partition (·.edits.user == user)
  let (refused, others) := outbox.refused.partition (·.edits.user == user)
  for edits in gone.map (·.edits) ++ (refused.filter (·.backup != .none)).map (·.edits) do cause (.unstore edits.key)
  cause (.closeSocket .outbox)
  set { outbox with waiting, refused := others, courier := .resting }

/-- What is on its way. -/
def current? (outbox : Outbox) : Option Parcel :=
  match outbox.courier with
  | .sending key => outbox.waiting.find? (·.edits.key == key)
  | _ => none

/-- Asks the browser once more to store what it could not. -/
def storeAgain : Act Outbox Unit := do
  let { waiting, .. } ← get
  let waiting ← waiting.mapM fun parcel => do
    if parcel.backup != .failed then return parcel
    cause (.store parcel.edits)
    return { parcel with backup := .writing false }
  modify ({ · with waiting })

/-- The browser's storage has done what it was asked for the edits with a key, or it could not. -/
def written (key : String) (succeeded : Bool) : Act Outbox Unit :=
  let follow (edits : Unsent) (backup : Backup) : Backup := if edits.key == key then backup.written succeeded else backup
  modify fun outbox => { outbox with
    waiting := outbox.waiting.map fun parcel => { parcel with backup := follow parcel.edits parcel.backup }
    refused := outbox.refused.map fun refusal => { refusal with backup := follow refusal.edits refusal.backup } }

/-- The server cannot be reached. After a second time this asks who is signed in, because the server also turns
strangers away. -/
def fail : Act Outbox Unit := do
  let { tries, .. } ← get
  modify ({ · with courier := .waiting, tries := tries + 1 })
  storeAgain
  cause (.setAlarm .resend (Alarm.pauseAfter tries))
  if tries > 0 then cause (.ask .readAccount)

/-- The server cannot save these edits now. After a while, the next ones have their turn before they go out again. -/
private def putOff (edits : Unsent) : Act Outbox Unit := do
  cause (.closeSocket .outbox)
  let { tries, .. } ← get
  modify fun outbox =>
    let (late, others) := outbox.waiting.partition (·.edits.key == edits.key)
    { outbox with waiting := others ++ late, courier := .waiting, tries := tries + 1 }
  storeAgain
  cause (.setAlarm .resend (Alarm.pauseAfter tries))

/-- Goes on after a pause, or gives a connection up that has not said anything for too long. -/
def wake : Act Outbox Unit := do
  match (← get).courier with
  | .waiting => modify ({ · with courier := .resting })
  | .sending _ => do
    cause (.closeSocket .outbox)
    fail
  | .resting => pure ()

/-- Goes on with what is `left` of some edits and comments, or ends the connection if the server has all of them. What the browser's
storage has can stay. -/
private def goOn (edits left : Unsent) (isLate : Bool) : Act Outbox Unit := do
  if left.isSaid && left.unsaid.isEmpty then
    finish edits
    cause (.unstore edits.key)
    if isLate then
      let what := if edits.isSaid then "comments on" else "edits to"
      cause (.notify s!"Your last {what} “{edits.fileName}” in “{edits.projectName}” are saved now.")
  else
    modify fun outbox => { outbox with waiting := outbox.waiting.map fun parcel =>
      if parcel.edits.key == edits.key then { parcel with edits := left } else parcel }

/-- Tells the person about comments that the server did not take, if there is any text in them. -/
private def refuseComments (edits : Unsent) (unsaid : List Unsaid) (reason : String) : Act Outbox Unit := do
  if unsaid.any (·.text?.isSome) then refuse { edits := { edits with unsaid }, reason }

/-- Handles a message from the server about edits and comments that are on their way. The comments go out once the server has
every edit, because only then it knows what they are about. -/
private def receive (parcel : Parcel) (message : ServerMessage) : Act Outbox Unit := do
  let { edits, isLate, backup } := parcel
  let giveUp (reason : Option String) : Act Outbox Unit := do
    finish edits
    refuse { edits, reason, backup }
  let speak (edits : Unsent) : Act Outbox Unit := do
    if edits.isSaid then (Unsaid.first? edits.unsaid).forM fun unsaid => cause (.send unsaid.message .outbox)
  match message with
  | .joined .. => do
    cause (.send (edits.client.resume edits.session).2 .outbox)
    speak edits
  | .failed reason => giveUp reason
  | .refused _ reason => giveUp reason
  | .differs _ => giveUp none
  | .postponed _ => putOff edits
  | .settled id refusal => do
    let (settled, unsaid) := edits.unsaid.partition (·.id == id)
    let left := { edits with unsaid }
    goOn edits left (isLate && refusal.isNone)
    refusal.forM (refuseComments edits settled)
    speak left
  | _ => match edits.client.receive message with
    | none => giveUp none
    | some { client, change, send } => do
      let unsaid := edits.unsaid.map fun unsaid => (unsaid.follow change).place client
      let (lost, unsaid) := unsaid.partition (·.isLost client)
      let left := { edits with client, unsaid }
      goOn edits left isLate
      refuseComments left lost "The text that they are about is gone."
      if let some message := send then cause (.send message .outbox)
      unless edits.isSaid do speak left

def update : Msg → Act Outbox Unit
  | .connected => do
    if let some { edits, .. } := (← get).current? then cause (.send (.join edits.project) .outbox)
  | .disconnected => fail
  | .received message => do
    if let some parcel := (← get).current? then
      cause (.setAlarm .resend Alarm.longestSilence)
      receive parcel message
  | .save index => do
    let { refused, .. } ← get
    if let some { edits, reason, .. } := refused[index]? then
      modify ({ · with refused := refused.modify index ({ · with isSaved := true }) })
      let (name, text) := edits.asFile (whole := reason.isNone)
      cause (.download name text)
  | .drop index => do
    let { refused, .. } ← get
    if let some { edits, backup, .. } := refused[index]? then
      modify ({ · with refused := refused.eraseIdx index })
      if backup != .none then cause (.unstore edits.key)

variable {μ : Type}

open Html Attribute Controls

/-- What `user` hears about edits that nothing but this page has, because the server is out of reach and the browser could not store
them. -/
def warning? (outbox : Outbox) (user : Option UserId) : Option String :=
  let isAlone (parcel : Parcel) : Bool := parcel.backup == .failed && (parcel.isLate || outbox.tries > 0)
  (outbox.waiting.find? fun parcel => isAlone parcel && user.all (· == parcel.edits.user)).map fun { edits, .. } =>
    s!"Your last edits to “{edits.fileName}” are only on this page. Keep it open until they are sent."

/-- Tells `user` that the server did not take some edits, or has another text than this page had, and offers what is left of it here.
Each file has a note of its own, because a browser can hold back all but one of several files that a page saves at once. -/
def view (outbox : Outbox) (user : UserId) (keepFocus : μ) (tell : Msg → μ) : Array (Html μ) :=
  match outbox.refused.zipIdx.filter (·.1.edits.user == user) with
  | [] => #[]
  | ({ edits, reason, isSaved, .. }, index) :: others =>
    let (title, words, offer, discard) := match reason with
      | some reason =>
        let (what, offer) := if edits.isSaid then ("comments on", "You can save them as a file on this computer.")
          else ("edits to", "You can save the text, with these edits, as a file on this computer.")
        (s!"Your last {what} “{edits.fileName}” could not be saved", s!"You wrote them in “{edits.projectName}”. {reason}", offer,
          "Discard them")
      | none =>
        (s!"The server has a different version of “{edits.fileName}”",
          s!"That can happen when a backup is brought back. “{edits.projectName}” now shows the server's version, not the one that you had.",
          "Your version is still here. You can save it as a file on this computer.", "Discard it")
    let more := match others.length with
      | 0 => ""
      | 1 => " Another file comes after this one."
      | count => s!" {count} other files come after this one."
    let (first, last) := if isSaved then ("plain", ("main", "Done")) else ("main", ("plain", discard))
    #[(aside title keepFocus #[
      textIn "p" #[] words,
      textIn "p" #[] (offer ++ more),
      div #[cls "choices"] #[
        button #[cls s!"action {first}", .known firstChoice, onClick (tell (.save index))] #[.text "Save as a file"],
        button #[cls s!"action {last.1}", onClick (tell (.drop index))] #[.text last.2]]]).keyed "refused"]

end Outbox

end Web
