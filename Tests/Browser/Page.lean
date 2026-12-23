import Tests.Browser.Calculations
import Web.Command
import Web.Unpack

/-!
The page `Tests/Browser.lean` opens. It counts clicks on a button by itself. Everything else it does
on orders that come over a socket, and it reports each event it gets there.
-/

open Web

namespace Tests.Browser.Page

/-- Commands to carry out now, or when the next event of some kind comes. -/
abbrev Order := Option EventKind × Array Command

def button : NodeId := 16
def buttonText : NodeId := 17
def control : SocketId := 0

structure State where
  clicks : Nat := 0
  /-- Reports to send once the socket is open. -/
  waiting : Array ByteArray := #[]
  connected : Bool := false
  answers : Array (EventKind × Array Command) := #[]
deriving Inhabited

initialize state : IO.Ref State ← IO.mkRef {}

def report (event : Event) : IO (Array Command) := do
  let bytes := Wire.encode event
  if (← state.get).connected then return #[.send control bytes]
  state.modify fun state => { state with waiting := state.waiting.push bytes }
  return #[]

/-- Runs out of stack. -/
partial def descend (depth : Nat) : Nat := descend (depth + 1) + 1

def crash : TimerId := 1001

def takeAnswer (kind : EventKind) : IO (Array Command) :=
  state.modifyGet fun state =>
    match state.answers.findIdx? (·.1 == kind) with
    | some index =>
      (state.answers[index]!.2, { state with answers := state.answers.eraseIdx! index })
    | none => (#[], state)

def respond : Event → IO (Array Command)
  | .socketOpened 0 => do
    let waiting := (← state.get).waiting
    state.modify ({ · with connected := true })
    let lines ← calculations (← state.get).clicks
    return (#[Wire.encode lines] ++ waiting).map (.send control)
  | .socketMessage 0 message => do
    match (Wire.decode message : Option Order) with
    | some (none, commands) => return commands
    | some (some kind, commands) =>
      state.modify fun state => { state with answers := state.answers.push (kind, commands) }
      return #[]
    | none => throw <| .userError "The order cannot be decoded."
  | .dom .click 16 _ _ => do
    state.modify fun state => { state with clicks := state.clicks + 1 }
    return #[.setText buttonText s!"clicked {(← state.get).clicks} times"]
  | .timer 1001 => return #[.log (toString (descend 0))]
  | event@(.dom kind ..) => return (← takeAnswer kind) ++ (← report event)
  | event => report event

@[export typeproof_start]
def start : IO ByteArray :=
  return Command.encode #[
    .createElement button "button",
    .createText buttonText "clicked 0 times",
    .insert button buttonText none,
    .insert NodeId.body button none,
    .listen button .click,
    .openSocket control "/control"
  ]

@[export typeproof_dispatch]
def dispatch (bytes : ByteArray) : IO ByteArray := do
  match Event.decode bytes with
  | some event => return Command.encode (← respond event)
  | none => throw <| .userError s!"An event of {bytes.size} bytes cannot be decoded."

end Tests.Browser.Page
