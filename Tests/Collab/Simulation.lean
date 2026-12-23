import Std.Data.HashMap
import Collab.Codec
import Collab.Network
import Tests.Collab.Random

/-!
Clients that edit one file at random, and suggest edits of it, over connections that break at random.
The server has no room for some of the edits, which the clients send again. The theorem `Network.converges` says how
this ends. These runs check the compiled code, with every message going through its binary format, and that each edit
ends up in the log exactly once.
-/

namespace CollabTests

open Collab

structure Tally where
  joins : Nat := 0
  edits : Nat := 0
  breaks : Nat := 0
  restores : Nat := 0
  /-- How often somebody accepts or rejects suggestions, or takes that back. -/
  decisions : Nat := 0
  delivered : Nat := 0
  late : Nat := 0
  /-- How often a client has heard that the server had no room for its edit. -/
  postponed : Nat := 0
  revisions : Nat := 0
  /-- The most clients in one run. -/
  clients : Nat := 0

def Tally.add (a b : Tally) : Tally where
  joins := a.joins + b.joins
  edits := a.edits + b.edits
  breaks := a.breaks + b.breaks
  restores := a.restores + b.restores
  decisions := a.decisions + b.decisions
  delivered := a.delivered + b.delivered
  late := a.late + b.late
  postponed := a.postponed + b.postponed
  revisions := a.revisions + b.revisions
  clients := max a.clients b.clients

structure Simulation where
  network : Network
  /-- What the server had at every revision so far. -/
  drafts : Array Draft
  /-- How many edits each session has sent. An edit that is sent again counts once. -/
  sent : Std.HashMap SessionId Nat := ∅
  tally : Tally := {}

def randomEvent (network : Network) (time : Time) : Gen Event := do
  let index ← below (network.peers.length + 1)
  let peer := network.peers[index]?
  match ← below 100 with
  | 0 | 1 => return .join s!"user{← below 3}" s!"session{← below 1000000}"
  | 2 | 3 | 4 | 5 => return .disconnect index
  | 6 | 7 | 8 | 9 | 10 | 11 => return .reconnect index
  | 12 => return .restore "historian" time (← below (network.server.revision + 1))
  | 13 | 14 | 15 | 16 | 17 =>
    return .late index (← below ((peer.map (·.late.length)).getD 0)) time
  | 18 => return .accept "judge" time (← someOf network.server.draft.review.ids)
  | 19 => return .reject "judge" time (← someOf network.server.draft.review.ids)
  | 20 | 21 => return .reopen "judge" time (← below (network.server.revision + 1))
  | roll =>
    if roll < 45 then
      let length := ((peer.bind (·.client)).map (·.text.length)).getD 0
      return .edit index (← randomSubmission length)
    else if roll < 65 then return .toServer index time !(← onceIn 4)
    else if roll < 70 then return .sendAgain index
    else return .toClient index

where
  someOf (all : List SuggestionId) : Gen (List SuggestionId) := all.filterM fun _ => onceIn 2

def survivesWire {α : Type} [Codec α] [DecidableEq α] (message : Option α) : Bool :=
  message.all fun message => decode (encode message) = some message

/-- Checks the message that an event is about to deliver against its binary format. -/
def checkWire (network : Network) : Event → Bool
  | .toServer index .. =>
    survivesWire (network.peers[index]?.bind (·.connection) |>.bind (·.outbox.head?))
  | .late index message _ => survivesWire (network.peers[index]?.bind (·.late[message]?))
  | .toClient index =>
    survivesWire (network.peers[index]?.bind (·.connection) |>.bind (·.inbox.head?))
  | _ => true

/-- Whether an event makes a client send an edit that it has not sent before. -/
def sendsNew (before after : Network) (event : Event) : Bool :=
  let pending (network : Network) (index : Nat) : Nat :=
    ((network.peers[index]?.bind (·.client)).map (·.pending.length)).getD 0
  match event with
  | .edit index _ => pending before index = 0 && 0 < pending after index
  | .toClient index => pending after index < pending before index && 0 < pending after index
  | _ => false

/-- Whether the text without suggestions is still the same if the last edit may not change it. -/
def keepsOriginal (before after : Document) : Bool :=
  match after.log.back? with
  | some { effect := .made (.suggest ..), .. } | some { effect := .rejected _, .. } =>
    before.draft.original = after.draft.original
  | _ => true

def advance (simulation : Simulation) (event : Event) : Except String Simulation := do
  let { network, drafts, sent, tally } := simulation
  unless checkWire network event do throw "a message changed on the wire"
  let some next := network.step event | throw "a message was rejected"
  let isNew := network.server.revision < next.server.revision
  if isNew && !keepsOriginal network.server next.server then throw "a suggestion changed the text for good"
  let sent := match event with
    | .edit index _ | .toClient index =>
      match next.peers[index]? with
      | some peer =>
        if sendsNew network next event then sent.insert peer.session (sent.getD peer.session 0 + 1)
        else sent
      | none => sent
    | _ => sent
  return {
    network := next
    drafts := if isNew then drafts.push next.server.draft else drafts
    sent
    tally := match event with
      | .join .. => { tally with joins := tally.joins + 1 }
      | .edit .. => { tally with edits := tally.edits + 1 }
      | .disconnect _ => { tally with breaks := tally.breaks + 1 }
      | .reconnect _ => tally
      | .restore .. => { tally with restores := tally.restores + 1 }
      | .accept .. | .reject .. | .reopen .. => { tally with decisions := tally.decisions + if isNew then 1 else 0 }
      | .toServer .. => { tally with delivered := tally.delivered + 1 }
      | .toClient index =>
        let heard := network.peers[index]?.bind (·.connection) |>.bind (·.inbox.head?)
        { tally with
          delivered := tally.delivered + 1, postponed := tally.postponed + if heard matches some (.postponed _) then 1 else 0 }
      | .sendAgain _ => tally
      | .late .. => { tally with late := tally.late + 1 } }

/-- Lets random things happen, then brings everyone back, delivers every message, and has room for every edit. -/
def simulate (events : Nat) : ExceptT String Gen Simulation := do
  let server := Document.ofText (.ofString (← randomText 40))
  let mut simulation := { network := { doc := "doc", server }, drafts := #[server.draft] : Simulation }
  for time in [0:events] do
    simulation ← advance simulation (← randomEvent simulation.network time)
  for index in [0:simulation.network.peers.length] do
    simulation ← advance simulation (.reconnect index)
  repeat
    let waiting := simulation.network.peers.zipIdx.flatMap fun (peer, index) =>
      match peer.connection with
      | some { outbox := [], inbox := [], .. } =>
        if (peer.client.bind (·.sendAgain)).isSome then [Event.sendAgain index] else []
      | some { outbox, inbox, .. } =>
        (if outbox.isEmpty then [] else [Event.toServer index events true]) ++
          (if inbox.isEmpty then [] else [Event.toClient index])
      | none => []
    let some event := waiting[← below waiting.length]? | break
    simulation ← advance simulation event
  return simulation

def checkEnd (simulation : Simulation) : Except String Unit := do
  let { network := { server, peers, .. }, drafts, sent, .. } := simulation
  for peer in peers do
    let some client := peer.client | throw "a client never got the file"
    unless client.text = server.text do throw "a client's text differs from the server's"
    unless client.review = server.draft.review do throw "a client has other suggestions than the server"
    unless client.pending.isEmpty do throw "a client has edits that the server never confirmed"
    let accepted := server.log.countP (·.origin.session = peer.session)
    unless accepted = sent.getD peer.session 0 do
      throw s!"a client sent {sent.getD peer.session 0} edits and the log has {accepted}"
  unless drafts.size = server.revision + 1 do throw "the history has the wrong length"
  for revision in [0:drafts.size] do
    unless server.draftAt revision = drafts[revision]? do throw s!"the history has something else for revision {revision}"
  let { text, review, .. } := server.draft
  let (accepted, _) := server.acceptSuggestions "judge" 0 review.ids
  unless accepted.text = text && accepted.draft.review = [] do throw "not everything can be accepted"
  let (rejected, _) := server.rejectSuggestions "judge" 0 review.ids
  unless rejected.text.toString.toList = server.draft.original && rejected.draft.review = [] do
    throw "not everything can be rejected"

def simulations (runs events : Nat) : IO Bool := do
  let mut total : Tally := {}
  for run in [0:runs] do
    let outcome : Except String Tally := do
      let simulation ← Id.run ((simulate events).run.run' (mkStdGen run))
      checkEnd simulation
      return { simulation.tally with
        revisions := simulation.network.server.revision, clients := simulation.network.peers.length }
    match outcome with
    | .ok tally => total := total.add tally
    | .error reason =>
      IO.eprintln s!"FAILED simulation {run}: {reason}"
      return false
  IO.println s!"simulations: {runs} runs converged, with up to {total.clients} clients each"
  IO.println s!"  {total.edits} local edits, {total.revisions} revisions, {total.restores} restores, {total.decisions} decisions"
  IO.println s!"  {total.delivered} deliveries, {total.breaks} broken connections, {total.late} late messages, {total.postponed} edits put off"
  return true

end CollabTests
