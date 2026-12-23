import Collab.Client
import Collab.Document

/-!
One open file, the clients that edit it, and the connections between them. The clients and the server
run the same functions here as in the browser and on the real server. A message waits until an event
delivers it, so a list of events is one possible order of everything that can happen.
-/

namespace Collab

/-- Whether the server sends edits on a connection after this message. -/
def ClientMessage.subscribes : ClientMessage → Bool
  | .openDoc _ | .resume .. => true
  | _ => false

/-- A connection to the server, with the messages on their way in each direction, oldest first. -/
structure Connection where
  subscribed : Bool := false
  outbox : List ClientMessage
  inbox : List ServerMessage := []

namespace Connection

def send (connection : Connection) (message : Option ClientMessage) : Connection :=
  { connection with outbox := connection.outbox ++ message.toList }

/-- The server sends an edit, if the file is open on this connection. -/
def hear (connection : Connection) (message : ServerMessage) : Connection :=
  if connection.subscribed then { connection with inbox := connection.inbox ++ [message] }
  else connection

end Connection

/--
A client. `late` holds what it had sent on connections that it lost since. The server may still get
any of it, at any time and in any order, more than once, or never.
-/
structure Peer where
  user : UserId
  session : SessionId
  client : Option Client := none
  connection : Option Connection
  late : List ClientMessage := []

namespace Peer

/-- Where an edit in a message from this client comes from. -/
def origin (peer : Peer) (time : Time) : Origin where
  author := peer.user
  session := peer.session
  time

def send (peer : Peer) (message : Option ClientMessage) : Peer :=
  { peer with connection := peer.connection.map (·.send message) }

/-- The user edits, online or not. An edit that does not fit the text does nothing. -/
def edit (peer : Peer) (edit : Submission) : Peer :=
  match peer.client.bind (·.edit edit) with
  | some update => { peer with client := some update.client }.send update.send
  | none => peer

/-- The server tells this client about an accepted edit. -/
def hear (peer : Peer) (id : DocId) (revision : Revision) (entry : Entry) : Peer :=
  { peer with connection := peer.connection.map (·.hear (entry.announce id revision peer.session)) }

/-- The client gets the oldest message from the server. Fails when the client rejects it. -/
def receive (peer : Peer) : Option Peer :=
  match peer.connection with
  | some { subscribed, outbox, inbox := message :: inbox } =>
    let peer := { peer with connection := some { subscribed, outbox, inbox } }
    match peer.client, message with
    | some client, message => (client.receive message).map fun update =>
      { peer with client := some update.client }.send update.send
    | none, .snapshot doc revision text review =>
      some { peer with client := some { doc, user := peer.user, revision, base := .of (.ofString text) review } }
    | none, _ => none
  | _ => some peer

/-- The client sends the edit again that the server could not save. -/
def sendAgain (peer : Peer) : Peer := peer.send (peer.client.bind (·.sendAgain))

/-- The connection breaks. Nothing on it reaches the client any more. -/
def disconnect (peer : Peer) : Peer :=
  match peer.connection with
  | some connection => { peer with connection := none, late := peer.late ++ connection.outbox }
  | none => peer

def reconnect (peer : Peer) (id : DocId) : Peer :=
  match peer.connection, peer.client with
  | some _, _ => peer
  | none, some client =>
    let (client, first) := client.resume peer.session
    { peer with client, connection := some { outbox := [first] } }
  | none, none => { peer with connection := some { outbox := [.openDoc id] } }

end Peer

inductive Event where
  | join (user : UserId) (session : SessionId)
  | edit (peer : Nat) (edit : Submission)
  | disconnect (peer : Nat)
  | reconnect (peer : Nat)
  /-- The server gets the oldest message on a client's connection. An edit in it is only saved if there `isRoom` on the disk. -/
  | toServer (peer : Nat) (time : Time) (isRoom : Bool)
  /-- A client sends an edit again that the server could not save. -/
  | sendAgain (peer : Nat)
  /-- The server gets a message from a connection that the client has lost. Without room for it, it is as if it never came. -/
  | late (peer message : Nat) (time : Time)
  /-- A client gets the oldest message from the server. -/
  | toClient (peer : Nat)
  /-- Someone restores an old revision. -/
  | restore (user : UserId) (time : Time) (revision : Revision)
  /-- Someone decides about suggestions. -/
  | accept (user : UserId) (time : Time) (which : List SuggestionId)
  | reject (user : UserId) (time : Time) (which : List SuggestionId)
  /-- Someone takes back such a decision. -/
  | reopen (user : UserId) (time : Time) (revision : Revision)

structure Network where
  doc : DocId
  server : Document
  peers : List Peer := []

namespace Network

/-- Everyone who has the file open hears about an accepted edit. -/
def announce (network : Network) : Option Entry → Network
  | some entry =>
    { network with peers := network.peers.map (·.hear network.doc network.server.revision entry) }
  | none => network

def toServer (network : Network) (index : Nat) (time : Time) (isRoom : Bool) : Option Network :=
  match network.peers[index]? with
  | none => some network
  | some peer =>
    match peer.connection with
    | some { subscribed, outbox := message :: outbox, inbox } =>
      let answer (messages : List ServerMessage) : List Peer :=
        let connection := { subscribed := subscribed || message.subscribes, outbox, inbox := inbox ++ messages }
        network.peers.set index { peer with connection := some connection }
      match network.server.receive network.doc (peer.origin time) message with
      | (_, none) => none
      | (server, some { messages, entry }) =>
        if entry.isSome && !isRoom then some { network with peers := answer (messages ++ [.postponed (some network.doc)]) }
        else some ({ network with server, peers := answer messages }.announce entry)
    | _ => some network

def late (network : Network) (index message : Nat) (time : Time) : Option Network :=
  match network.peers[index]? with
  | none => some network
  | some peer =>
    match peer.late[message]? with
    | none => some network
    | some message =>
      match network.server.receive network.doc (peer.origin time) message with
      | (_, none) => none
      | (server, some reply) => some ({ network with server }.announce reply.entry)

def toClient (network : Network) (index : Nat) : Option Network :=
  match network.peers[index]? with
  | none => some network
  | some peer => peer.receive.map fun peer =>
    { network with peers := network.peers.set index peer }

def update (network : Network) (index : Nat) (change : Peer → Peer) : Network :=
  match network.peers[index]? with
  | none => network
  | some peer => { network with peers := network.peers.set index (change peer) }

/-- The server changes the file by itself, because someone has asked for it. -/
def amend (network : Network) (change : Document → Document × Option Entry) : Network :=
  let (server, entry) := change network.server
  { network with server }.announce entry

/-- Fails when the server or a client rejects a message. An event that cannot happen does nothing. -/
def step (network : Network) : Event → Option Network
  | .join user session =>
    if session ≠ "" ∧ ∀ peer ∈ network.peers, peer.session ≠ session then
      let peer : Peer := { user, session, connection := some { outbox := [.openDoc network.doc] } }
      some { network with peers := peer :: network.peers }
    else some network
  | .edit index edit => some (network.update index (·.edit edit))
  | .disconnect index => some (network.update index (·.disconnect))
  | .reconnect index => some (network.update index (·.reconnect network.doc))
  | .toServer index time isRoom => network.toServer index time isRoom
  | .sendAgain index => some (network.update index (·.sendAgain))
  | .late index message time => network.late index message time
  | .toClient index => network.toClient index
  | .restore user time revision => some (network.amend (·.restore user time revision))
  | .accept user time which => some (network.amend (·.acceptSuggestions user time which))
  | .reject user time which => some (network.amend (·.rejectSuggestions user time which))
  | .reopen user time revision => some (network.amend (·.reopen user time revision))

def run (network : Network) (events : List Event) : Option Network :=
  events.foldlM step network

end Network

end Collab
