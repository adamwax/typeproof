import Net.Peer
import Net.WebSocket.Receiver

namespace Net.WebSocket

open Std.Async
open Store (pushBigEndian)

/-- What waits to be sent. -/
private structure Outbox where
  /-- The latest is first. Several threads share this, and then an array would be copied to add to it. -/
  frames : List ByteArray := []
  bytes : Nat := 0
  /-- A task is sending, and will come back for whatever is added to `frames`. -/
  sending : Bool := false
  /-- The last frame ever is in `frames` or already sent, or the connection broke. -/
  closed : Bool := false

/-- The server's side of an open WebSocket. -/
structure Connection where
  private mk ::
  private peer : Peer
  private outbox : Std.Mutex Outbox

/-- A message a client sent. -/
inductive Message where
  | text (content : String)
  | binary (content : ByteArray)

namespace Connection

def new (peer : Peer) : BaseIO Connection :=
  return { peer, outbox := ← Std.Mutex.new {} }

/-- A client that falls this many bytes behind is disconnected, since the queue lives in memory. -/
private def maxQueuedBytes : Nat := 32 * 1024 * 1024

/-- Without input for this long the client is pinged, and after as long again it is given up. -/
private def heartbeat : Nat := 30000

/-- Drops the connection without a closing handshake. -/
def abort (connection : Connection) : BaseIO Unit := do
  connection.outbox.atomically <| modify ({ · with frames := [], bytes := 0, closed := true })
  connection.peer.close

/-- Takes everything queued, or marks the sending task as finished if nothing is. -/
private def takeQueued (connection : Connection) : BaseIO Outbox :=
  connection.outbox.atomically <| modifyGet fun outbox =>
    (outbox, if outbox.frames.isEmpty then { outbox with sending := false }
      else { outbox with frames := [], bytes := 0 })

private def drain (connection : Connection) : Async Unit := do
  repeat
    let taken ← connection.takeQueued
    if taken.frames.isEmpty then
      if taken.closed then connection.peer.endSending
      break
    try connection.peer.send taken.frames.toArray.reverse
    catch _ =>
      connection.abort
      break

/-- Queues a frame and returns at once. Frames go out in the order they were queued. -/
private def push (connection : Connection) (frame : Frame) : BaseIO Unit := do
  let bytes := frame.encode
  let (start, overflow) ← connection.outbox.atomically <| modifyGet fun outbox =>
    if outbox.closed then ((false, false), outbox)
    else if maxQueuedBytes < outbox.bytes + bytes.size then ((false, true), outbox)
    else ((!outbox.sending, false), { outbox with
      frames := bytes :: outbox.frames
      bytes := outbox.bytes + bytes.size
      sending := true
      closed := frame.opcode == .close })
  if start then discard connection.drain.asTask.toBaseIO
  if overflow then connection.abort

/-- Queues a binary message. Does nothing once the connection is closing. -/
def send (connection : Connection) (message : ByteArray) : BaseIO Unit :=
  connection.push { opcode := .binary, payload := message }

def sendText (connection : Connection) (message : String) : BaseIO Unit :=
  connection.push { opcode := .text, payload := message.toUTF8 }

/-- Starts the closing handshake once everything queued so far is sent. -/
def close (connection : Connection) (code : UInt16) (reason : String := "") : BaseIO Unit :=
  connection.push {
    opcode := .close
    payload := pushBigEndian .empty code.toNat 2 ++ reason.toUTF8 }

/--
Handles messages one at a time until either side closes. `received` is whatever arrived after the
handshake, and `limit` is the size of the largest message accepted.
-/
def run (connection : Connection) (received : ByteArray) (limit : Nat)
    (onMessage : Message → Async Unit) : Async Unit := do
  let pinged ← IO.mkRef false
  connection.peer.whenReadIsLate do
    if ← pinged.get then return false
    pinged.set true
    connection.push { opcode := .ping, payload := .empty }
    connection.peer.extendRead heartbeat
    return true
  let mut receiver : Receiver := { limit, input := received }
  let mut closing := false
  repeat
    let (event, rest) := receiver.next
    receiver := rest
    match event with
    | .text content => onMessage (.text content)
    | .binary content => onMessage (.binary content)
    | .ping payload => connection.push { opcode := .pong, payload }
    | .pong => pure ()
    | .close code? =>
      match code? with
      | some code => connection.close code
      | none => connection.push { opcode := .close, payload := .empty }
      closing := true
      break
    | .failed code reason =>
      connection.close code reason
      closing := true
      break
    | .needsInput =>
      match ← connection.peer.receive heartbeat with
      | some bytes =>
        receiver := receiver.feed bytes
        pinged.set false
      | none => break
  if closing then
    connection.peer.whenReadIsLate (pure false)
    connection.peer.awaitEnd
  connection.abort

end Connection

end Net.WebSocket
