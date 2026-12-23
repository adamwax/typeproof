import Std.Async
import Std.Data.TreeMap

namespace Net

open Std.Async
open TCP.Socket (Client)

/--
The connections that have deadlines. One task checks all of them every second, because a timer for
each read and write would go through the event loop's lock several times, and under load those trips
keep the server from accepting new connections.
-/
structure Watchdog where
  private mk ::
  private checks : Std.Mutex (Nat × Std.TreeMap Nat (Nat → BaseIO Unit))

namespace Watchdog

private def checkAll (dog : Watchdog) : BaseIO Unit := do
  let now ← IO.monoMsNow
  let (_, checks) ← dog.checks.atomically get
  for (_, check) in checks do
    check now

/-- Starts watching. -/
def start : IO Watchdog := do
  let dog : Watchdog := { checks := ← Std.Mutex.new (0, {}) }
  let watching : Async Unit := do
    repeat
      sleep 1000
      dog.checkAll
  discard watching.asTask
  return dog

/-- Calls `check` about once a second with the time, until the returned action is run. -/
def add (dog : Watchdog) (check : Nat → BaseIO Unit) : BaseIO (BaseIO Unit) :=
  dog.checks.atomically do
    let (id, checks) ← get
    set (id + 1, checks.insert id check)
    return dog.checks.atomically <| modify fun (next, checks) => (next, checks.erase id)

end Watchdog

/-- The other end of a connection. -/
structure Peer where
  private mk ::
  socket : Client
  /-- The times, on the monotonic clock, by which the read and the write under way must finish. -/
  private readBy : IO.Ref (Option Nat)
  private writeBy : IO.Ref (Option Nat)
  /--
  Runs when a read is late. It may move the deadline; otherwise the connection is closed. It usually refers to the peer,
  which refers to it, so `serving` clears it in the end: Lean never frees a cycle.
  -/
  private onLateRead : IO.Ref (BaseIO Bool)

namespace Peer

/-- Closes the connection at once. A read or write under way fails. -/
def close (peer : Peer) : BaseIO Unit :=
  discard peer.socket.close.toBaseIO

private def check (peer : Peer) (now : Nat) : BaseIO Unit := do
  let isLate (deadline : Option Nat) : Bool := deadline.any (· < now)
  if isLate (← peer.writeBy.get) then
    peer.close
  else if isLate (← peer.readBy.get) then
    unless ← (← peer.onLateRead.get) do
      peer.close

/-- Runs `serve` with the other end of `socket`, and closes the connection when it is done. -/
def serving (dog : Watchdog) (socket : Client) (serve : Peer → Async Unit) : Async Unit := do
  let peer : Peer := {
    socket
    readBy := ← IO.mkRef none
    writeBy := ← IO.mkRef none
    onLateRead := ← IO.mkRef (pure false) }
  let forget ← dog.add peer.check
  try serve peer
  finally
    forget
    peer.onLateRead.set (pure false)
    peer.close

/-- Allows the read under way `timeout` more milliseconds from now. -/
def extendRead (peer : Peer) (timeout : Nat) : BaseIO Unit := do
  peer.readBy.set (some ((← IO.monoMsNow) + timeout))

/-- Makes `late` run when a read takes too long. The connection survives if it returns `true`. -/
def whenReadIsLate (peer : Peer) (late : BaseIO Bool) : BaseIO Unit :=
  peer.onLateRead.set late

/--
Waits for input, for about `timeout` milliseconds. Returns `none` once there is no more, whether the
peer finished, vanished, or was too slow.
-/
def receive (peer : Peer) (timeout : Nat) : Async (Option ByteArray) := do
  peer.extendRead timeout
  let received ← try peer.socket.recv? 65536 catch _ => pure none
  peer.readBy.set none
  return received

/-- The most that has to leave within one write timeout, so slow but steady readers are kept. -/
private def pieceSize : Nat := 262144

private def writeTimeout : Nat := 30000

private def sendPiece (peer : Peer) (pieces : Array ByteArray) : Async Unit := do
  peer.writeBy.set (some ((← IO.monoMsNow) + writeTimeout))
  peer.socket.sendAll pieces
  peer.writeBy.set none

/-- Sends `chunks` in order. Throws if the peer is gone or stops reading. -/
def send (peer : Peer) (chunks : Array ByteArray) : Async Unit := do
  if chunks.foldl (· + ·.size) 0 ≤ pieceSize then
    unless chunks.isEmpty do peer.sendPiece chunks
  else
    for chunk in chunks do
      for start in [0:chunk.size:pieceSize] do
        peer.sendPiece #[chunk.extract start (start + pieceSize)]

/-- Tells the peer that nothing more will be sent. -/
def endSending (peer : Peer) : Async Unit := do
  try peer.socket.shutdown catch _ => pure ()

/--
Discards input until the peer closes its side too, for at most a few seconds. Closing a socket with
unread input makes the kernel reset the connection, which can destroy the last bytes sent before the
peer reads them.
-/
def awaitEnd (peer : Peer) : Async Unit := do
  let deadline := (← IO.monoMsNow) + 3000
  repeat
    let now ← IO.monoMsNow
    if deadline ≤ now then break
    if (← peer.receive (deadline - now)).isNone then break

end Peer

end Net
