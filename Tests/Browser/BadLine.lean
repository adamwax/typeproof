import Std.Async
import Std.Data.HashMap
import Std.Sync.Mutex

/-!
A bad connection to a server. It has an address of its own, which stays the same when the server comes
back on another port.
-/

namespace Tests.Browser

open Std.Async
open TCP.Socket (Client Server)

/-- One connection that goes through it. -/
private structure Link where
  near : Client
  far : Client
  /-- Nothing gets through any more, and neither side is told. -/
  isSilent : IO.Ref Bool

private def Link.cut (link : Link) : BaseIO Unit := do
  discard link.near.close.toBaseIO
  discard link.far.close.toBaseIO

structure BadLine where
  private mk ::
  address : String
  /-- The port of the server, while it runs. -/
  port : IO.Ref (Option UInt16)
  private links : Std.Mutex (Nat × Std.HashMap Nat Link)

namespace BadLine

private def home (port : UInt16) : Std.Net.SocketAddress :=
  .v4 { addr := .ofParts 127 0 0 1, port }

/-- Hands on what one side sends, up to a tenth of a second late. -/
private def carry (link : Link) (sender receiver : Client) : Async Unit := do
  repeat
    let some bytes ← sender.recv? 65536 | break
    sleep (.ofNat (← IO.rand 1 100))
    unless ← link.isSilent.get do receiver.send bytes
  unless ← link.isSilent.get do receiver.shutdown

private def connect (line : BadLine) (near : Client) : Async Unit := do
  let link : Link := { near, far := ← Client.mk, isSilent := ← IO.mkRef false }
  let id ← line.links.atomically <| modifyGet fun (next, links) => (next, next + 1, links.insert next link)
  try
    if let some port ← line.port.get then
      link.far.connect (home port)
      link.far.noDelay
      discard <| Async.concurrently (carry link link.near link.far) (carry link link.far link.near)
  catch _ => pure ()
  line.links.atomically <| modify fun (next, links) => (next, links.erase id)
  link.cut

/-- Opens a line to a server that starts later. -/
def new : IO BadLine := do
  let entrance ← Server.mk
  entrance.bind (home 0)
  entrance.listen 128
  entrance.noDelay
  let line : BadLine := {
    address := s!"http://127.0.0.1:{(← entrance.getSockName).port}"
    port := ← IO.mkRef none
    links := ← Std.Mutex.new (0, {}) }
  let accepting : Async Unit := do
    repeat
      let near ← entrance.accept
      background (line.connect near)
  discard accepting.asTask
  return line

/-- Each connection with a chance of one in `odds`. -/
private def pick (line : BadLine) (odds : Nat) : IO (Array Link) := do
  let (_, links) ← line.links.atomically get
  links.valuesArray.filterM fun _ => return (← IO.rand 1 odds) == 1

/-- Breaks each connection with a chance of one in `odds`. -/
def cut (line : BadLine) (odds : Nat) : IO Unit := do
  for link in ← line.pick odds do link.cut

/-- Lets nothing through some connections any more. Neither side is told until the action that this returns
breaks them. -/
def mute (line : BadLine) (odds : Nat) : IO (IO Unit) := do
  let muted ← line.pick odds
  for link in muted do link.isSilent.set true
  return muted.forM fun link => link.cut

end BadLine

end Tests.Browser
