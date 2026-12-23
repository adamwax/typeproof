import Std.Http
import Net.Peer
import Net.Pieces
import Net.WebSocket.Connection
import Net.WebSocket.Handshake
import Store.Notes

/-!
An HTTP/1.1 server that can hand a connection over to WebSocket.

`Std.Http.Server` cannot do that: a handler must return a final response, a 1xx status becomes a 500,
and the socket stays private to its connection loop. This one runs its own loop over `Std.Async.TCP`
and leaves the protocol to `Std.Http.Protocol.H1.Machine`, which does no IO.
-/

namespace Net.Http

open Std.Async
open Std.Http (Header Headers Request Status)
open Std.Http.Protocol.H1 (Machine)
open TCP.Socket (Server)

structure Response where
  status : Status := .ok
  headers : Headers := .empty
  body : ByteArray := .empty

namespace Response

/-- Adds a header, or leaves the response alone if `value` cannot be one. -/
def withHeader (response : Response) (name : Header.Name) (value : String) : Response :=
  match Header.Value.ofString? value with
  | some value => { response with headers := response.headers.insert name value }
  | none => response

def ofBytes (mediaType : String) (body : ByteArray) (status : Status := .ok) : Response :=
  { status, body : Response }.withHeader .contentType mediaType

def text (body : String) (status : Status := .ok) : Response :=
  ofBytes "text/plain; charset=utf-8" body.toUTF8 status

/-- Sends the browser to `location` with a GET, whatever the request's method was. -/
def redirect (location : String) : Response :=
  { status := .seeOther : Response }.withHeader .location location

end Response

/--
An answer with a body that `produce` makes piece by piece, giving each to `send`. If it throws, the connection is cut, so
that nobody takes what was sent by then for all of it.
-/
structure Stream where
  response : Response
  produce : (send : ByteArray → Async Unit) → Async Unit

/-- What to do with a request, decided from its head alone, before any of its body is read. -/
inductive Action where
  | respond (response : Response)
  /--
  Reads the body and answers it. If it is longer than `limit`, the answer is 413, or what `refuse` makes of how it begins.
  That has to wait until all of it has arrived, because not every client reads an answer while it is still sending.
  -/
  | readBody (limit : Nat) (respond : ByteArray → Async Response) (refuse : Option (ByteArray → Async Response) := none)
  | stream (stream : Stream)
  /-- Reads the body like `readBody`, and answers it with a stream. -/
  | exchange (limit : Nat) (respond : ByteArray → Async Stream)
  /-- Completes the WebSocket handshake, and then lets `run` take over the connection. -/
  | openSocket (messageLimit : Nat)
      (run : WebSocket.Connection → Async (WebSocket.Message → Async Unit))
      (closed : WebSocket.Connection → Async Unit)

abbrev Handler := Request.Head → Async Action

private def headTimeout : Nat := 10000
private def idleTimeout : Nat := 60000
private def bodyTimeout : Nat := 30000

private def now : IO Header.Value := do
  let now ← Std.Time.Timestamp.now
  return .ofString! (Std.Time.DateTime.ofTimestamp now Std.Time.TimeZone.ZoneRules.UTC).toHTTPDateString

private def answer (machine : Machine .receiving) (response : Response) : Machine .receiving :=
  let machine := machine.setKnownSize (.fixed response.body.size)
  let machine :=
    if response.body.isEmpty then machine else machine.sendData #[{ data := response.body }]
  machine.send { status := response.status, headers := response.headers } |>.userClosedBody

/-- Closes the connection after `response`, for when input the client is still sending goes unread. -/
private def lastResponse (response : Response) : Response :=
  response.withHeader .connection "close"

private def hasBody (head : Request.Head) : Bool :=
  head.headers.contains .contentLength || head.headers.contains .transferEncoding

private def tooLarge (limit : Nat) : Response :=
  let most := if limit < 1048576 then s!"{limit / 1024} KB" else s!"{limit / 1048576} MB"
  lastResponse (.text s!"That is too large. This server takes up to {most}.\n" .payloadTooLarge)

/-- Reads the body of a request, and returns what `respond` or `refuse` makes of it. With `none`, the machine already holds
the answer. -/
private def readBody {α : Type} (peer : Peer) (machine : Machine .receiving) (head : Request.Head) (limit : Nat)
    (respond : ByteArray → α) (refuse : Option (ByteArray → α) := none) : Async (Machine .receiving × Option α) := do
  if refuse.isNone && ((head.headers.get? .contentLength).bind (·.value.toNat?)).any (limit < ·) then
    return (answer machine (tooLarge limit), none)
  let mut machine := machine.canContinue .«continue»
  let mut body : Pieces := {}
  let mut refused : Option α := none
  repeat
    let (pulled, chunk?) := machine.pullBody
    let (sent, output) := pulled.takeOutput
    machine := sent
    peer.send output.data
    match chunk? with
    | some chunk =>
      if refused.isNone then body := body.push chunk.chunk.data
      if limit < body.size then
        let some refuse := refuse | return (answer machine (tooLarge limit), none)
        refused := some (refuse body.start)
        body := {}
      if chunk.final then
        return (machine.takeEvents.1, refused <|> some (respond (body.after (.emptyWithCapacity body.size))))
    | none =>
      if machine.failed then return (machine, none)
      match ← peer.receive bodyTimeout with
      | some bytes => machine := machine.feed bytes
      | none => machine := machine.noMoreInput
  return (machine, none)

/-- Runs `action`, answering 500 if it throws. The client is not told why. -/
private def guarded (action : Async Response) : Async Response := do
  try action
  catch error =>
    Store.note s!"a request failed: {error}"
    return .text "Something went wrong on the server.\n" .internalServerError

private def sendStream (peer : Peer) (machine : Machine .receiving) (stream : Stream) : Async (Machine .receiving) := do
  let { status, headers, .. } := stream.response
  let sending ← IO.mkRef (machine.send { status, headers })
  stream.produce fun piece => do
    -- An empty piece would end the body.
    unless piece.isEmpty do
      let (sent, step) := ((← sending.get).sendData #[{ data := piece }]).step
      sending.set sent
      peer.send step.output.data
  return (← sending.get).userClosedBody

/-- Serves the requests on one connection until either side closes it. -/
private def serveRequests (handler : Handler) (peer : Peer) : Async Unit := do
  -- Every route has a limit of its own and says what it is, which the machine's answer would not.
  let mut machine : Machine .receiving := { config := { maxBodySize := 2 ^ 40, maxMessages := 1000 } }
  -- When the first byte of an unfinished request head arrived.
  let mut headStarted : Option Nat := none
  repeat
    machine := { machine with date := some (← now) }
    let (stepped, step) := machine.step
    machine := stepped
    peer.send step.output.data
    let mut request : Option Request.Head := none
    let mut wantsInput := false
    let mut finished := machine.halted
    for event in step.events do
      match event with
      | .endHeaders head => request := some head
      | .needMoreData _ => wantsInput := true
      | .close => finished := true
      | _ => pure ()
    if finished then break
    if let some head := request then
      headStarted := none
      let action ← try handler head catch error =>
        .respond <$> guarded (throw error)
      match action with
      | .respond response =>
        machine := answer machine (if hasBody head then lastResponse response else response)
      | .readBody limit respond refuse =>
        let (read, response?) ← readBody peer machine head limit respond refuse
        machine := read
        if let some response := response? then machine := answer machine (← guarded response)
      | .stream stream =>
        let response := if hasBody head then lastResponse stream.response else stream.response
        machine := ← sendStream peer machine { stream with response }
      | .exchange limit respond =>
        let (read, stream?) ← readBody peer machine head limit respond
        machine := read
        if let some stream := stream? then
          match ← try Except.ok <$> stream catch error => Except.error <$> guarded (throw error) with
          | .ok stream => machine := ← sendStream peer machine stream
          | .error response => machine := answer machine response
      | .openSocket messageLimit run closed =>
        match if hasBody head then .malformed "a handshake has no body" else WebSocket.answer head with
        | .malformed reason =>
          machine := answer machine (lastResponse (.text s!"{reason}\n" .badRequest))
        | .wrongVersion =>
          machine := answer machine <| (Response.text "Use WebSocket version 13.\n" .upgradeRequired)
            |>.withHeader (.mk "sec-websocket-version") "13" |>.withHeader (.mk "upgrade") "websocket"
        | .accepted response =>
          peer.send #[response]
          let input := machine.reader.input
          let received := input.array.extract input.idx input.array.size
          let connection ← WebSocket.Connection.new peer
          try
            let onMessage ← run connection
            connection.run received messageLimit onMessage
          finally
            closed connection
          return
    else if wantsInput then
      let now ← IO.monoMsNow
      let timeout := headStarted.elim idleTimeout fun started => started + headTimeout - now
      match ← peer.receive timeout with
      | some bytes =>
        machine := machine.feed bytes
        headStarted := headStarted <|> some (← IO.monoMsNow)
      | none => machine := machine.noMoreInput
  peer.endSending
  peer.awaitEnd

/-- More connections than this wait in the kernel's queue until one of these ends. -/
private def maxConnections : Nat := 2000

/-- Listens on `address`. The port the system chose is in `getSockName` if it was 0. -/
def listen (address : Std.Net.SocketAddress) : IO Server := do
  let server ← Server.mk
  server.bind address
  server.listen 1024
  server.noDelay
  return server

/-- Accepts connections until `stopping` is set and the server socket is closed. -/
def serve (server : Server) (handler : Handler) (stopping : IO.Ref Bool) : Async Unit := do
  let dog ← Watchdog.start
  let slots ← Std.Semaphore.new maxConnections
  while !(← stopping.get) do
    unless ← slots.tryAcquire do await (← slots.acquire)
    try
      let socket ← match ← server.tryAccept with
        | some socket => pure socket
        | none => server.accept
      background do
        try Peer.serving dog socket (serveRequests handler)
        catch _ => pure ()
        slots.release
    catch error =>
      slots.release
      unless ← stopping.get do
        Store.note s!"cannot accept a connection: {error}"
        sleep 200

end Net.Http
