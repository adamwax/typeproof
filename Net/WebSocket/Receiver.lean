import Net.Pieces
import Net.WebSocket.Frame

namespace Net.WebSocket

open Store (readBigEndian)

/-- What a client sent, with fragments joined and control frames taken out from between them. -/
inductive Event where
  | text (content : String)
  | binary (content : ByteArray)
  | ping (payload : ByteArray)
  | pong
  | close (code : Option UInt16)
  | failed (code : UInt16) (reason : String)
  /-- Nothing is complete until more bytes arrive. -/
  | needsInput
deriving Inhabited

/-- The receiving side of a connection. -/
structure Receiver where
  /-- The largest message accepted, counting all of its fragments. -/
  limit : Nat
  input : ByteArray := .empty
  /-- How much of `input` was already parsed. -/
  position : Nat := 0
  /-- The size that `input` must have before it can hold the whole of the next frame. -/
  needed : Nat := 0
  /-- What arrived after `input`, until there is as much as needed. -/
  later : Pieces := {}
  /-- The type and the content so far of a message whose last fragment has not arrived. -/
  unfinished : Option (Opcode × ByteArray) := none

def Receiver.feed (receiver : Receiver) (data : ByteArray) : Receiver :=
  let later := receiver.later.push data
  if receiver.input.size + later.size < receiver.needed then { receiver with later }
  else { receiver with
    input := later.after (receiver.input.extract receiver.position receiver.input.size)
    position := 0
    needed := 0
    later := {} }

private def message (opcode : Opcode) (content : ByteArray) : Event :=
  if opcode = .text then
    match String.fromUTF8? content with
    | some text => .text text
    | none => .failed CloseCode.invalidText "a text message is not UTF-8"
  else
    .binary content

/-- Reads a close frame's payload (RFC 6455 §5.5.1). -/
private def closing (payload : ByteArray) : Event :=
  if payload.size = 0 then .close none
  else if payload.size = 1 then .failed CloseCode.protocolError "a close code is two bytes"
  else
    let code := (readBigEndian payload 0 2).toUInt16
    if !CloseCode.isAllowed code then .failed CloseCode.protocolError "the close code is not allowed"
    else if (String.fromUTF8? (payload.extract 2 payload.size)).isNone then
      .failed CloseCode.invalidText "the close reason is not UTF-8"
    else .close (some code)

/-- Takes the next event out of the input. After `failed` or `close` the input means nothing. -/
def Receiver.next (receiver : Receiver) : Event × Receiver :=
  let started := receiver.unfinished.elim 0 (·.2.size)
  match _parsed : parse receiver.input receiver.position (receiver.limit - started) with
  | .incomplete needed => (.needsInput, { receiver with needed })
  | .failed code reason => (.failed code reason, receiver)
  | .frame frame stop =>
    let receiver := { receiver with position := stop }
    match frame.opcode, receiver.unfinished with
    | .ping, _ => (.ping frame.payload, receiver)
    | .pong, _ => (.pong, receiver)
    | .close, _ => (closing frame.payload, receiver)
    | .continuation, none =>
      (.failed CloseCode.protocolError "a continuation without a message to continue", receiver)
    | .continuation, some (opcode, content) =>
      let receiver := { receiver with unfinished := none }
      let content := content ++ frame.payload
      if frame.final then (message opcode content, receiver)
      else Receiver.next { receiver with unfinished := some (opcode, content) }
    | _, some _ => (.failed CloseCode.protocolError "a message inside a fragmented message", receiver)
    | opcode, none =>
      if frame.final then (message opcode frame.payload, receiver)
      else Receiver.next { receiver with unfinished := some (opcode, frame.payload) }
termination_by receiver.input.size - receiver.position
decreasing_by all_goals have := parse_stop _parsed; omega

end Net.WebSocket
