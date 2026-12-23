import Std.Http
import Store.Sha1
import Net.Base64

namespace Net.WebSocket

open Std.Http

private def upgradeName : Header.Name := .mk "upgrade"
private def keyName : Header.Name := .mk "sec-websocket-key"
private def versionName : Header.Name := .mk "sec-websocket-version"

/-- The `Sec-WebSocket-Accept` value that answers a client's key (RFC 6455 §4.2.2). -/
def acceptValue (key : String) : String :=
  Base64.encode (Store.sha1 (key ++ "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").toUTF8)

inductive Handshake where
  | accepted (response : ByteArray)
  /-- The client speaks another version of the protocol. -/
  | wrongVersion
  | malformed (reason : String)

/-- Whether any of the comma-separated values of `name` is `token`. -/
private def listsToken (headers : Headers) (name : Header.Name) (token : String) : Bool :=
  (headers.getAll? name).getD #[] |>.any fun value =>
    (value.value.splitOn ",").any (·.trimAscii.toString.toLower == token)

/-- Checks a client's opening handshake (RFC 6455 §4.2.1). -/
def answer (head : Request.Head) : Handshake :=
  if head.method != .get || head.version != .v11 then
    .malformed "a WebSocket handshake is an HTTP/1.1 GET"
  else if !listsToken head.headers upgradeName "websocket" ||
      !listsToken head.headers .connection "upgrade" then
    .malformed "this address only answers WebSocket handshakes"
  else if ((head.headers.getAll? versionName).getD #[]).map (·.value) != #["13"] then
    .wrongVersion
  else
    match head.headers.getAll? keyName with
    | some #[key] =>
      if Base64.encodes16Bytes key.value then
        .accepted <| String.toUTF8 <| "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n" ++
          s!"Connection: Upgrade\r\nSec-WebSocket-Accept: {acceptValue key.value}\r\n\r\n"
      else .malformed "Sec-WebSocket-Key is not 16 bytes in base64"
    | _ => .malformed "Sec-WebSocket-Key must appear once"

end Net.WebSocket
