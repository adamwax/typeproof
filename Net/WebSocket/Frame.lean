import Store.Bytes

namespace Net.WebSocket

open Store (pushBigEndian readBigEndian)

/-- The frame types of RFC 6455 §5.2. -/
inductive Opcode where
  | continuation
  | text
  | binary
  | close
  | ping
  | pong
deriving Repr, DecidableEq, Inhabited

def Opcode.toBits : Opcode → UInt8
  | .continuation => 0x0
  | .text => 0x1
  | .binary => 0x2
  | .close => 0x8
  | .ping => 0x9
  | .pong => 0xa

def Opcode.ofBits? (bits : UInt8) : Option Opcode :=
  if bits = 0x0 then some .continuation
  else if bits = 0x1 then some .text
  else if bits = 0x2 then some .binary
  else if bits = 0x8 then some .close
  else if bits = 0x9 then some .ping
  else if bits = 0xa then some .pong
  else none

def Opcode.isControl : Opcode → Bool
  | .close | .ping | .pong => true
  | .continuation | .text | .binary => false

/-- A frame with its payload unmasked. -/
structure Frame where
  final : Bool := true
  opcode : Opcode
  payload : ByteArray
deriving Inhabited

/-! The status codes of RFC 6455 §7.4.1 that the server sends. -/
namespace CloseCode

def normal : UInt16 := 1000
def goingAway : UInt16 := 1001
def protocolError : UInt16 := 1002
def unsupportedData : UInt16 := 1003
def invalidText : UInt16 := 1007
def policyViolation : UInt16 := 1008
def messageTooBig : UInt16 := 1009

/-- Whether a peer may put `code` in a close frame (RFC 6455 §7.4). -/
def isAllowed (code : UInt16) : Bool :=
  (1000 ≤ code && code ≤ 1003) || (1007 ≤ code && code ≤ 1014) || (3000 ≤ code && code ≤ 4999)

end CloseCode

/-- How many bytes follow the 7-bit length field `length` belongs in. -/
def extendedLengthBytes (length : Nat) : Nat :=
  if length < 126 then 0 else if length < 65536 then 2 else 8

/-- The bytes of a frame before its masking key or payload. -/
def encodeHeader (final : Bool) (opcode : Opcode) (masked : Bool) (length : Nat) : ByteArray :=
  let extension := extendedLengthBytes length
  let shortLength := if extension = 0 then length else if extension = 2 then 126 else 127
  let first := (if final then 0x80 else 0) ||| opcode.toBits
  let second := (if masked then 0x80 else 0) ||| shortLength.toUInt8
  pushBigEndian (ByteArray.empty.push first |>.push second) length extension

/-- A server's frame, which is never masked (RFC 6455 §5.1). -/
def Frame.encode (frame : Frame) : ByteArray :=
  encodeHeader frame.final frame.opcode false frame.payload.size ++ frame.payload

theorem _root_.ByteArray.size_set {data : ByteArray} {i : Nat} {h : i < data.size} {byte : UInt8} :
    (data.set i byte h).size = data.size := by
  rw [← ByteArray.size_data, ByteArray.data_set, Array.size_set, ByteArray.size_data]

/--
XORs `data` from index `i` on with the four key bytes in turn, which both applies and removes a
mask (RFC 6455 §5.3).
-/
def applyMask (k0 k1 k2 k3 : UInt8) (data : ByteArray) (i : Nat := 0) : ByteArray :=
  if h : i < data.size then
    applyMask k1 k2 k3 k0 (data.set i (data[i] ^^^ k0)) (i + 1)
  else
    data
termination_by data.size - i
decreasing_by rw [ByteArray.size_set]; omega

/-- What the bytes received so far amount to. -/
inductive Parsed where
  /-- A prefix of a frame. The whole frame needs the data to have at least `size` bytes. -/
  | incomplete (size : Nat)
  /-- A frame that ends at index `stop`. -/
  | frame (frame : Frame) (stop : Nat)
  /-- Bytes no client may send. The connection fails with this status code. -/
  | failed (code : UInt16) (reason : String)
deriving Inhabited

/--
Parses the client frame at `start`, whose payload may be at most `limit` bytes. Errors are reported
as soon as the header shows them, before the payload arrives.
-/
def parse (data : ByteArray) (start limit : Nat) : Parsed :=
  if data.size < start + 2 then .incomplete (start + 2)
  else
    let first := data[start]!
    let second := data[start + 1]!
    if first &&& 0x70 ≠ 0 then .failed CloseCode.protocolError "reserved bits are set"
    else match Opcode.ofBits? (first &&& 0x0f) with
    | none => .failed CloseCode.protocolError "unknown opcode"
    | some opcode =>
      let final := first &&& 0x80 != 0
      let shortLength := (second &&& 0x7f).toNat
      if second &&& 0x80 = 0 then .failed CloseCode.protocolError "client frames must be masked"
      else if opcode.isControl && (!final || 125 < shortLength) then
        .failed CloseCode.protocolError "control frames must be short and unfragmented"
      else
        let extension := if shortLength < 126 then 0 else if shortLength = 126 then 2 else 8
        let key := start + 2 + extension
        if data.size < key then .incomplete key
        else
          let length := if extension = 0 then shortLength else readBigEndian data (start + 2) extension
          if extendedLengthBytes length ≠ extension then
            .failed CloseCode.protocolError "the length is not in its shortest form"
          else if limit < length then .failed CloseCode.messageTooBig "the message is too big"
          else
            let stop := key + 4 + length
            if data.size < stop then .incomplete stop
            else
              let payload := applyMask data[key]! data[key + 1]! data[key + 2]! data[key + 3]!
                (data.extract (key + 4) stop)
              .frame { final, opcode, payload } stop

/-- A parsed frame lies within the data and is not empty, so parsing always makes progress. -/
theorem parse_stop {data : ByteArray} {start limit stop : Nat} {frame : Frame}
    (h : parse data start limit = .frame frame stop) : start < stop ∧ stop ≤ data.size := by
  revert h
  fun_cases parse data start limit
  case case10 => intro h; injection h; omega
  all_goals intro h; injection h

end Net.WebSocket
