/-!
# MD5 (RFC 1321)

`\pdfmdfivesum` gives this checksum of a file or a text.
-/

namespace Tex.PdfTex

/-- How far each step rotates; the steps of one round take turns with four distances. -/
private def distances : Array UInt32 := #[7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21]

/-- What each step adds: ⌊2³² · |sin i|⌋ for `i` from 1 to 64. -/
private def constants : Array UInt32 :=
  Array.ofFn fun (i : Fin 64) => (4294967296.0 * (Float.ofNat (i.val + 1)).sin.abs).floor.toUInt32

/-- The four bytes from `k` on as a number, the least significant one first. -/
private def wordAt (bytes : ByteArray) (k : Nat) : UInt32 :=
  (bytes.get! k).toUInt32 ||| (bytes.get! (k + 1)).toUInt32 <<< 8 ||| (bytes.get! (k + 2)).toUInt32 <<< 16
    ||| (bytes.get! (k + 3)).toUInt32 <<< 24

/-- Appends the `count` low bytes of a number, the least significant one first. -/
private def pushBytes (bytes : ByteArray) (n : UInt64) (count : Nat) : ByteArray :=
  count.fold (init := bytes) fun k _ bytes => bytes.push (n >>> (8 * k.toUInt64)).toUInt8

/-- The message with a 1 bit, zeros and its length in bits after it, which fill up the last block of 64 bytes. -/
private def padded (message : ByteArray) : ByteArray :=
  let bytes := message.push 0x80
  let zeros := (120 - bytes.size % 64) % 64
  pushBytes (bytes ++ ⟨Array.replicate zeros 0⟩) (8 * message.size.toUInt64) 8

private abbrev State := UInt32 × UInt32 × UInt32 × UInt32

/-- Works the block of 64 bytes at `start` into the state. -/
private def addBlock (bytes : ByteArray) (start : Nat) (state : State) : State := Id.run do
  let mut (a, b, c, d) := state
  for i in [0:64] do
    let (mixed, word) :=
      if i < 16 then (b &&& c ||| ~~~b &&& d, i)
      else if i < 32 then (d &&& b ||| ~~~d &&& c, (5 * i + 1) % 16)
      else if i < 48 then (b ^^^ c ^^^ d, (3 * i + 5) % 16)
      else (c ^^^ (b ||| ~~~d), 7 * i % 16)
    let sum := a + mixed + constants[i]! + wordAt bytes (start + 4 * word)
    let distance := distances[4 * (i / 16) + i % 4]!
    (a, b, c, d) := (d, b + (sum <<< distance ||| sum >>> (32 - distance)), b, c)
  return (state.1 + a, state.2.1 + b, state.2.2.1 + c, state.2.2.2 + d)

/-- The 16 bytes of a message's checksum. -/
def md5 (message : ByteArray) : ByteArray := Id.run do
  let bytes := padded message
  let mut state : State := (0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476)
  for block in [0:bytes.size / 64] do state := addBlock bytes (64 * block) state
  let (a, b, c, d) := state
  return [a, b, c, d].foldl (fun digest word => pushBytes digest word.toUInt64 4) .empty

end Tex.PdfTex
