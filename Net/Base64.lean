namespace Net.Base64

private def alphabet : String :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

private def digit (n : Nat) : Char :=
  Char.ofUInt8 (alphabet.toUTF8.get! (n % 64))

/-- Base64 with padding (RFC 4648 §4). -/
def encode (data : ByteArray) : String := Id.run do
  let mut out := ""
  for i in [0:data.size:3] do
    let byte (j : Nat) : Nat := if i + j < data.size then (data.get! (i + j)).toNat else 0
    let group := byte 0 * 65536 + byte 1 * 256 + byte 2
    out := out.push (digit (group / 262144)) |>.push (digit (group / 4096))
    out := out.push (if i + 1 < data.size then digit (group / 64) else '=')
    out := out.push (if i + 2 < data.size then digit group else '=')
  return out

private def value? (c : Char) : Option UInt32 :=
  if c.isUpper then some (c.val - 'A'.val)
  else if c.isLower then some (c.val - 'a'.val + 26)
  else if c.isDigit then some (c.val - '0'.val + 52)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

/-- The bytes that a text stands for. The padding may be missing. -/
def decode? (text : String) : Option ByteArray :=
  go (text.dropEndWhile (· == '=')).copy.toUTF8 0 0 0 .empty
where
  /-- Goes on after `count` letters of a group of four, whose values are in `group`. -/
  go (letters : ByteArray) (index count : Nat) (group : UInt32) (out : ByteArray) : Option ByteArray :=
    if h : index < letters.size then
      match value? (.ofUInt8 letters[index]) with
      | none => none
      | some value =>
        let group := group * 64 + value
        if count < 3 then go letters (index + 1) (count + 1) group out
        else go letters (index + 1) 0 0 (out.push (group >>> 16).toUInt8 |>.push (group >>> 8).toUInt8 |>.push group.toUInt8)
    else match count with
      | 0 => some out
      | 1 => none
      | 2 => some (out.push (group >>> 4).toUInt8)
      | _ => some (out.push (group >>> 10).toUInt8 |>.push (group >>> 2).toUInt8)
  termination_by letters.size - index

/-- Whether `s` could be the encoding of exactly 16 bytes. -/
def encodes16Bytes (s : String) : Bool :=
  s.length == 24 && s.endsWith "==" && (s.toList.take 22).all (alphabet.contains ·)

end Net.Base64
