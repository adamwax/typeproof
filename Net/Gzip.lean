import Pdf.Checksum
import Pdf.Inflate
import Store.Bytes

namespace Net

/-- Where text that ends in a zero ends. -/
private def pastZero (data : ByteArray) (start : Nat) : Option Nat :=
  (data.findIdx? (· == 0) start).map (· + 1)

/-- Unpacks what is packed with `gzip` (RFC 1952), unless it is damaged or has more than `most` bytes. -/
def gunzip? (data : ByteArray) (most : Nat) : Option ByteArray := do
  guard (data[0]? == some 0x1f && data[1]? == some 0x8b && data[2]? == some 8)
  let flags := (← data[3]?).toNat
  let mut start := 10
  if flags.testBit 2 then start := start + 2 + (← data[start]?).toNat + 256 * (← data[start + 1]?).toNat
  if flags.testBit 3 then start := ← pastZero data start
  if flags.testBit 4 then start := ← pastZero data start
  if flags.testBit 1 then start := start + 2
  let { out, result := .ok bits } := Pdf.Flate.inflateFrom data start most | none
  let stop := (bits + 7) / 8
  let number (start : Nat) : UInt32 :=
    (List.range 4).foldr (init := 0) fun i value => value <<< 8 ||| (data[start + i]?.getD 0).toUInt32
  guard (stop + 8 == data.size && number stop == Pdf.crc32 out && number (stop + 4) == out.size.toUInt32)
  return out

end Net
