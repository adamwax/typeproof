import Pdf.Bytes

namespace Pdf

/-- Applies the cipher RC4. The same steps encrypt and decrypt. -/
def rc4 (key data : ByteArray) : ByteArray :=
  if key.isEmpty then data else go (mix key) data 0 0 0 data.size
where
  /-- All bytes, in an order that follows from the key. -/
  mix (key : ByteArray) : ByteArray := Id.run do
    let mut order : ByteArray := ⟨.ofFn (n := 256) fun index => index.val.toUInt8⟩
    let mut second : UInt8 := 0
    for first in [0:256] do
      let byte := order.get! first
      second := second + byte + key.get! (first % key.size)
      order := (order.set! first (order.get! second.toNat)).set! second.toNat byte
    return order
  go (order data : ByteArray) (index : USize) (first second : UInt8) : (count : Nat) → ByteArray
    | 0 => data
    | count + 1 =>
      let first := first + 1
      let byte := quickGet order first.toUSize
      let second := second + byte
      let other := quickGet order second.toUSize
      let order := quickSet (quickSet order first.toUSize other) second.toUSize byte
      let data := quickSet data index (quickGet data index ^^^ quickGet order (byte + other).toUSize)
      go order data (index + 1) first second count

end Pdf
