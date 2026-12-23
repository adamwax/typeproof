import Pdf.Bytes

/-! SHA-512 and SHA-384 (FIPS 180-4). -/

namespace Pdf.Sha512

/-- The primes below a number. -/
def primes (limit : Nat) : Array Nat :=
  (Array.range limit).filter fun number => 2 ≤ number && (List.range number).all fun divisor => divisor < 2 || number % divisor != 0

/-- The first 64 bits behind the point of a number's square root, or of its cube root if `degree` is 3. -/
def rootBits (degree number : Nat) : UInt64 :=
  let power := number <<< (64 * degree)
  let root := (List.range 70).foldr (init := 0) fun bit root =>
    if (root + 2 ^ bit) ^ degree ≤ power then root + 2 ^ bit else root
  root.toUInt64

/-- What the 80 rounds add. Few files ask for a hash, so this waits until one does. -/
def constants : Thunk (Array UInt64) := .mk fun _ => (primes 410).map (rootBits 3)

@[inline] def turn (value count : UInt64) : UInt64 := value >>> count ||| value <<< (64 - count)

/-- The words that a block of 128 bytes gives the rounds. -/
def schedule (data : ByteArray) (start : Nat) : Array UInt64 := Id.run do
  let mut words := (Array.range 16).map fun index =>
    (word32 data (start + 8 * index)).toUInt64 <<< 32 ||| (word32 data (start + 8 * index + 4)).toUInt64
  for index in [16:80] do
    let early := words[index - 15]!
    let late := words[index - 2]!
    words := words.push (words[index - 16]! + words[index - 7]!
      + (turn early 1 ^^^ turn early 8 ^^^ early >>> 7) + (turn late 19 ^^^ turn late 61 ^^^ late >>> 6))
  return words

def rounds (words constants : Array UInt64) (a b c d e f g h : UInt64) (round : Nat) : Array UInt64 :=
  if round < 80 then
    let first := h + (turn e 14 ^^^ turn e 18 ^^^ turn e 41) + (e &&& f ^^^ ~~~e &&& g) + constants[round]! + words[round]!
    let second := (turn a 28 ^^^ turn a 34 ^^^ turn a 39) + (a &&& b ^^^ a &&& c ^^^ b &&& c)
    rounds words constants (first + second) a b c (d + first) e f g (round + 1)
  else #[a, b, c, d, e, f, g, h]
termination_by 80 - round

/-- Hashes data from a state that follows from eight primes, and keeps some bytes of the last one. -/
def hash (primes : Array Nat) (size : Nat) (data : ByteArray) : ByteArray := Id.run do
  let bits := 8 * data.size
  let length : ByteArray := ⟨(Array.range 16).map fun index => (bits >>> (8 * (15 - index))).toUInt8⟩
  let padded := data.push 0x80
  let padded := padded ++ zeros ((240 - padded.size % 128) % 128) ++ length
  let mut state := primes.map (rootBits 2)
  for block in [0:padded.size / 128] do
    let after := rounds (schedule padded (128 * block)) constants.get state[0]! state[1]! state[2]! state[3]! state[4]! state[5]!
      state[6]! state[7]! 0
    state := state.zipWith (· + ·) after
  let bytes := state.flatMap fun word => (Array.range 8).map fun index => (word >>> (8 * (7 - index)).toUInt64).toUInt8
  return ⟨bytes.extract 0 size⟩

end Sha512

def sha512 (data : ByteArray) : ByteArray := Sha512.hash (Sha512.primes 20) 64 data

def sha384 (data : ByteArray) : ByteArray := Sha512.hash ((Sha512.primes 54).extract 8 16) 48 data

end Pdf
