import Pdf.Bytes

/-! The cipher AES (FIPS 197) for blocks of 16 bytes, each of which is added to the one after it (CBC). A block is four columns
here, and a column is a number whose first byte is the highest. -/

namespace Pdf.Aes

/-- What encryption puts in the place of each byte, and what decryption does. Both follow from the powers of 3 and of its
inverse. -/
def substitutes : ByteArray × ByteArray := Id.run do
  let mut forward := (zeros 256).set! 0 0x63
  let mut back := zeros 256
  let mut power : UInt8 := 1
  let mut inverse : UInt8 := 1
  for _ in [0:255] do
    power := power ^^^ power <<< 1 ^^^ (if power ≥ 128 then 0x1b else 0)
    for shift in [1, 2, 4] do inverse := inverse ^^^ inverse <<< shift
    if inverse ≥ 128 then inverse := inverse ^^^ 9
    let turned (count : UInt8) : UInt8 := inverse <<< count ||| inverse >>> (8 - count)
    let byte := 0x63 ^^^ inverse ^^^ turned 1 ^^^ turned 2 ^^^ turned 3 ^^^ turned 4
    forward := forward.set! power.toNat byte
    back := back.set! byte.toNat power
  return (forward, back)

def forward : ByteArray := substitutes.1
def back : ByteArray := substitutes.2

/-- A column made of the first byte of `a`, the second of `b`, the third of `c`, and the last of `d`, with others in their place. -/
@[inline] def substitute (table : ByteArray) (a b c d : UInt32) : UInt32 :=
  let byte (column shift : UInt32) : UInt32 := (quickGet table (column >>> shift &&& 255).toUSize).toUInt32 <<< shift
  byte a 24 ||| byte b 16 ||| byte c 8 ||| byte d 0

@[inline] def turn (column count : UInt32) : UInt32 := column <<< count ||| column >>> (32 - count)

/-- Doubles each byte of a column in the field that AES counts in. -/
@[inline] def double (column : UInt32) : UInt32 :=
  (column &&& 0x7f7f7f7f) <<< 1 ^^^ (column >>> 7 &&& 0x01010101) * 0x1b

@[inline] def mix (column : UInt32) : UInt32 :=
  let twice := double column
  twice ^^^ turn (twice ^^^ column) 8 ^^^ turn column 16 ^^^ turn column 24

@[inline] def unmix (column : UInt32) : UInt32 :=
  let two := double column
  let four := double two
  let eight := double four
  let nine := eight ^^^ column
  eight ^^^ four ^^^ two ^^^ turn (nine ^^^ two) 8 ^^^ turn (nine ^^^ four) 16 ^^^ turn nine 24

/-- The columns that are added before the first round and after each, given a key of 16 or 32 bytes. -/
def expand (key : ByteArray) : Array UInt32 := Id.run do
  let size := key.size / 4
  let mut columns := (Array.range size).map fun index => (word32 key (4 * index)).toUInt32
  let mut constant : UInt32 := 1
  for index in [size:4 * (size + 7)] do
    let mut column := columns[index - 1]!
    if index % size == 0 then
      column := turn (substitute forward column column column column) 8 ^^^ constant <<< 24
      constant := double constant
    else if size == 8 && index % 8 == 4 then column := substitute forward column column column column
    columns := columns.push (columns[index - size]! ^^^ column)
  return columns

@[inline] def columnAt (data : ByteArray) (place : USize) : UInt32 :=
  let byte (offset : USize) : UInt32 := (quickGet data (place + offset)).toUInt32
  byte 0 <<< 24 ||| byte 1 <<< 16 ||| byte 2 <<< 8 ||| byte 3

@[inline] def pushColumn (out : ByteArray) (column : UInt32) : ByteArray :=
  out |>.push (column >>> 24).toUInt8 |>.push (column >>> 16).toUInt8 |>.push (column >>> 8).toUInt8 |>.push column.toUInt8

/-- Undoes the last rounds of a block and those before them, and writes it with the block before it added, which is
`(w, x, y, z)`. -/
def undoRounds (keys : Array UInt32) (a b c d w x y z : UInt32) (out : ByteArray) : (rounds : Nat) → ByteArray
  | 0 => out
  | round + 1 =>
    let key (index : Nat) : UInt32 := keys.getD (4 * round + index) 0
    let a' := substitute back a d c b ^^^ key 0
    let b' := substitute back b a d c ^^^ key 1
    let c' := substitute back c b a d ^^^ key 2
    let d' := substitute back d c b a ^^^ key 3
    if round == 0 then pushColumn (pushColumn (pushColumn (pushColumn out (a' ^^^ w)) (b' ^^^ x)) (c' ^^^ y)) (d' ^^^ z)
    else undoRounds keys (unmix a') (unmix b') (unmix c') (unmix d') w x y z out round

/-- Decrypts whole blocks. `first` is what counts as the block before them. -/
def decrypt (key first data : ByteArray) : ByteArray :=
  let keys := expand key
  let rounds := keys.size / 4 - 1
  let added (index : Nat) : UInt32 := keys.getD (4 * rounds + index) 0
  let rec go (place : USize) (w x y z : UInt32) (out : ByteArray) : (blocks : Nat) → ByteArray
    | 0 => out
    | blocks + 1 =>
      let a := columnAt data place
      let b := columnAt data (place + 4)
      let c := columnAt data (place + 8)
      let d := columnAt data (place + 12)
      go (place + 16) a b c d
        (undoRounds keys (a ^^^ added 0) (b ^^^ added 1) (c ^^^ added 2) (d ^^^ added 3) w x y z out rounds) blocks
  go 0 (columnAt first 0) (columnAt first 4) (columnAt first 8) (columnAt first 12) (.emptyWithCapacity data.size) (data.size / 16)

/-- Encrypts whole blocks. `first` is what counts as the block before them. -/
def encrypt (key first data : ByteArray) : ByteArray :=
  let keys := expand key
  let rounds := keys.size / 4 - 1
  let added (round index : Nat) : UInt32 := keys.getD (4 * round + index) 0
  let block (out : ByteArray) (place : USize) (a b c d : UInt32) : ByteArray := Id.run do
    let mut (a, b, c, d) := (a ^^^ columnAt data place ^^^ added 0 0, b ^^^ columnAt data (place + 4) ^^^ added 0 1,
      c ^^^ columnAt data (place + 8) ^^^ added 0 2, d ^^^ columnAt data (place + 12) ^^^ added 0 3)
    for round in [1:rounds + 1] do
      let finish (column : UInt32) (index : Nat) : UInt32 := (if round == rounds then column else mix column) ^^^ added round index
      (a, b, c, d) := (finish (substitute forward a b c d) 0, finish (substitute forward b c d a) 1,
        finish (substitute forward c d a b) 2, finish (substitute forward d a b c) 3)
    return pushColumn (pushColumn (pushColumn (pushColumn out a) b) c) d
  (data.size / 16).fold (init := .emptyWithCapacity data.size) fun index _ out =>
    let (before, start) := if index == 0 then (first, 0) else (out, (out.size - 16).toUSize)
    block out (16 * index).toUSize (columnAt before start) (columnAt before (start + 4)) (columnAt before (start + 8))
      (columnAt before (start + 12))

end Pdf.Aes
