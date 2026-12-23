/-! Decompression by DEFLATE (RFC 1951). `Code` and its two functions follow `puff.c` by Mark Adler: see `COPYING`. -/

namespace Pdf.Flate

def maxCodeLength : Nat := 15

/-- How far back a copy can start. -/
def windowSize : Nat := 32768

/-- How many bytes one byte of a stream can stand for: 258 for every 2 bits. -/
def bestCompression : Nat := 1032

/-- A canonical Huffman code. `counts[n]` symbols have codes of `n` bits, and `symbols` lists every
coded symbol in the order of its code. -/
structure Code where
  counts : Array UInt32
  symbols : Array UInt16
deriving Inhabited

/-- Lengths are per symbol, zero meaning the symbol is not used. -/
def Code.ofLengths (lengths : Array UInt8) : Code := Id.run do
  let mut counts := Array.replicate (maxCodeLength + 1) (0 : UInt32)
  for length in lengths do
    if length != 0 then
      counts := counts.modify length.toNat (· + 1)
  let mut next := #[0, 0]
  for length in [1:maxCodeLength] do
    next := next.push (next[length]! + counts[length]!.toNat)
  let mut symbols := Array.replicate (counts.foldl (· + ·.toNat) 0) (0 : UInt16)
  for h : symbol in [0:lengths.size] do
    let length := lengths[symbol].toNat
    if length != 0 then
      symbols := symbols.set! next[length]! symbol.toUInt16
      next := next.modify length (· + 1)
  return { counts, symbols }

/-- The symbol whose code starts `bits`, as `symbol * 16 + length`, or 0 if there is none. -/
def Code.find (code : Code) (bits : UInt32) : UInt16 :=
  go 1 0 0 0 bits
where
  go (length value first index : Nat) (bits : UInt32) : UInt16 :=
    if length ≤ maxCodeLength then
      let value := value + (bits &&& 1).toNat
      let count := code.counts[length]!.toNat
      if value < first + count then
        code.symbols[index + (value - first)]! <<< 4 ||| length.toUInt16
      else
        go (length + 1) (value * 2) ((first + count) * 2) (index + count) (bits >>> 1)
    else
      0
  termination_by maxCodeLength + 1 - length

def tableBits : Nat := 10

/-- A code with the answers of `Code.find` worked out for every `tableBits` bits that hold a whole
code. -/
structure Decoder where
  code : Code
  table : Array UInt16
deriving Inhabited

/-- The lowest `count` bits of a number in the opposite order. -/
def reversed (bits : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => (bits &&& 1) <<< count ||| reversed (bits >>> 1) count

def Decoder.ofLengths (lengths : Array UInt8) : Decoder := Id.run do
  let code := Code.ofLengths lengths
  let mut table := Array.replicate (2 ^ tableBits) (0 : UInt16)
  let mut first := 0
  let mut index := 0
  for length in [1:tableBits + 1] do
    let count := code.counts[length]!.toNat
    -- Damaged data can list more codes than there are.
    for value in [first:min (first + count) (2 ^ length)] do
      let entry := code.symbols[index + (value - first)]! <<< 4 ||| length.toUInt16
      let place := reversed value length
      for rest in [0:2 ^ (tableBits - length)] do
        table := table.set! (place + rest <<< length) entry
    first := (first + count) * 2
    index := index + count
  return { code, table }

@[inline] def Decoder.find (decoder : Decoder) (bits : UInt32) : UInt16 :=
  let entry := decoder.table[(bits &&& 1023).toNat]!
  if entry != 0 then entry else decoder.code.find bits

/-- At least 25 bits of `data` starting at bit `position`, with zeros past the end. -/
@[inline] def peek (data : ByteArray) (position : Nat) : UInt32 :=
  let index := position >>> 3
  let shift := (position &&& 7).toUInt32
  if h : index + 3 < data.size then
    (data[index].toUInt32 ||| data[index + 1].toUInt32 <<< 8 ||| data[index + 2].toUInt32 <<< 16
      ||| data[index + 3].toUInt32 <<< 24) >>> shift
  else
    let byte (i : Nat) : UInt32 := if h : i < data.size then data[i].toUInt32 else 0
    (byte index ||| byte (index + 1) <<< 8 ||| byte (index + 2) <<< 16) >>> shift

@[inline] def lowBits (bits : UInt32) (count : UInt8) : UInt32 :=
  bits &&& ((1 <<< count.toUInt32) - 1)

def lengthBase : Array UInt16 :=
  #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258]

def lengthExtra : Array UInt8 :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

def distanceBase : Array UInt16 :=
  #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049,
    3073, 4097, 6145, 8193, 12289, 16385, 24577]

def distanceExtra : Array UInt8 :=
  #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

/-- Appends `count` bytes read from `source` on, so a run may reach into what it appends. -/
def copyBytewise (out : ByteArray) (source : Nat) : (count : Nat) → ByteArray
  | 0 => out
  | count + 1 => copyBytewise (out.push (out.get! source)) (source + 1) count

/-- The same, but quicker for many bytes. If they reach into what is appended, then what is there from `source` on repeats
itself, and appending all of it doubles it. -/
def copyBack (out : ByteArray) (source count : Nat) : ByteArray :=
  let there := out.size - source
  if count < 32 ∨ there = 0 then copyBytewise out source count
  else if count ≤ there then out ++ out.extract source (source + count)
  else if there < 16 then
    let size := min count (4 * there)
    copyBack (copyBytewise out source size) source (count - size)
  else copyBack (out ++ out.extract source out.size) source (count - there)
termination_by count
decreasing_by all_goals omega

/-- What decoding produced, and either the bit position after it or why it stopped. -/
structure Progress where
  out : ByteArray
  result : Except String Nat
deriving Inhabited

def endsEarly : String := "the data ends early"
def tooMuch : String := "more data than there may be"

/-- How many bytes decoding gives at most, unless told otherwise. A small file could stand for any amount
of data. -/
def mostOutput : Nat := 2 ^ 28

def symbols (literals distances : Decoder) (data : ByteArray) (limit most position : Nat)
    (out : ByteArray) : Progress :=
  let bits := peek data position
  let entry := literals.find bits
  let length := (entry &&& 15).toNat
  let symbol := entry >>> 4
  if limit < position + length then { out, result := .error endsEarly }
  else if most < out.size then { out, result := .error tooMuch }
  else if 0 < length then
    let position := position + length
    if symbol < 256 then
      symbols literals distances data limit most position (out.push symbol.toUInt8)
    else if symbol == 256 then { out, result := .ok position }
    else if symbol > 285 then { out, result := .error "a length code that is out of range" }
    else
      let index := (symbol - 257).toNat
      let extra := lengthExtra[index]!
      let count := lengthBase[index]!.toUInt32 + lowBits (bits >>> length.toUInt32) extra
      let position := position + extra.toNat
      let entry := distances.find (peek data position)
      let length := (entry &&& 15).toNat
      let index := (entry >>> 4).toNat
      if length == 0 || index ≥ 30 then
        { out, result := .error "a distance code that is out of range" }
      else
        let position := position + length
        let extra := distanceExtra[index]!
        let distance := distanceBase[index]!.toUInt32 + lowBits (peek data position) extra
        let position := position + extra.toNat
        if limit < position then { out, result := .error endsEarly }
        else if distance.toNat > out.size then
          { out, result := .error "a distance that reaches before the start" }
        else
          symbols literals distances data limit most position
            (copyBack out (out.size - distance.toNat) count.toNat)
  else { out, result := .error "a code that stands for nothing" }
termination_by limit - position
decreasing_by all_goals (simp +zetaDelta only at *; omega)

def fixedLiterals : Decoder :=
  .ofLengths (.replicate 144 8 ++ .replicate 112 9 ++ .replicate 24 7 ++ .replicate 8 8)

def fixedDistances : Decoder :=
  .ofLengths (.replicate 30 5)

/-- The order in which a block header lists the lengths of the code that codes the other lengths. -/
def codeLengthOrder : Array Nat :=
  #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

def codeLengths (code : Code) (data : ByteArray) (limit total position : Nat)
    (lengths : Array UInt8) : Except String (Nat × Array UInt8) :=
  if lengths.size ≥ total then
    if lengths.size == total then .ok (position, lengths)
    else .error "code lengths that run past the last code"
  else if position < limit then
    let bits := peek data position
    let entry := code.find bits
    let length := (entry &&& 15).toNat
    let symbol := entry >>> 4
    let extra := bits >>> length.toUInt32
    if 0 < length then
      let position := position + length
      if symbol < 16 then
        codeLengths code data limit total position (lengths.push symbol.toUInt8)
      else if symbol == 16 then
        match lengths.back? with
        | none => .error "a repeated code length with none before it"
        | some last =>
          codeLengths code data limit total (position + 2)
            (lengths ++ Array.replicate ((lowBits extra 2).toNat + 3) last)
      else if symbol == 17 then
        codeLengths code data limit total (position + 3)
          (lengths ++ Array.replicate ((lowBits extra 3).toNat + 3) 0)
      else
        codeLengths code data limit total (position + 7)
          (lengths ++ Array.replicate ((lowBits extra 7).toNat + 11) 0)
    else .error "a code that stands for nothing"
  else .error endsEarly
termination_by limit - position
decreasing_by all_goals (simp +zetaDelta only at *; omega)

/-- The lengths of the code that codes the other lengths. The header has `count` of them, and the rest are zero. -/
def listedLengths (data : ByteArray) (start count : Nat) : Array UInt8 := Id.run do
  let mut lengths := Array.replicate 19 (0 : UInt8)
  for i in [0:count] do
    lengths := lengths.set! codeLengthOrder[i]! (lowBits (peek data (start + 3 * i)) 3).toUInt8
  return lengths

def dynamicCodes (data : ByteArray) (limit position : Nat) :
    Except String (Nat × Decoder × Decoder) := do
  let bits := peek data position
  let literalCount := (lowBits bits 5).toNat + 257
  let distanceCount := (lowBits (bits >>> 5) 5).toNat + 1
  let lengthCount := (lowBits (bits >>> 10) 4).toNat + 4
  let start := position + 14
  let (position, lengths) ← codeLengths (.ofLengths (listedLengths data start lengthCount)) data limit
    (literalCount + distanceCount) (start + 3 * lengthCount) #[]
  return (position, .ofLengths (lengths.extract 0 literalCount),
    .ofLengths (lengths.extract literalCount lengths.size))

def storedBlock (data : ByteArray) (position : Nat) (out : ByteArray) : Progress :=
  let start := (position + 7) / 8
  let size := lowBits (peek data (start * 8)) 16
  let check := lowBits (peek data (start * 8 + 16)) 16
  let start := start + 4
  let stop := start + size.toNat
  if size ^^^ check != 0xffff then
    { out, result := .error "a stored block whose size is damaged" }
  else
    { out := data.copySlice start out out.size size.toNat false
      result := if stop ≤ data.size then .ok (stop * 8) else .error endsEarly }

/-- Appends what the block at bit `position` stands for. -/
def block (data : ByteArray) (limit most position : Nat) (out : ByteArray) : Progress :=
  match lowBits (peek data position >>> 1) 2 with
  | 0 => storedBlock data (position + 3) out
  | 1 => symbols fixedLiterals fixedDistances data limit most (position + 3) out
  | 2 =>
    match dynamicCodes data limit (position + 3) with
    | .error message => { out, result := .error message }
    | .ok (position, literals, distances) => symbols literals distances data limit most position out
  | _ => { out, result := .error "a block of unknown type" }

/-- Whether the block at bit `position` is the last one. -/
def isLastBlock (data : ByteArray) (position : Nat) : Bool := peek data position &&& 1 == 1

def blocks (data : ByteArray) (limit most position : Nat) (out : ByteArray) : Progress :=
  if position < limit then
    match block data limit most position out with
    | { out, result := .ok next } =>
      if most < out.size then { out, result := .error tooMuch }
      else if isLastBlock data position then { out, result := .ok next }
      else if position < next then blocks data limit most next out
      else { out, result := .error "a block that goes backwards" }
    | progress => progress
  else { out, result := .error endsEarly }
termination_by limit - position
decreasing_by omega

/-- Decodes a raw DEFLATE stream that starts at byte `start`. Damaged data still gives everything
before the damage, and so does data that stands for more than `most` bytes. -/
def inflateFrom (data : ByteArray) (start : Nat) (most : Nat := mostOutput) : Progress :=
  blocks data (data.size * 8) most (start * 8)
    (.emptyWithCapacity (min most ((data.size - start) * 4)))

theorem blocks_size_le {data : ByteArray} {limit most position next : Nat} {out : ByteArray}
    (h : (blocks data limit most position out).result = .ok next) :
    (blocks data limit most position out).out.size ≤ most := by
  fun_induction blocks data limit most position out with
  | case5 position out _ other => exact (other (block data limit most position out).out next (by rw [← h])).elim
  | _ => simp_all

/-- Decoding that succeeds never gives more than `most` bytes. -/
theorem inflateFrom_size_le {data : ByteArray} {start most next : Nat}
    (h : (inflateFrom data start most).result = .ok next) :
    (inflateFrom data start most).out.size ≤ most :=
  blocks_size_le h

end Pdf.Flate
