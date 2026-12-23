import Pdf.Bytes
import Pdf.Checksum
import Pdf.Inflate

/-! Compression by DEFLATE (RFC 1951). As in zlib, by Jean-loup Gailly and Mark Adler, earlier places with the same three bytes are in
chains, a copy waits for a longer one at the next place, and distances have a table in two parts. -/

namespace Pdf.Flate

/-- A literal byte, or a copy of `length` bytes from `distance` back, packed as
`distance * 512 + length`. A literal has distance 0. -/
structure Token where
  raw : UInt32
deriving BEq, Inhabited

namespace Token

@[inline] def literal (byte : UInt8) : Token := ⟨byte.toUInt32⟩
@[inline] def copy (length distance : USize) : Token := ⟨distance.toUInt32 <<< 9 ||| length.toUInt32⟩
@[inline] def isLiteral (token : Token) : Bool := token.raw < 512
@[inline] def length (token : Token) : Nat := (token.raw &&& 511).toNat
@[inline] def distance (token : Token) : Nat := (token.raw >>> 9).toNat

end Token

def shortestCopy : Nat := 3
def longestCopy : Nat := 258

/-- How hard to look for copies. -/
structure Effort where
  /-- How many earlier places to try at each position. -/
  chain : Nat := 32
  /-- A copy this long is taken without trying the next position. -/
  lazy : Nat := 16
  /-- A copy this long ends the search. -/
  nice : Nat := 64
deriving Inhabited

/-- `count` plus how many bytes agree from `first` and `second` on, up to `limit`. -/
def matchLength (data : ByteArray) (first second count : USize) : (limit : Nat) → USize
  | 0 => count
  | limit + 1 =>
    if quickGet data first == quickGet data second then matchLength data (first + 1) (second + 1) (count + 1) limit else count

/-- Follows the chain of earlier positions with the same hash. Positions are stored plus one, zero
ending the chain. -/
def longestMatch (data : ByteArray) (previous : Array Nat) (position : USize) (limit : Nat) (nice candidate best distance : USize) :
    (chain : Nat) → Token
  | 0 => .copy best distance
  | chain + 1 =>
    if candidate == 0 || candidate > position || candidate + windowSize.toUSize ≤ position then .copy best distance
    else
      let earlier := candidate - 1
      let next := quickItem previous (earlier &&& (windowSize.toUSize - 1))
      let found := if quickGet data (earlier + best) == quickGet data (position + best) then matchLength data earlier position 0 limit else 0
      if found > best then
        if found ≥ nice then .copy found (position - earlier)
        else longestMatch data previous position limit nice next found (position - earlier) chain
      else longestMatch data previous position limit nice next best distance chain

/-- Chains of earlier positions by the hash of the three bytes there: `heads` holds the latest for
each hash, `previous` the one before each position. -/
structure Matcher where
  heads : Array Nat
  previous : Array Nat

def Matcher.empty (size : Nat) : Matcher where
  heads := .replicate (if size < 4096 then 1024 else 32768) 0
  previous := .replicate (min size windowSize) 0

@[inline] def Matcher.slot (heads : Array Nat) (data : ByteArray) (position : USize) : USize :=
  let word := (quickGet data position).toUInt32 ||| (quickGet data (position + 1)).toUInt32 <<< 8
    ||| (quickGet data (position + 2)).toUInt32 <<< 16
  ((word * 0x9e3779b1) >>> 17).toUSize &&& (heads.usize - 1)

def Matcher.insert (matcher : Matcher) (data : ByteArray) (position : Nat) : Matcher :=
  if position + 2 < data.size then
    let { heads, previous } := matcher
    let position := position.toUSize
    let slot := Matcher.slot heads data position
    let head := quickItem heads slot
    { heads := quickPut heads slot (position + 1)
      previous := quickPut previous (position &&& (windowSize.toUSize - 1)) head }
  else matcher

def Matcher.insertRange (matcher : Matcher) (data : ByteArray) (position : Nat) : Nat → Matcher
  | 0 => matcher
  | count + 1 => (matcher.insert data position).insertRange data (position + 1) count

/-- How much of a copy, at its start and at its end, can become the source of later copies. What repeats later is mostly what
stands around a copy, and the many bytes of a long one would take most of the time. -/
def remembered : Nat := 16

/-- Adds the `count` places from `position` on, except for those in the middle of a long copy. -/
def Matcher.insertCopy (matcher : Matcher) (data : ByteArray) (position count : Nat) : Matcher :=
  if count ≤ 2 * remembered then matcher.insertRange data position count
  else (matcher.insertRange data position remembered).insertRange data (position + count - remembered) remembered

/-- The best copy for `position`, shorter than `shortestCopy` if there is none worth making. -/
def Matcher.find (matcher : Matcher) (effort : Effort) (data : ByteArray) (position : Nat) : Token :=
  if position + 2 < data.size then
    let limit := min longestCopy (data.size - position)
    let place := position.toUSize
    longestMatch data matcher.previous place limit (min effort.nice limit).toUSize
      (quickItem matcher.heads (Matcher.slot matcher.heads data place)) 2 0 effort.chain
  else .copy 0 0

/-- Splits `data` from `position` up to about `stop` into tokens until there are `room` of them. `found` is the best
copy at `position`, which `matcher` already holds. -/
def tokenize (effort : Effort) (data : ByteArray) (stop position : Nat) (found : Token) (matcher : Matcher)
    (tokens : Array Token) (room : Nat) : Nat × Token × Matcher × Array Token :=
  if position < stop && tokens.size < room then
    let literal := Token.literal (data.get! position)
    if found.length < shortestCopy then
      let next := matcher.find effort data (position + 1)
      tokenize effort data stop (position + 1) next (matcher.insert data (position + 1))
        (tokens.push literal) room
    else if found.length < effort.lazy then
      let next := matcher.find effort data (position + 1)
      let matcher := matcher.insert data (position + 1)
      if next.length > found.length then
        tokenize effort data stop (position + 1) next matcher (tokens.push literal) room
      else
        let matcher := matcher.insertCopy data (position + 2) (found.length - 2)
        let position := position + found.length
        let next := matcher.find effort data position
        tokenize effort data stop position next (matcher.insert data position) (tokens.push found) room
    else
      let matcher := matcher.insertCopy data (position + 1) (found.length - 1)
      let position := position + found.length
      let next := matcher.find effort data position
      tokenize effort data stop position next (matcher.insert data position) (tokens.push found) room
  else (position, found, matcher, tokens)
termination_by stop - position
decreasing_by all_goals (simp_all +zetaDelta [shortestCopy]; omega)

/-- Bits that do not fill a byte yet wait in `pending`, the first of them lowest. -/
structure BitWriter where
  bytes : ByteArray := .empty
  pending : UInt64 := 0
  count : UInt64 := 0
deriving Inhabited

namespace BitWriter

def flush (bytes : ByteArray) (pending count : UInt64) : BitWriter :=
  if 8 ≤ count then flush (bytes.push pending.toUInt8) (pending >>> 8) (count - 8)
  else { bytes, pending, count }
termination_by count.toNat
decreasing_by
  have := UInt64.le_iff_toNat_le.mp ‹8 ≤ count›
  rw [UInt64.toNat_sub_of_le _ _ ‹8 ≤ count›]
  simp at this ⊢
  omega

/-- Appends the low `count` bits of `bits`, of which the rest must be zero. At most 56 fit. -/
@[inline] def put (writer : BitWriter) (bits count : UInt64) : BitWriter :=
  let { bytes, pending, count := held } := writer
  flush bytes (pending ||| bits <<< held) (held + count)

def finish (writer : BitWriter) : ByteArray :=
  if writer.count == 0 then writer.bytes else writer.bytes.push writer.pending.toUInt8

end BitWriter

/-- What Huffman's algorithm makes of all symbols. Which symbol a leaf stands for does not matter, because the rarest ones get the
longest codes. -/
inductive Huffman where
  | leaf
  | join (one other : Huffman)
deriving Inhabited

namespace Huffman

/-- Takes the lightest tree that is left: the next leaf, or the next of the trees that are `joined` already. Both get heavier. -/
def take (weights : Array Nat) (joined : Array (Nat × Huffman)) (leaf next : Nat) : (Nat × Huffman) × Nat × Nat :=
  if leaf < weights.size && (next ≥ joined.size || weights[leaf]! ≤ joined[next]!.1) then ((weights[leaf]!, .leaf), leaf + 1, next)
  else (joined[next]!, leaf, next + 1)

/-- Joins the two lightest trees so many times, and gives the lightest one then. -/
def build (weights : Array Nat) (joined : Array (Nat × Huffman)) (leaf next : Nat) : (count : Nat) → Huffman
  | 0 => (take weights joined leaf next).1.2
  | count + 1 =>
    let (one, leaf, next) := take weights joined leaf next
    let (other, leaf, next) := take weights joined leaf next
    build weights (joined.push (one.1 + other.1, .join one.2 other.2)) leaf next count

/-- Adds the leaves to `counts`, which has how many there are at each depth. Those that are deeper than its end count there. -/
def countLeaves (counts : Array Nat) (depth : Nat) : Huffman → Array Nat
  | .leaf => counts.modify (min depth (counts.size - 1)) (· + 1)
  | .join one other => other.countLeaves (one.countLeaves counts (depth + 1)) (depth + 1)

end Huffman

/-- Splits the longest code of at most `length` bits in two. -/
def splitCode (counts : Array Nat) : (length : Nat) → Array Nat
  | 0 => counts
  | length + 1 =>
    if counts[length + 1]! > 0 then (counts.modify (length + 1) (· - 1)).modify (length + 2) (· + 2) else splitCode counts length

/-- Lowers `counts[limit]` one code at a time until codes of these lengths fit, splitting a shorter
code in two each time. `excess` is by how many codes of `limit` bits they are over. -/
def fitCounts (counts : Array Nat) (limit : Nat) : (excess : Nat) → Array Nat
  | 0 => counts
  | excess + 1 => fitCounts (splitCode (counts.modify limit (· - 1)) (limit - 1)) limit excess

/-- How many codes there are of each length for symbols of these weights, which get heavier: a Huffman code, rebalanced where it would
run deeper than `limit`. -/
def countCodes (weights : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let counts := (Huffman.build weights #[] 0 0 (weights.size - 1)).countLeaves (.replicate (limit + 1) 0) 0
  let mut total := 0
  for length in [1:limit + 1] do total := total * 2 + counts[length]!
  return fitCounts counts limit (total - 2 ^ limit)

/-- The symbols that occur, each as `frequency * 512 + symbol`, and others if there are fewer than two. -/
def usedSymbols (frequencies : Array Nat) : Array Nat := Id.run do
  let mut used := #[]
  for h : symbol in [0:frequencies.size] do
    if frequencies[symbol] > 0 then used := used.push (frequencies[symbol] * 512 + symbol)
  for symbol in [0:2] do
    if used.size < 2 && frequencies[symbol]! == 0 then used := used.push (512 + symbol)
  return used

/-- Code lengths of at most `limit` bits that suit how often each symbol occurs. At least two symbols always get a code. -/
def lengthsFor (frequencies : Array Nat) (limit : Nat) : Array UInt8 := Id.run do
  let sorted := (usedSymbols frequencies).mergeSort
  let counts := countCodes (sorted.map (· / 512)) limit
  let mut lengths := Array.replicate frequencies.size (0 : UInt8)
  let mut next := 0
  for step in [0:limit] do
    let length := limit - step
    for _ in [0:counts[length]!] do
      lengths := lengths.set! (sorted[next]! % 512) length.toUInt8
      next := next + 1
  return lengths

/-- The low `count` bits of `bits` in the opposite order, below what `reversed` starts with. -/
def reverseBits (bits reversed : UInt32) : Nat → UInt32
  | 0 => reversed
  | count + 1 => reverseBits (bits >>> 1) (reversed <<< 1 ||| (bits &&& 1)) count

/-- Each symbol's canonical code, first bit lowest, as `code * 16 + length`. -/
def codesFor (lengths : Array UInt8) : Array UInt32 := Id.run do
  let { counts, .. } := Code.ofLengths lengths
  let mut next := #[(0 : UInt32)]
  for length in [1:maxCodeLength + 1] do
    next := next.push ((next[length - 1]! + counts[length - 1]!) * 2)
  let mut codes : Array UInt32 := Array.emptyWithCapacity lengths.size
  for length in lengths do
    if length == 0 then codes := codes.push 0
    else
      codes := codes.push (reverseBits next[length.toNat]! 0 length.toNat <<< 4 ||| length.toUInt32)
      next := next.modify length.toNat (· + 1)
  return codes

/-- Which of the ranges that start at `bases` holds `value`. -/
def rangeOf (bases : Array UInt16) (value : Nat) : UInt8 :=
  (bases.countP (·.toNat ≤ value) - 1).toUInt8

def lengthRanges : Array UInt8 :=
  .ofFn (n := longestCopy + 1) fun length => rangeOf lengthBase length

/-- Answers for distances up to 256, then for every 128 distances beyond. -/
def distanceRanges : Array UInt8 :=
  .ofFn (n := 512) fun index =>
    rangeOf distanceBase (if index.val < 256 then index + 1 else (index - 256) * 128 + 1)

@[inline] def lengthRange (length : Nat) : Nat :=
  lengthRanges[length]!.toNat

@[inline] def distanceRange (distance : Nat) : Nat :=
  let index := distance - 1
  distanceRanges[if index < 256 then index else 256 + index >>> 7]!.toNat

def endOfBlock : Nat := 256

/-- Writes a token with the codes for literals and lengths, and those for distances. -/
@[inline] def putToken (literals distances : Array UInt32) (writer : BitWriter) (token : Token) : BitWriter :=
  if token.isLiteral then
    let code := literals[token.raw.toNat]!
    writer.put (code >>> 4).toUInt64 (code &&& 15).toUInt64
  else
    let range := lengthRange token.length
    let code := literals[257 + range]!
    let extra := (token.length - lengthBase[range]!.toNat).toUInt64
    let bits := (code >>> 4).toUInt64 ||| extra <<< (code &&& 15).toUInt64
    let count := (code &&& 15).toUInt64 + lengthExtra[range]!.toUInt64
    let range := distanceRange token.distance
    let code := distances[range]!
    let extra := (token.distance - distanceBase[range]!.toNat).toUInt64
    let more := (code >>> 4).toUInt64 ||| extra <<< (code &&& 15).toUInt64
    writer.put (bits ||| more <<< count)
      (count + (code &&& 15).toUInt64 + distanceExtra[range]!.toUInt64)

/-- Writes the tokens of a block and its end. -/
def putTokens (literals distances : Array UInt32) (tokens : Array Token) (writer : BitWriter) : BitWriter :=
  let writer := tokens.foldl (putToken literals distances) writer
  let code := literals[endOfBlock]!
  writer.put (code >>> 4).toUInt64 (code &&& 15).toUInt64

/-- How often each literal or length symbol and each distance symbol occurs. -/
def countSymbols (tokens : Array Token) : Array Nat × Array Nat :=
  tokens.foldl (init := ((Array.replicate 286 0).set! endOfBlock 1, Array.replicate 30 0))
    fun (literals, distances) token =>
      if token.isLiteral then (literals.modify token.raw.toNat (· + 1), distances)
      else
        (literals.modify (257 + lengthRange token.length) (· + 1),
          distances.modify (distanceRange token.distance) (· + 1))

/-- The length in bits of what `putTokens` writes, with the end of the block. -/
def cost (literalCounts distanceCounts : Array Nat) (literals distances : Array UInt8) : Nat :=
  Id.run do
    let mut total := 0
    for h : symbol in [0:literalCounts.size] do
      let extra := if symbol > endOfBlock then lengthExtra[symbol - 257]!.toNat else 0
      total := total + literalCounts[symbol] * ((literals.getD symbol 0).toNat + extra)
    for h : symbol in [0:distanceCounts.size] do
      total := total + distanceCounts[symbol] * ((distances.getD symbol 0).toNat + distanceExtra[symbol]!.toNat)
    return total

/-- One step of a block header's list of code lengths: a symbol of the code for lengths, with the
number that follows it in `bits` bits. -/
structure LengthStep where
  symbol : Nat
  value : Nat := 0
  bits : Nat := 0
deriving Inhabited

/-- The steps for so many more of a length, which is zero or stands before them already. -/
def runSteps (length : UInt8) (run : Nat) : List LengthStep :=
  if run = 0 then []
  else if length == 0 && run ≥ 11 then { symbol := 18, value := min run 138 - 11, bits := 7 } :: runSteps length (run - 138)
  else if length == 0 && run ≥ 3 then [{ symbol := 17, value := run - 3, bits := 3 }]
  else if length != 0 && run ≥ 3 then { symbol := 16, value := min run 6 - 3, bits := 2 } :: runSteps length (run - 6)
  else { symbol := length.toNat } :: runSteps length (run - 1)

/-- Writes a list of code lengths as runs. -/
def lengthSteps : (lengths : List UInt8) → List LengthStep
  | [] => []
  | length :: rest =>
    let run := (rest.takeWhile (· == length)).length
    let steps := if length == 0 then runSteps length (run + 1) else { symbol := length.toNat } :: runSteps length run
    steps ++ lengthSteps (rest.dropWhile (· == length))
termination_by lengths => lengths.length
decreasing_by exact Nat.lt_succ_of_le (List.dropWhile_sublist _).length_le

/-- Leaves out the zeros at the end, but none of the first `least` lengths. -/
def dropTrailingZeros (lengths : Array UInt8) (least : Nat) : Array UInt8 :=
  if least < lengths.size && lengths.back? == some 0 then dropTrailingZeros lengths.pop least else lengths
termination_by lengths.size
decreasing_by simp_all; omega

/-- The part of a dynamic block before its tokens. -/
structure DynamicHeader where
  literals : Array UInt8
  distances : Array UInt8
  steps : List LengthStep
  stepLengths : Array UInt8
  /-- Those of `stepLengths` that the header has, in the order of `codeLengthOrder`. -/
  listed : Array UInt8

def DynamicHeader.ofCounts (literalCounts distanceCounts : Array Nat) : DynamicHeader :=
  let literals := dropTrailingZeros (lengthsFor literalCounts maxCodeLength) 257
  let distances := dropTrailingZeros (lengthsFor distanceCounts maxCodeLength) 1
  let steps := lengthSteps (literals ++ distances).toList
  let counts := steps.foldl (init := .replicate 19 0) fun counts step => counts.modify step.symbol (· + 1)
  let stepLengths := lengthsFor counts 7
  { literals, distances, steps, stepLengths, listed := dropTrailingZeros (codeLengthOrder.map (stepLengths[·]!)) 4 }

def DynamicHeader.cost (header : DynamicHeader) : Nat :=
  header.steps.foldl (init := 14 + 3 * header.listed.size) fun total step =>
    total + header.stepLengths[step.symbol]!.toNat + step.bits

def putStep (codes : Array UInt32) (writer : BitWriter) (step : LengthStep) : BitWriter :=
  let code := codes[step.symbol]!
  writer.put (code >>> 4).toUInt64 (code &&& 15).toUInt64 |>.put step.value.toUInt64 step.bits.toUInt64

def DynamicHeader.put (header : DynamicHeader) (writer : BitWriter) : BitWriter :=
  let writer := writer.put (header.literals.size - 257).toUInt64 5 |>.put (header.distances.size - 1).toUInt64 5
    |>.put (header.listed.size - 4).toUInt64 4
  let writer := header.listed.foldl (init := writer) fun writer length => writer.put length.toUInt64 3
  header.steps.foldl (putStep (codesFor header.stepLengths)) writer

def fixedLiteralLengths : Array UInt8 :=
  .replicate 144 8 ++ .replicate 112 9 ++ .replicate 24 7 ++ .replicate 8 8

def fixedDistanceLengths : Array UInt8 :=
  .replicate 30 5

def fixedLiteralCodes : Array UInt32 := codesFor fixedLiteralLengths
def fixedDistanceCodes : Array UInt32 := codesFor fixedDistanceLengths

def largestStored : Nat := 65535

/-- Writes `data` from `start` to `stop` as it is, in as many blocks as its size needs. -/
def putStored (data : ByteArray) (start stop : Nat) (isLast : Bool) (writer : BitWriter) : BitWriter :=
  let size := min largestStored (stop - start)
  let ends : Bool := start + size ≥ stop
  let writer := writer.put (if isLast && ends then 1 else 0) 3
  let bytes := writer.finish
  let bytes := bytes.push size.toUInt8 |>.push (size >>> 8).toUInt8
    |>.push (size.toUInt8 ^^^ 255) |>.push ((size >>> 8).toUInt8 ^^^ 255)
  let writer : BitWriter := { bytes := data.copySlice start bytes bytes.size size false }
  if start + size < stop then putStored data (start + size) stop isLast writer else writer
termination_by stop - start
decreasing_by simp_all +zetaDelta [largestStored]; omega

/-- Writes the tokens that stand for `data` from `start` to `stop`, in the cheapest kind of block. -/
def putBlock (data : ByteArray) (start stop : Nat) (tokens : Array Token) (isLast : Bool)
    (writer : BitWriter) : BitWriter :=
  let (literalCounts, distanceCounts) := countSymbols tokens
  let header := DynamicHeader.ofCounts literalCounts distanceCounts
  let dynamicCost := header.cost + cost literalCounts distanceCounts header.literals header.distances
  let fixedCost := cost literalCounts distanceCounts fixedLiteralLengths fixedDistanceLengths
  let storedCost := 8 * (stop - start) + 40 * ((stop - start) / largestStored + 1)
  let last : UInt64 := if isLast then 1 else 0
  if storedCost ≤ min fixedCost dynamicCost && stop - start < 4 * tokens.size then putStored data start stop isLast writer
  else if fixedCost ≤ dynamicCost then putTokens fixedLiteralCodes fixedDistanceCodes tokens (writer.put (2 ||| last) 3)
  else putTokens (codesFor header.literals) (codesFor header.distances) tokens (header.put (writer.put (4 ||| last) 3))

def blockTokens : Nat := 32768

/-- A DEFLATE stream while its data comes part by part. What is written does not depend on where the parts end. -/
structure Deflater where
  writer : BitWriter
  matcher : Matcher
  /-- The data that is not in a block yet, after what it may repeat. -/
  data : ByteArray := .empty
  /-- Where the next block starts in `data`, and how far its tokens go. -/
  start : Nat := 0
  position : Nat := 0
  tokens : Array Token := #[]
  /-- The best copy at `position`, or nothing before the first token. -/
  found? : Option Token := none

namespace Deflater

/-- Puts data up to about `stop` into tokens, and those into blocks. Tokens that do not fill a block wait for more data. -/
def putBlocks (effort : Effort) (data : ByteArray) (stop : Nat) (isLast : Bool) (start position : Nat) (found : Token)
    (matcher : Matcher) (tokens : Array Token) (writer : BitWriter) : Deflater :=
  let (position, found, matcher, tokens) := tokenize effort data stop position found matcher tokens blockTokens
  if isLast || position < stop then
    let writer := putBlock data start position tokens (isLast && position ≥ stop) writer
    if start < position ∧ position < stop then
      putBlocks effort data stop isLast position position found matcher (.emptyWithCapacity (min blockTokens (stop - position))) writer
    else { writer, matcher, data, start := position, position, found? := some found }
  else { writer, matcher, data, start, position, tokens, found? := some found }
termination_by stop - start
decreasing_by omega

/-- Forgets data that nothing needs any more, if that is most of it. A block is only stored as it is if it's shorter than its
tokens, which take less than four bytes each. What is left moves by whole windows, so that it keeps its slots in
`matcher.previous`. -/
def shrink (deflater : Deflater) : Deflater :=
  let { writer, matcher, data, start, position, tokens, found? } := deflater
  let size := (position - 4 * blockTokens) / windowSize * windowSize
  if 2 * size ≤ data.size then { writer, matcher, data, start, position, tokens, found? } else
  let { heads, previous } := matcher
  { writer, tokens, found?, data := data.extract size data.size, start := start - size, position := position - size
    matcher := { heads := heads.map (· - size), previous := previous.map (· - size) } }

/-- Adds data. Unless it is the last part, the end of it waits, because copies may go on in the next one. -/
def add (deflater : Deflater) (part : ByteArray) (isLast : Bool) (effort : Effort := {}) : Deflater :=
  let { writer, matcher, data, start, position, tokens, found? } := deflater
  let data := if data.isEmpty then part else data ++ part
  let stop := if isLast then data.size else data.size - 2 * longestCopy - shortestCopy
  match found? with
  | some found => putBlocks effort data stop isLast start position found matcher tokens writer
  | none =>
    if stop == 0 && !isLast then { writer, matcher, data } else
    putBlocks effort data stop isLast 0 0 (.copy 0 0) (matcher.insert data 0) (.emptyWithCapacity (min blockTokens stop)) writer

end Deflater

/-- A raw DEFLATE stream, appended to `out`. -/
def deflateTo (out data : ByteArray) (effort : Effort := {}) : ByteArray :=
  let deflater : Deflater := { writer := { bytes := out }, matcher := .empty data.size }
  (deflater.add data true effort).writer.finish

end Pdf.Flate

namespace Pdf

/-- A zlib stream, which is what `FlateDecode` and PNG hold, while its data comes part by part. -/
structure Compressor where
  deflater : Flate.Deflater
  sum : UInt32 := 1

namespace Compressor

/-- An empty stream, and about how much data it is for. -/
def ofSize (size : Nat) : Compressor where
  deflater := {
    writer := { bytes := (ByteArray.emptyWithCapacity (size / 2 + 64)).push 0x78 |>.push 0xda }
    matcher := .empty size }

def add (compressor : Compressor) (part : ByteArray) (isLast : Bool) (effort : Flate.Effort := {}) : Compressor :=
  let { deflater, sum } := compressor
  { deflater := deflater.shrink.add part isLast effort, sum := adler32 part sum }

/-- The stream after its last part. -/
def finish (compressor : Compressor) : ByteArray :=
  let sum := compressor.sum
  compressor.deflater.writer.finish.push (sum >>> 24).toUInt8 |>.push (sum >>> 16).toUInt8 |>.push (sum >>> 8).toUInt8 |>.push sum.toUInt8

end Compressor

def compress (data : ByteArray) (effort : Flate.Effort := {}) : ByteArray :=
  (Compressor.ofSize data.size).add data true effort |>.finish

end Pdf
