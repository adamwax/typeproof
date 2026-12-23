import Pdf.Syntax

/-! Pictures of black and white dots in the codes of fax machines, which PDF and PostScript call `CCITTFaxDecode`. The
recommendations T.4 and T.6 of the ITU define them. A row is known by the places where its colour changes, the first of which
is where it turns black. -/

namespace Pdf.Fax

open Syntax (byteAt)

/-! ## Runs of one colour -/

/-- The codes for runs of 0 to 63 white dots, and then of 64, 128, and so on up to 1728. -/
def whiteCodes : String := "
    00110101 000111 0111 1000 1011 1100 1110 1111 10011 10100 00111 01000 001000 000011 110100 110101 101010 101011
    0100111 0001100 0001000 0010111 0000011 0000100 0101000 0101011 0010011 0100100 0011000 00000010 00000011 00011010
    00011011 00010010 00010011 00010100 00010101 00010110 00010111 00101000 00101001 00101010 00101011 00101100 00101101
    00000100 00000101 00001010 00001011 01010010 01010011 01010100 01010101 00100100 00100101 01011000 01011001 01011010
    01011011 01001010 01001011 00110010 00110011 00110100
    11011 10010 010111 0110111 00110110 00110111 01100100 01100101 01101000 01100111 011001100 011001101 011010010
    011010011 011010100 011010101 011010110 011010111 011011000 011011001 011011010 011011011 010011000 010011001
    010011010 011000 010011011"

/-- The same for black dots. -/
def blackCodes : String := "
    0000110111 010 11 10 011 0011 0010 00011 000101 000100 0000100 0000101 0000111 00000100 00000111 000011000 0000010111
    0000011000 0000001000 00001100111 00001101000 00001101100 00000110111 00000101000 00000010111 00000011000 000011001010
    000011001011 000011001100 000011001101 000001101000 000001101001 000001101010 000001101011 000011010010 000011010011
    000011010100 000011010101 000011010110 000011010111 000001101100 000001101101 000011011010 000011011011 000001010100
    000001010101 000001010110 000001010111 000001100100 000001100101 000001010010 000001010011 000000100100 000000110111
    000000111000 000000100111 000000101000 000001011000 000001011001 000000101011 000000101100 000001011010 000001100110
    000001100111
    0000001111 000011001000 000011001001 000001011011 000000110011 000000110100 000000110101 0000001101100 0000001101101
    0000001001010 0000001001011 0000001001100 0000001001101 0000001110010 0000001110011 0000001110100 0000001110101
    0000001110110 0000001110111 0000001010010 0000001010011 0000001010100 0000001010101 0000001011010 0000001011011
    0000001100100 0000001100101"

/-- The codes for runs of 1792 to 2560 dots of either colour, in steps of 64. -/
def longCodes : String := "
    00000001000 00000001100 00000001101 000000010010 000000010011 000000010100 000000010101 000000010110 000000010111
    000000011100 000000011101 000000011110 000000011111"

/-- How many bits the longest code has. -/
def longestCode : Nat := 13

/-- For all bits that may come next, the run that the code at their start stands for, times 16, plus how long the code is.
There is 0 where no code starts. -/
def table (codes : String) : Array Nat := Id.run do
  let mut table := .replicate (2 ^ longestCode) 0
  for (code, index) in (words (codes ++ longCodes)).zipIdx do
    let run := if index < 64 then index else 64 * (index - 63)
    let rest := longestCode - code.length
    let first := (code.foldl (init := 0) fun value bit => 2 * value + if bit == '1' then 1 else 0) * 2 ^ rest
    for offset in [0:2 ^ rest] do table := table.set! (first + offset) (16 * run + code.length)
  return table
where
  words (text : String) : List String := (text.splitToList Char.isWhitespace).filter (!·.isEmpty)

def whiteTable : Array Nat := table whiteCodes
def blackTable : Array Nat := table blackCodes

/-- The next `count` bits, of which there may be up to 17. Positions count bits. -/
@[inline] def bits (data : ByteArray) (position count : Nat) : Nat :=
  let index := position / 8
  let word := (byteAt data index).toUInt32 <<< 16 ||| (byteAt data (index + 1)).toUInt32 <<< 8 ||| (byteAt data (index + 2)).toUInt32
  (word >>> (24 - count - position % 8).toUInt32).toNat % 2 ^ count

/-- Reads the codes of one run, and returns how long it is and where the next code starts. -/
partial def run? (data : ByteArray) (isBlack : Bool) (position : Nat) (length : Nat := 0) : Option (Nat × Nat) :=
  let entry := (if isBlack then blackTable else whiteTable).getD (bits data position longestCode) 0
  let part := entry / 16
  if entry == 0 || position ≥ 8 * data.size then none
  else if part ≥ 64 then run? data isBlack (position + entry % 16) (length + part)
  else some (length + part, position + entry % 16)

/-! ## Rows -/

/-- What came of a row: where its colour changes, where the next one starts, and whether it made sense. -/
structure Row where
  changes : Array Nat
  next : Nat
  isWhole : Bool
deriving Inhabited

/-- Reads a row that stands for itself. -/
partial def readRuns (data : ByteArray) (columns position : Nat) : Row :=
  go position 0 #[]
where
  go (position column : Nat) (changes : Array Nat) : Row :=
    if column ≥ columns then { changes, next := position, isWhole := column == columns }
    else match run? data (changes.size % 2 == 1) position with
      | none => { changes, next := position, isWhole := false }
      | some (length, next) => go next (column + length) (changes.push (min columns (column + length)))

/-- Reads a row that is told by how it differs from the one above. -/
partial def readChanges (data : ByteArray) (columns : Nat) (above : Array Nat) (position : Nat) : Row :=
  go position 0 true 0 #[]
where
  /-- The place in `above` of the first change that lies beyond a column and turns to the other colour than the current one.
  At the start of a row, the first column counts too. -/
  after (column : Nat) (isStart isBlack : Bool) (place : Nat) : Nat :=
    let isBeyond (place : Nat) : Bool := match above[place]? with
      | some change => change > column || (isStart && change == column)
      | none => true
    let rec back : Nat → Nat
      | 0 => 0
      | place + 1 => if isBeyond place then back place else place + 1
    let rec forth (place : Nat) : (left : Nat) → Nat
      | 0 => place
      | left + 1 => if isBeyond place then place else forth (place + 1) left
    let place := forth (back place) (above.size - place + 1)
    if (place % 2 == 1) == isBlack then place else place + 1
  /-- `place` is where to begin the search in `above`. -/
  go (position column : Nat) (isStart : Bool) (place : Nat) (changes : Array Nat) : Row :=
    if column ≥ columns then { changes, next := position, isWhole := true }
    else
      let isBlack := changes.size % 2 == 1
      let place := after column isStart isBlack place
      let change (place : Nat) : Nat := above.getD place columns
      let damaged : Row := { changes, next := position, isWhole := false }
      let turnAt (target length : Nat) : Row :=
        if target < column || target > columns then damaged else go (position + length) target false place (changes.push target)
      let word := bits data position 7
      if position ≥ 8 * data.size then damaged
      else if word ≥ 64 then turnAt (change place) 1
      else if word / 16 == 3 then turnAt (change place + 1) 3
      else if word / 16 == 2 then if change place == 0 then damaged else turnAt (change place - 1) 3
      else if word / 16 == 1 then
        match run? data isBlack (position + 3) with
        | none => damaged
        | some (first, next) =>
          match run? data (!isBlack) next with
          | none => damaged
          | some (second, next) =>
            let middle := min columns (column + first)
            let last := min columns (middle + second)
            go next last false place ((changes.push middle).push last)
      else if word / 8 == 1 then go (position + 4) (change (place + 1)) false place changes
      else if word / 2 == 3 then turnAt (change place + 2) 6
      else if word / 2 == 2 then if change place < 2 then damaged else turnAt (change place - 2) 6
      else if word == 3 then turnAt (change place + 3) 7
      else if word == 2 then if change place < 3 then damaged else turnAt (change place - 3) 7
      else damaged

/-! ## Pictures -/

structure Parameters where
  /-- Whether rows are told by the one above: never if 0, always if negative, and otherwise as a bit before each one says. -/
  mixture : Int := 0
  columns : Nat := 1728
  /-- How many rows there are, or 0 if the end of the data tells. -/
  rows : Nat := 0
  /-- Whether every row starts at a new byte. -/
  isAligned : Bool := false
  /-- Whether a mark at the end may come before all rows have. -/
  hasEnd : Bool := true
  /-- Whether 1 stands for black dots. -/
  isBlackOne : Bool := false
deriving Repr, BEq, Inhabited

/-- Turns the dots of a row black between two columns. `start` is the row's first byte. -/
def blacken (out : ByteArray) (start first stop : Nat) : ByteArray :=
  if first ≥ stop then out
  else
    let left := (255 : UInt8) >>> (first % 8).toUInt8
    let right := ~~~((255 : UInt8) >>> (stop % 8).toUInt8)
    let set (out : ByteArray) (index : Nat) (mask : UInt8) : ByteArray :=
      if h : start + index < out.size then out.set (start + index) (out[start + index] ||| mask) else out
    if first / 8 == stop / 8 then set out (first / 8) (left &&& right)
    else
      let out := set out (first / 8) left
      let out := (stop / 8 - first / 8 - 1).fold (init := out) fun offset _ out => set out (first / 8 + 1 + offset) 255
      if stop % 8 == 0 then out else set out (stop / 8) right

/-- Adds a row in which black dots are 1. -/
def addRow (out : ByteArray) (columns : Nat) (changes : Array Nat) : ByteArray :=
  let start := out.size
  let out := ((columns + 7) / 8).fold (init := out) fun _ _ out => out.push 0
  ((changes.size + 1) / 2).fold (init := out) fun index _ out =>
    blacken out start (changes.getD (2 * index) columns) (changes.getD (2 * index + 1) columns)

/-- Where a mark for the end of a line ends, if there is one next. Any number of zeros may come before its last bit. -/
def lineEnd? (data : ByteArray) (position : Nat) : Option Nat :=
  if bits data position 11 != 0 then none else go (position + 11) (8 * data.size - position)
where
  go (position : Nat) : (left : Nat) → Option Nat
    | 0 => none
    | left + 1 => if position ≥ 8 * data.size then none else if bits data position 1 == 1 then some (position + 1) else go (position + 1) left

/-- Undoes the codes from a byte of the data on. The answer also says before which byte they end. `most` is how many bytes
the picture may have. -/
partial def decode (data : ByteArray) (start : Nat) (parameters : Parameters) (most : Nat) : ByteArray × Nat :=
  let { mixture, columns, rows, isAligned, hasEnd, isBlackOne } := parameters
  let finish (out : ByteArray) (position : Nat) : ByteArray × Nat :=
    let missing := if rows > 0 then min most ((columns + 7) / 8 * rows) - out.size else 0
    let out := missing.fold (init := out) fun _ _ out => out.push 0
    (if isBlackOne then out else out.size.fold (init := out) fun index _ out => out.set! index (~~~out.get! index), min data.size ((position + 7) / 8))
  let rec go (position row : Nat) (above : Array Nat) (out : ByteArray) : ByteArray × Nat :=
    if (rows > 0 && row ≥ rows && !hasEnd) || position ≥ 8 * data.size || out.size > most then finish out position
    else
      let (isOver, position) := passMarks position 0
      if isOver || (rows > 0 && row ≥ rows) then finish out position
      else
        let position := if isAligned then (position + 7) / 8 * 8 else position
        let isAlone := mixture == 0 || (mixture > 0 && bits data position 1 == 1)
        let position := if mixture > 0 then position + 1 else position
        let found : Row := if isAlone then readRuns data columns position else readChanges data columns above position
        if found.isWhole then go found.next (row + 1) found.changes (addRow out columns found.changes)
        else match if mixture < 0 then none else nextLine position (8 * data.size - position) with
          /- A damaged row is replaced by the one above, and reading goes on at the next mark. -/
          | some position => go position (row + 1) above (addRow out columns above)
          | none => finish (if found.changes.isEmpty then out else addRow out columns found.changes) (8 * data.size)
  if (columns + 7) / 8 > most then (.empty, start) else go (8 * start) 0 #[] .empty
where
  /-- Passes over marks for the end of a line, and says whether there were so many that the picture is over. -/
  passMarks (position count : Nat) : Bool × Nat :=
    let { mixture, .. } := parameters
    match lineEnd? data position with
    | none => (false, position)
    | some next =>
      let isLast := if mixture < 0 then count == 1 else count == 5
      let bit := if mixture > 0 && (lineEnd? data (next + 1)).isSome then 1 else 0
      if isLast then (true, if mixture > 0 then next + 1 else next) else passMarks (next + bit) (count + 1)
  /-- Where the next mark for the end of a line starts. -/
  nextLine (position : Nat) : (left : Nat) → Option Nat
    | 0 => none
    | left + 1 => if (lineEnd? data position).isSome then some position else nextLine (position + 1) left

end Pdf.Fax
